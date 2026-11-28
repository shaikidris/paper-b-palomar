module

public import PaperB.RamDecodeDropStep

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamDecodeDrops

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout)
open RamDropControl (Board ReportWords)
open RamDropThreshold (Reports)
open RamDropSlots (KeyColumns)
open RamCanonicalDrops (Numbering PackedDrops)
open RamEndpointRows (Banks)
open RamLadder (atCell)
open RamQuotientSeed (image seedPipeline seedPipeline_code)
open _root_.EX24.PreStep (boundedJumpParent)

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F}
variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^bits} {hw : workCap ≤ 2 ^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw
local notation "G" => buildProperLossForest H rank

private theorem listed_iff {main left right : Nat} (bounds : ReportWords F.size main left right)
    (e : Fin F.size) : (0 < e.val ∧ e.val ∈ [left, main, right]) ↔ Reports main left right e := by
  by_cases zero : main = 0
  · obtain ⟨l, r⟩ := bounds.empty zero
    constructor
    · rintro ⟨pos, member⟩
      simp [zero, l, r] at member
      omega
    · intro bad
      exact (Nat.ne_of_gt bad.1 zero).elim
  · have positive : 0 < main := by omega
    simp only [Reports, positive, true_and, List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- Zero means that the endpoint reaches the final pair. A positive ID
names the leaf attached to the edge where it first disappears. -/
structure Result (D : Numbering H rank F valid) (s : Fin H.vertexCount) (a c : Fin F.size)
    (id : Nat) : Prop where
  retained : id = 0 ↔ Carries G s (D.image c)
  drop : 0 < id → ∃ e, OnDownPath (boundedJumpParent valid) a c e ∧ Leaf D s e id

private theorem image_path (D : Numbering H rank F valid) {a c : Fin F.size}
    (path : IsForestAncestor (boundedJumpParent valid) a c) :
    IsForestAncestor (G).parent (D.image a) (D.image c) := by
  induction path with
  | refl => exact .refl
  | step u prior ih =>
    exact .step _ (D.parent u ▸ ih)

private theorem Result.ofAccum (D : Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {a c : Fin F.size} {A : CutPair H}
    (key : (G).nodeKey? (D.image a) = some A)
    (path : IsForestAncestor (boundedJumpParent valid) a c)
    {main left right : Nat} (bounds : ReportWords F.size main left right)
    (reports : ∀ e, Reports main left right e ↔
      OnDownPath (boundedJumpParent valid) a c e ∧ DropsFrom G A (D.image e))
    {s : Fin H.vertexCount} (mem : A.Mem s) {id : Nat}
    (acc : Accum D s [left, main, right] id) :
    Result D s a c id := by
  classical
  have start : Carries G s (D.image a) := ⟨A, key, mem⟩
  have gone := endpointDrop_iff_absent rankArc flat (image_path D path) start
  rcases acc with ⟨zero, no⟩ | ⟨e, pos, seen, leaf⟩
  · refine ⟨⟨fun _ => ?_, fun _ => zero⟩, fun bad => (Nat.ne_of_gt bad zero).elim⟩
    apply Classical.byContradiction
    intro absent
    obtain ⟨u, range, event⟩ := gone.mpr absent
    let e := D.packed u
    have on : OnDownPath (boundedJumpParent valid) a c e :=
      D.image_downPath.mpr (by rw [D.image_packed]; exact range)
    have ePos : 0 < e.val := by
      by_cases z : e.val = 0
      · have root : e = ⟨0, D.positive⟩ := Fin.ext z
        exact (on.2 (root ▸ (RamDropWeightInputs.validTree valid D.positive).isForestAncestor_root _)).elim
      · omega
    have d : EndpointDrop G s (D.image e) := by rw [D.image_packed]; exact event
    have reported := (reports e).mpr ⟨on, s, mem, d.1, d.2⟩
    exact no e ePos ((listed_iff bounds e).mpr reported).2 d
  · obtain ⟨on, _⟩ := (reports e).mp ((listed_iff bounds e).mp ⟨pos, seen⟩)
    have lost : ¬ Carries G s (D.image c) :=
      gone.mp ⟨D.image e, D.image_downPath.mp on, leaf.choose_spec.2.1⟩
    exact ⟨⟨fun zero => (Nat.ne_of_gt leaf.positive zero).elim, fun carries => (lost carries).elim⟩,
      fun _ => ⟨e, on, leaf⟩⟩

/-- Process the right residual from register 0, then the two saved IDs.
All three probes skip zero IDs and keep the original data arena. -/
def collect (wide : 5 < 2^bits) (base dir : Word bits) : Phase M :=
  let edge := guarded (hi := hi) (hw := hw) (by omega)
  let advance := next (hi := hi) (hw := hw) (by omega)
  seedPipeline [prepare wide base dir, edge, advance, edge, advance, edge]

theorem run_collect (D : Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    (wide : 5 < 2^bits) (word : workCap < 2^bits) (input : Input M) (s : State M)
    (C : Board bits workCap) (B : Banks F.size workCap) (dir : Word bits) (dirAt : dir.val = B.descriptor)
    (keyFit : H.vertexCount < 2^bits) (sitesFit : 4*F.size+1 ≤ 2^bits)
    (directory : Directory B s.data) (keys : KeyColumns D B s.data) (rows : PackedDrops D B s.data)
    (a c : Fin F.size) {A : CutPair H} (key : (G).nodeKey? (D.image a) = some A)
    (path : IsForestAncestor (boundedJumpParent valid) a c)
    (start : atCell s.data C.base.val a.val) (cut : atCell s.data (C.base.val+4) (F.depthOf a.val))
    {main left : Nat} (mainAt : atCell s.data (C.base.val+5) main) (leftAt : atCell s.data (C.base.val+6) left)
    (bounds : ReportWords F.size main left ((image s).reg 0))
    (reported : ∀ e, Reports main left ((image s).reg 0) e ↔
      OnDownPath (boundedJumpParent valid) a c e ∧ DropsFrom G A (D.image e)) :
    ∃ t work, work ≤ 166 ∧
      run (collect (hi := hi) (hw := hw) wide C.base dir).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      t.data = s.data ∧ Result D A.fst a c ((image t).reg 8) ∧ Result D A.snd a c ((image t).reg 9) := by
  let right := (image s).reg 0
  let small : 3 < 2^bits := by omega
  let one : 1 < 2^bits := by omega
  let q := guarded (hi := hi) (hw := hw) small
  let p := next (hi := hi) (hw := hw) one
  have seen (child : Nat) (mem : child ∈ [left, main, right])
      (e : Fin F.size) (id : e.val = child) (pos : 0 < child) :
      OnDownPath (boundedJumpParent valid) a c e ∧ DropsFrom G A (D.image e) :=
    (reported e).mp ((listed_iff bounds e).mp ⟨id ▸ pos, id ▸ mem⟩)
  have layout := C.fits
  obtain ⟨i, ri, mi, pi, cursor, first, l0, u0⟩ :=
    run_prepare D wide word input s C B dir dirAt directory keys keyFit a key start cut
  have runEdge (x : State M) (mem : x.data = s.data) (child : Nat) (fit : child < F.size)
      (id : (image x).reg 0 = child) (which : child ∈ [left, main, right])
      (params : Params B (A.snd.val+1) (F.depthOf a.val) x) (seenSoFar : List Nat)
      (l : Accum D A.fst seenSoFar ((image x).reg 8)) (r : Accum D A.snd seenSoFar ((image x).reg 9)) :=
    run_guarded D rankArc flat small word input x B keyFit sitesFit
      (by rw [mem]; exact keys) (by rw [mem]; exact rows) a c key path fit id (seen child which) params l r
  obtain ⟨b, wb, cb, rb, mb, pb, cursorB, lB, uB⟩ :=
    runEdge i mi right bounds.afterFit first (by simp) pi []
      (by rw [l0]; exact Accum.empty D A.fst) (by rw [u0]; exact Accum.empty D A.snd)
  have cp : (image b).reg 1 = C.base.val+5 := cursorB.trans cursor
  obtain ⟨j, rj, mj, jId, cursorJ, keepJ⟩ := run_next one word input b (by omega) cp
    (by rw [mb, mi]; exact mainAt)
  obtain ⟨d, wd, cd, rd, md, pd, cursorD, lD, uD⟩ :=
    runEdge j (mj.trans (mb.trans mi)) main bounds.mainFit jId (by simp)
      (pb.keep (fun k lo hi => keepJ k lo (by omega))) [right]
      (by rw [keepJ 8 (by decide) (by decide)]; exact lB)
      (by rw [keepJ 9 (by decide) (by decide)]; exact uB)
  have dp : (image d).reg 1 = C.base.val+6 := cursorD.trans cursorJ
  obtain ⟨k, rk, mk, kId, _, keepK⟩ := run_next one word input d (by omega) dp
    (by rw [md, mj, mb, mi]; exact leftAt)
  obtain ⟨f, wf, cf, rf, mf, _, _, lF, uF⟩ :=
    runEdge k (mk.trans (md.trans (mj.trans (mb.trans mi)))) left bounds.beforeFit kId (by simp)
      (pd.keep (fun r lo hi => keepK r lo (by omega))) [main, right]
      (by rw [keepK 8 (by decide) (by decide)]; exact lD)
      (by rw [keepK 9 (by decide) (by decide)]; exact uD)
  have phases : PhasesRun input [prepare wide C.base dir, q, p, q, p, q] s (Phase.initial f)
      (22+(wb+(4+(wd+(4+(wf+1)))))) :=
    .cons ri (.cons rb (.cons rj (.cons rd (.cons rk (.cons rf .nil)))))
  obtain ⟨t, _, regs, data, ran, _, _⟩ := run_pipeline phases
  rw [← seedPipeline_code] at ran
  rw [Phase.initial_data] at data
  refine ⟨t, 22+(wb+(4+(wd+(4+(wf+1))))), by omega, ran,
    data.trans (mf.trans (mk.trans (md.trans (mj.trans (mb.trans mi))))), ?_, ?_⟩
  · rw [regEq regs 8]
    exact Result.ofAccum D rankArc flat key path bounds reported (Or.inl rfl) lF
  · rw [regEq regs 9]
    exact Result.ofAccum D rankArc flat key path bounds reported (Or.inr rfl) uF

end PaperB.StaticLookup.RamDecodeDrops
