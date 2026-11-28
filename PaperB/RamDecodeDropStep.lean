module

public import PaperB.RamDecodeDropSetup

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamDecodeDrops

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout)
open RamDropSlots (KeyColumns SideResult run_nativeEdge applyEdge)
open RamCanonicalDrops (Numbering PackedDrops)
open RamEndpointRows (Banks)
open RamQuotientSeed (image opsPhase run_ops)

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F}
variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^bits} {hw : workCap ≤ 2 ^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw
local notation "G" => buildProperLossForest H rank

def Leaf (D : Numbering H rank F valid) (s : Fin H.vertexCount) (e : Fin F.size) (id : Nat) : Prop :=
  ∃ U : CutPair H, (G).nodeKey? ((G).parent (D.image e)) = some U ∧ EndpointDrop G s (D.image e) ∧
    ((s = U.fst ∧ id = (Occurrence.Site.drop e 0).id.val) ∨
     (s = U.snd ∧ id = (Occurrence.Site.drop e 1).id.val))

theorem Leaf.positive {D : Numbering H rank F valid} {s : Fin H.vertexCount} {e : Fin F.size} {id : Nat}
    (hit : Leaf D s e id) : 0 < id := by
  obtain ⟨_, _, _, ⟨_, left⟩ | ⟨_, right⟩⟩ := hit
  · rw [left]; change 0 < 4*e.val+0+3; omega
  · rw [right]; change 0 < 4*e.val+1+3; omega

def Accum (D : Numbering H rank F valid) (s : Fin H.vertexCount) (seen : List Nat) (id : Nat) : Prop :=
  (id = 0 ∧ ∀ e : Fin F.size, 0 < e.val → e.val ∈ seen → ¬ EndpointDrop G s (D.image e)) ∨
  (∃ e : Fin F.size, 0 < e.val ∧ e.val ∈ seen ∧ Leaf D s e id)

theorem Accum.empty (D : Numbering H rank F valid) (s : Fin H.vertexCount) : Accum D s [] 0 :=
  Or.inl ⟨rfl, fun _ _ absent => (List.not_mem_nil absent).elim⟩

private theorem Accum.zeroWord {D : Numbering H rank F valid} {s : Fin H.vertexCount} {id : Nat}
    {seen : List Nat} (old : Accum D s seen id) : Accum D s (0::seen) id := by
  rcases old with ⟨zero, absent⟩ | ⟨e, pos, old, hit⟩
  · exact Or.inl ⟨zero, fun e pos mem =>
      (List.mem_cons.mp mem).elim (fun eq => (Nat.ne_of_gt pos eq).elim) (absent e pos)⟩
  · exact Or.inr ⟨e, pos, List.mem_cons_of_mem _ old, hit⟩

private theorem Accum.edge {D : Numbering H rank F valid} {s : Fin H.vertexCount} {old new : Nat}
    {seen : List Nat} (before : Accum D s seen old) {e : Fin F.size} (real : 0 < e.val) {U : CutPair H}
    (key : (G).nodeKey? ((G).parent (D.image e)) = some U) (read : SideResult D e s U old new) :
    Accum D s (e.val::seen) new := by
  rcases read with ⟨absent, rfl⟩ | ⟨drop, leaf⟩
  · rcases before with ⟨zero, bad⟩ | ⟨p, pos, mem, hit⟩
    · refine Or.inl ⟨zero, ?_⟩
      intro p pos mem
      rcases List.mem_cons.mp mem with eq | mem
      · have same : p = e := Fin.ext eq
        exact same ▸ absent
      · exact bad p pos mem
    · exact Or.inr ⟨p, pos, List.mem_cons_of_mem _ mem, hit⟩
  · exact Or.inr ⟨e, real, List.mem_cons_self .., U, key, drop, leaf⟩

private def clear : Phase M := opsPhase [.constant 14 0]
private def skip : Program M := #[.halt]

theorem regEq {s t : State M} (eq : t.regs = s.regs) (r : Fin 15) :
    (image t).reg r = (image s).reg r := by
  change (t.regs[r.val]'_).val = (s.regs[r.val]'_).val
  simp only [eq]
  rfl

def guarded (wide : 3 < 2^bits) : Phase M :=
  (clear (hi := hi) (hw := hw)).link (Compare.branch (liftReg 14) (liftReg 0) (applyEdge wide).code skip)

theorem run_guarded (D : Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    (wide : 3 < 2^bits) (word : workCap < 2^bits) (input : Input M) (s : State M)
    (B : Banks F.size workCap) (keyFit : H.vertexCount < 2^bits) (sitesFit : 4*F.size+1 ≤ 2^bits)
    (tables : KeyColumns D B s.data) (rows : PackedDrops D B s.data)
    (a c : Fin F.size) {A : CutPair H} (key : (G).nodeKey? (D.image a) = some A)
    (path : IsForestAncestor (_root_.EX24.PreStep.boundedJumpParent valid) a c)
    {child : Nat} (fit : child < F.size) (found : (image s).reg 0 = child)
    (reports : ∀ e : Fin F.size, e.val = child → 0 < child →
      OnDownPath (_root_.EX24.PreStep.boundedJumpParent valid) a c e ∧ DropsFrom G A (D.image e))
    (params : Params B (A.snd.val+1) (F.depthOf a.val) s)
    {seen : List Nat} (lo : Accum D A.fst seen ((image s).reg 8)) (up : Accum D A.snd seen ((image s).reg 9)) :
    ∃ t work, work ≤ 45 ∧
      run (guarded (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      t.data = s.data ∧ Params B (A.snd.val+1) (F.depthOf a.val) t ∧
      (image t).reg 1 = (image s).reg 1 ∧
      Accum D A.fst (child::seen) ((image t).reg 8) ∧ Accum D A.snd (child::seen) ((image t).reg 9) := by
  obtain ⟨b, rb, state⟩ := run_ops input s [.constant 14 0] ⟨trivial, trivial⟩
  have frame (r : Fin 15) (ne : r ≠ 14) : (image b).reg r = (image s).reg r := by
    rw [congrArg (fun I : RamLayoutStraight.Image => I.reg r) state]
    simp [RamLayoutStraight.eval, RamLayoutStraight.Op.eval, RamLayoutStraight.Image.setReg, ne]
  have zero : (image b).reg 14 = 0 := congrArg (fun I : RamLayoutStraight.Image => I.reg 14) state
  have childAt : (image b).reg 0 = child := (frame 0 (by decide)).trans found
  have mem : b.data = s.data := memory_eq state (fun _ => rfl)
  have pb : Params B (A.snd.val+1) (F.depthOf a.val) b :=
    params.keep (fun r lo hi => frame r (fun eq => by rw [eq] at hi; omega))
  let yes : Program M := (applyEdge wide).code
  have cases : ∃ u work, work ≤ 41 ∧
      run (if (reg b (liftReg 14)).val < (reg b (liftReg 0)).val then yes else skip)
        input work (Phase.initial b) = some ⟨u, work⟩ ∧
      u.data = s.data ∧ Params B (A.snd.val+1) (F.depthOf a.val) u ∧
      (image u).reg 1 = (image s).reg 1 ∧
      Accum D A.fst (child::seen) ((image u).reg 8) ∧ Accum D A.snd (child::seen) ((image u).reg 9) := by
    by_cases real : 0 < child
    · let e : Fin F.size := ⟨child, fit⟩
      obtain ⟨on, r⟩ := reports e rfl real
      obtain ⟨_, _, ⟨U, parentKey, _⟩, _⟩ := r
      obtain ⟨u, work, bound, ran, data, keep, l, u'⟩ :=
        run_nativeEdge D rankArc flat wide word input b B keyFit sitesFit
          (by rw [mem]; exact tables) (by rw [mem]; exact rows) a c e key parentKey path on
          childAt pb.pivotAt pb.cutoffAt pb.recBase pb.leftBase pb.rightBase pb.rowBase
      have branch : (reg b (liftReg 14)).val < (reg b (liftReg 0)).val := by
        change (image b).reg 14 < (image b).reg 0
        rw [zero, childAt]
        exact real
      refine ⟨u, work, bound, ?_, data.trans mem,
        pb.keep (fun r lo hi => keep r (by omega) hi),
        (keep 1 (by decide) (by decide)).trans (frame 1 (by decide)), ?_, ?_⟩
      · rw [ite_eq_left branch]; exact ran
      · apply Accum.edge (e := e) (before := ?_) real parentKey l
        rw [frame 8 (by decide)]; exact lo
      · apply Accum.edge (e := e) (before := ?_) real parentKey u'
        rw [frame 9 (by decide)]; exact up
    · have absent : child = 0 := by omega
      have branch : ¬ (reg b (liftReg 14)).val < (reg b (liftReg 0)).val := by
        change ¬ (image b).reg 14 < (image b).reg 0
        rw [zero, childAt, absent]
        exact Nat.lt_irrefl _
      refine ⟨Phase.initial b, 1, by decide, ?_, mem, ?_, frame 1 (by decide), ?_, ?_⟩
      · rw [ite_eq_right branch]
        exact (Steps.zero (Phase.initial b)).halts (step_halt_at rfl)
      · exact ⟨pb.pivotAt, pb.cutoffAt, pb.recBase, pb.leftBase, pb.rightBase, pb.rowBase⟩
      · rw [absent]
        change Accum D A.fst _ ((image b).reg 8)
        rw [frame 8 (by decide)]
        exact lo.zeroWord
      · rw [absent]
        change Accum D A.snd _ ((image b).reg 9)
        rw [frame 9 (by decide)]
        exact up.zeroWord
  obtain ⟨u, work, cost, ran, memory, pu, cursor, low, upper⟩ := cases
  obtain ⟨v, rv, regsV, dataV⟩ := Compare.run_branch input b (liftReg 14) (liftReg 0) yes skip ran
  let tail : Phase M := Compare.branch (liftReg 14) (liftReg 0) yes skip
  obtain ⟨t, _, regsT, dataT, rt, _, _⟩ :=
    run_linked_pair clear tail.code (Nat.zero_lt_of_lt tail.haltFits) rb rv
  have same (r : Fin 15) := regEq (regsT.trans regsV) r
  refine ⟨t, 2+(work+2), by omega, rt, dataT.trans (dataV.trans memory),
    pu.keep (fun r _ _ => same r), (same 1).trans cursor, ?_, ?_⟩
  · rw [same]; exact low
  · rw [same]; exact upper

end PaperB.StaticLookup.RamDecodeDrops
