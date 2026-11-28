module

public import PaperB.RamTreeRecordRow
public import PaperB.RamBoundaryLevel
public import PaperB.RamCountLoop

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamTreeRecords.Build

open LabelledQuotient
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.CountLoop (Invariant)
open RamForestProgram.DepthSeek (Records)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

variable {N bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

structure InputAt (B : Banks N workCap) (s : State M) : Prop where
  size : (reg s 0).val = N
  parent : (reg s 1).val = B.parent
  records : (reg s 2).val = B.records

def ladderOrder {root : Fin N} {parent : Fin N → Fin N}
    (earlier : ∀ v : Fin N, v ≠ root → (parent v).val < v.val) :
    LadderHeights.Order root parent :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, earlier⟩

private def seedOps (wide : 1 < 2 ^ bits) : List (Op bits) :=
  [.constant 5 ⟨1, wide⟩, .constant 7 0,
    .store 2 7, .add 13 2 5, .store 13 7, .add 13 13 5, .store 13 7,
    .add 14 13 5, .add 3 0 0, .add 3 3 0, .add 3 3 2, .add 4 3 0, .store 3 7, .store 4 7, .copy 6 5]

private def seed (wide : 1 < 2 ^ bits) : Phase M := RamLayoutStraight.phase (seedOps wide)

private theorem seedBases (b n : Nat) : n+n+n+b = b+3*n := by omega

set_option linter.unusedSimpArgs false in
private theorem run_seed (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (B : Banks N workCap) (pos : 0 < N) (entry : InputAt B s) :
    ∃ t, run (seed wide).code input 16 (Phase.initial s) = some ⟨t, 16⟩ ∧ Cursor B 1 t ∧
      Records B.records JumpForest.init t.data ∧ Row B 0 0 t.data ∧
      (∀ j, OutsideRow B 0 j → t.data[j]? = s.data[j]?) := by
  let I : Image := ⟨fun r => (reg s r).val, fun j => (s.data[j]?).map Fin.val⟩
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have n : I.reg 0 = N := entry.size
  have recBase : I.reg 2 = B.records := entry.records
  have fit := B.fits
  have safe : Fits workCap (seedOps wide) I := by
    simp [seedOps, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell, n, recBase, seedBases]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (seedOps wide) init safe
  have cells (j : Nat) : (t.data[j]?).map Fin.val =
      if j = B.records ∨ j = B.records+1 ∨ j = B.records+2 ∨ j = B.rank ∨ j = B.depth then some 0
      else (s.data[j]?).map Fin.val := by
    rw [out.2]
    simp only [eval, seedOps, List.foldl_cons, List.foldl_nil, Op.eval]
    simp [Image.setReg, Image.setCell, n, recBase, seedBases, Banks.rank, Banks.depth]
    have two : B.records+1+1 = B.records+2 := by omega
    simp only [two]
    by_cases h0 : j = B.records <;> by_cases h1 : j = B.records+1 <;>
      by_cases h2 : j = B.records+2 <;> by_cases h3 : j = B.records+3*N <;>
      by_cases h4 : j = B.records+3*N+N <;> simp [h0, h1, h2, h3, h4, I]
  have zero (j : Nat) (hit : j = B.records ∨ j = B.records+1 ∨ j = B.records+2 ∨ j = B.rank ∨
      j = B.depth) : atCell t.data j 0 := by
    unfold atCell
    rw [cells, ite_eq_left hit]
  have seedRec : Records B.records JumpForest.init t.data := by
    refine ⟨.init, ?_, ?_, ?_, ?_⟩
    · rw [t.data_size]
      change B.records + 3 ≤ workCap
      omega
    all_goals
      intro j jFit
      change j < 1 at jFit
      have eq : j = 0 := by omega
      subst j
    · exact zero B.records (Or.inl rfl)
    · exact zero (B.records+1) (Or.inr (Or.inl rfl))
    · exact zero (B.records+2) (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, seedRec, ⟨?_, ?_⟩, ?_⟩
  · exact (out.1 0).trans entry.size
  · exact (out.1 1).trans entry.parent
  · exact (out.1 2).trans entry.records
  · rw [out.1 3]
    change I.reg 0 + I.reg 0 + I.reg 0 + I.reg 2 = B.rank
    rw [n, recBase, seedBases, Banks.rank]
  · rw [out.1 4]
    change I.reg 0 + I.reg 0 + I.reg 0 + I.reg 2 + I.reg 0 = B.depth
    rw [n, recBase, seedBases, Banks.depth, Banks.rank]
  · exact out.1 5
  · exact out.1 6
  · rw [out.1 14]
    change I.reg 2 + 1 + 1 + 1 = B.records + 3*1
    rw [recBase] <;> omega
  · exact zero B.rank (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact zero B.depth (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · intro j outside
    have miss : ¬(j = B.records ∨ j = B.records+1 ∨ j = B.records+2 ∨ j = B.rank ∨ j = B.depth) := by
      unfold OutsideRow at outside
      omega
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ p => Fin.ext p)
    rw [cells, ite_eq_right miss]

private def scan : Phase M := PaperB.RamForestProgram.CountLoop.phase rowPhase 6 0

private def scanFrame (B : Banks N workCap) (j : Nat) : Prop := j < B.records ∨ B.limit ≤ j

private theorem root_ne {root v : Fin N} (rootId : root.val = 0) (positive : 0 < v.val) : v ≠ root :=
  fun eq => Nat.ne_of_gt positive ((congrArg Fin.val eq).trans rootId)

private theorem run_scan (input : Input M) (s : State M) (B : Banks N workCap)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (rootId : root.val = 0) (earlier : ∀ v, v ≠ root → (parent v).val < v.val)
    (cursor : Cursor B 1 s) (parents : ParentAt B parent s.data)
    (seed : Records B.records JumpForest.init s.data) (seedCols : Row B 0 0 s.data) :
    ∃ t work, work ≤ 51*(N-1)+2 ∧ run scan.code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Cursor B N t ∧ (∃ F, Records B.records F t.data ∧ RamBoundaryLevel.JumpTree F parent depth) ∧
      (∀ v : Fin N, Row B v.val (depth v) t.data) ∧
      (∀ j, scanFrame B j → t.data[j]? = s.data[j]?) := by
  let P (i : Nat) (a : State M) : Prop := Cursor B (i+1) a ∧
    (∃ F, F.size = i+1 ∧ Records B.records F a.data ∧
      ∀ v : Fin N, v.val < i+1 → F.parentOf v.val = (parent v).val ∧ F.depthOf v.val = depth v) ∧
    (∀ v : Fin N, v.val < i+1 → Row B v.val (depth v) a.data) ∧
    (∀ j, scanFrame B j → a.data[j]? = s.data[j]?)
  have pos := root.isLt
  have last : N-1+1 = N := by omega
  have loop : Invariant rowPhase 6 0 input (N-1) 50 P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ regs mem h
      exact ⟨h.1.carry regs, by rw [mem]; exact h.2⟩
    · intro i a live h
      rw [h.1.next, h.1.size]; omega
    · intro a h
      rw [h.1.next, h.1.size, last]
      exact Nat.le_refl _
    · intro i a live h
      let v : Fin N := ⟨i+1, by omega⟩
      obtain ⟨F, sz, recs, agrees⟩ := h.2.1
      have currentReal : v ≠ root := root_ne rootId (by exact Nat.zero_lt_succ i)
      have below : (parent v).val < F.size := by rw [sz]; exact earlier _ currentReal
      have original : ParentAt B parent a.data := by
        intro u
        have fit := u.isLt
        have low := B.apart
        unfold atCell
        rw [h.2.2.2 _ (Or.inl (by omega))]
        exact parents u
      obtain ⟨t, w, cost, ran, next, out, atRow, keep⟩ := run_row input a B parent F v h.1 original recs below sz
      have dEq : F.depthOf (parent v).val + 1 = depth v :=
        congrArg (fun x => x+1) (agrees (parent v) (earlier _ currentReal)).2 |>.trans (tree.depth_step _ currentReal).symm
      refine ⟨t, w, cost, ran, next, ⟨F.appendLeaf (parent v).val, ?_, out, ?_⟩, ?_, ?_⟩
      · rw [F.size_appendLeaf, sz]
      · intro u upto
        by_cases eq : u = v
        · subst u
          have eqSize : v.val = F.size := sz.symm
          rw [JumpForest.parentOf, JumpForest.depthOf, eqSize, recordAt_appendLeaf_new]
          exact ⟨rfl, dEq⟩
        have ne : u.val ≠ i+1 := fun same => eq (Fin.ext same)
        have earlierRow : u.val < i+1 := by omega
        rw [parentOf_appendLeaf_old _ _ (by omega), depthOf_appendLeaf_old _ _ (by omega)]
        exact agrees u earlierRow
      · intro u upto
        by_cases eq : u = v
        · subst u
          rw [← dEq]
          exact atRow
        have ne : u.val ≠ i+1 := fun same => eq (Fin.ext same)
        have earlierRow : u.val < i+1 := by omega
        have fit := u.isLt
        have stay (j : Nat) (loc : j = B.rank + u.val ∨ j = B.depth + u.val) :
            t.data[j]? = a.data[j]? := by
          apply keep
          unfold OutsideRow Banks.depth Banks.rank at *
          change _ ∧ j ≠ B.records + 3*N + (i+1) ∧ j ≠ B.records + 3*N + N + (i+1)
          omega
        exact ⟨by unfold atCell; rw [stay _ (Or.inl rfl)]; exact (h.2.2.1 u earlierRow).rank,
          by unfold atCell; rw [stay _ (Or.inr rfl)]; exact (h.2.2.1 u earlierRow).depth⟩
      · intro j outside
        have kept := h.2.2.2 j outside
        apply Eq.trans _ kept
        apply keep
        unfold scanFrame Banks.limit at outside
        unfold OutsideRow Banks.depth Banks.rank at *
        change (_ ∨ B.records+3*(i+1)+3 ≤ j) ∧ _ ∧ _
        omega
  have base (v : Fin N) (fit : v.val < 1) : v = root := by apply Fin.ext; omega
  have initial : P 0 s := by
    refine ⟨cursor, ⟨JumpForest.init, rfl, seed, ?_⟩, ?_, fun _ _ => rfl⟩
    · intro v fit
      have eq := base v fit
      subst v
      rw [tree.parent_root, tree.depth_root, rootId]
      exact ⟨rfl, rfl⟩
    · intro v fit
      have eq := base v fit
      simpa only [eq, rootId, tree.depth_root] using seedCols
  obtain ⟨t, work, _, cost, ran, _, _, result⟩ :=
    PaperB.RamForestProgram.CountLoop.run_phase loop s initial
  obtain ⟨F, sz, records, agree⟩ := result.2.1
  simp only [last] at sz agree
  have cursor : Cursor B N t := Eq.mp (congrArg (fun k => Cursor B k t) last) result.1
  exact ⟨t, work, cost, ran, cursor,
    ⟨F, records, ⟨sz, fun v => (agree v v.isLt).1, fun v => (agree v v.isLt).2⟩⟩,
    fun v => result.2.2.1 v (by rw [last]; exact v.isLt), result.2.2.2⟩

/-- Prepare packed skew records and dense rank and depth columns from
the earlier-parent numbering used by weighted reconstruction. -/
def build (wide : 1 < 2 ^ bits) : Phase M := pipelinePhase [seed wide, scan]

theorem run_build (wide : 1 < 2 ^ bits) (input : Input M) (s : State M) (B : Banks N workCap)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (rootId : root.val = 0) (earlier : ∀ v, v ≠ root → (parent v).val < v.val)
    (entry : InputAt B s) (parents : ParentAt B parent s.data) :
    ∃ t work states, work ≤ 51*(N-1)+19 ∧ run (build wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ Cursor B N t ∧
      (∃ F, Records B.records F t.data ∧ RamBoundaryLevel.JumpTree F parent depth) ∧
      (∀ v : Fin N, Row B v.val (depth v) t.data) ∧ ParentAt B parent t.data ∧
      (∀ j, j < B.records ∨ B.limit ≤ j → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, ra, ca, fresh, cols, ma⟩ := run_seed wide input s B (Nat.zero_lt_of_lt root.isLt) entry
  have map (j : Nat) (outside : scanFrame B j) : OutsideRow B 0 j := by
    unfold scanFrame Banks.limit at outside
    unfold OutsideRow Banks.depth Banks.rank at *
    have pos := root.isLt
    omega
  have parentsA : ParentAt B parent a.data := by
    intro v
    have fit := v.isLt
    have low := B.apart
    unfold atCell
    rw [ma _ (map _ (Or.inl (by omega)))]
    exact parents v
  obtain ⟨b, wb, cb, rb, cursor, verified, rows, mb⟩ :=
    run_scan input a B tree rootId earlier ca parentsA fresh cols
  have phases : PhasesRun input [seed wide, scan] s (Phase.initial b) (16+(wb+1)) :=
    .cons ra (.cons rb .nil)
  obtain ⟨t, states, regs, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  have keep (j : Nat) (outside : scanFrame B j) : t.data[j]? = s.data[j]? := by
    rw [mem, Phase.initial_data, mb j outside, ma j (map j outside)]
  refine ⟨t, 16+(wb+1), states, by omega, ran, trace, peak, cursor.carry (MicroTableBuild.linked_register_eq regs), ?_, ?_, ?_, keep⟩
  · rwa [mem, Phase.initial_data]
  · rwa [mem, Phase.initial_data]
  · intro v
    have fit := v.isLt
    have low := B.apart
    unfold atCell
    rw [keep _ (Or.inl (by omega))]
    exact parents v

end PaperB.StaticLookup.RamTreeRecords.Build
