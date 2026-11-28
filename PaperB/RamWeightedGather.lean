module

public import PaperB.RamWeightedInit
public import PaperB.RamWeightedSortPrepare

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.Gather

open LabelledQuotient
open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open PaperB.RamForestProgram.CountLoop (Invariant)
open PaperB.RamForestProgram.RawBuild
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Original parents are read by vertex ID. The gather writes a separate
bank in sort order without overwriting either source column. -/
structure Source {B : Banks n (nodeCount n) workCap} (S : Scan.EdgeBank B) where
  parents : Nat
  aboveSort : dictBase n 0 ≤ parents
  before : parents + n ≤ S.base

def Parents {B : Banks n (nodeCount n) workCap} {S : Scan.EdgeBank B} (G : Source S)
    (parent : Fin n → Fin n) (data : Array (Word bits)) : Prop :=
  ∀ v, atCell data (G.parents + v.val) (parent v).val

structure Header {B : Banks n (nodeCount n) workCap} {S : Scan.EdgeBank B}
    (G : Source S) (root : Fin n) (data : Array (Word bits)) : Prop where
  parents : atCell data 0 G.parents
  destination : atCell data 5 S.base
  union : atCell data 1 B.base
  rootAt : atCell data 2 root.val

def SortedIDs {root : Fin n} (O : Order root) (data : Array (Word bits)) : Prop :=
  ∀ i, atCell data (candSndABase n 0 + i.val) (O.edge i).val

private structure Cursor {B : Banks n (nodeCount n) workCap} {S : Scan.EdgeBank B}
    (G : Source S) (i : Nat) (s : State M) : Prop where
  sorted : (reg s 2).val = candSndABase n 0
  parents : (reg s 3).val = G.parents
  position : (reg s 7).val = i
  limit : (reg s 10).val = n - 1
  destination : (reg s 14).val = S.row i

private theorem Cursor.carry {B : Banks n (nodeCount n) workCap} {S : Scan.EdgeBank B}
    {G : Source S} {s t : State M} {i : Nat} (old : Cursor G i s)
    (regs : ∀ r, reg t r = reg s r) : Cursor G i t :=
  ⟨by rw [regs, old.sorted], by rw [regs, old.parents], by rw [regs, old.position],
    by rw [regs, old.limit], by rw [regs, old.destination]⟩

private def image (s : State M) : Image :=
  ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩

private theorem regSame (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem regOther (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem regCell (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

private theorem cellReg (I : Image) (r : Fin 15) (v a : Nat) :
    (I.setReg r v).cell a = I.cell a := rfl

private theorem commuteWrite (I : Image) (r : Fin 15) (v a w : Nat) :
    (I.setReg r v).setCell a w = (I.setCell a w).setReg r v := rfl

private theorem keepCell {s t : State M} (j : Nat)
    (same : (t.data[j]?).map Fin.val = (s.data[j]?).map Fin.val) :
    t.data[j]? = s.data[j]? :=
  Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq) same

private theorem dictLo (n : Nat) : 6 ≤ dictBase n 0 := by
  unfold dictBase candSndBBase candFstBBase candSndABase candFstABase predBufBase rowEndBase
    rowStartBase ranksBase orderBase stampsBase indegBase csrArenaWords
  omega

private def setupOps (wide : 8 ≤ 2 ^ bits) : List (Op bits) :=
  [.copy 2 1, .constant 7 0, .read 3 7,
    .constant 13 ⟨5, Nat.lt_of_lt_of_le (by decide : 5 < 8) wide⟩, .read 14 13]

private def setup (wide : 8 ≤ 2 ^ bits) : Phase M := RamLayoutStraight.phase (setupOps wide)

set_option linter.unusedSimpArgs false in
private theorem run_setup (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} {S : Scan.EdgeBank B} (G : Source S) (root : Fin n)
    (header : Header G root s.data)
    (sorted : (reg s 1).val = candSndABase n 0) (count : (reg s 10).val = n - 1) :
    ∃ t, run (setup wide).code input 6 (Phase.initial s) = some ⟨t, 6⟩ ∧
      Cursor G 0 t ∧ t.data = s.data := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have a : I.cell 0 = some G.parents := header.parents
  have b : I.cell 5 = some S.base := header.destination
  have fit := B.fits
  have sep := S.before
  have first := G.aboveSort
  have second := G.before
  have low := dictLo n
  have safe : Fits workCap (setupOps wide) I := by
    simp (disch := decide) only [setupOps, Fits, Op.fits, Op.eval, regSame, regOther,
      cellReg, Fin.val_mk, Fin.val_zero, a, b, Option.isSome_some, Option.getD_some, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (setupOps wide) initial safe
  refine ⟨t, ran, ⟨(out.1 2).trans sorted, ?_, out.1 7, (out.1 10).trans count, ?_⟩, ?_⟩
  · rw [out.1]; exact congrArg (fun v : Option Nat => v.getD 0) a
  · rw [out.1]
    change (I.cell 5).getD 0 = S.base
    rw [b]; rfl
  · exact Array.ext_getElem? (fun j => keepCell j (out.2 j))

private def rowOps (wide : 8 ≤ 2 ^ bits) : List (Op bits) :=
  [.add 12 2 7, .read 8 12, .add 12 3 8, .read 9 12, .store 14 8,
    .constant 13 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 8) wide⟩,
    .add 12 14 13, .store 12 9, .add 14 12 13, .add 7 7 13]

private def row (wide : 8 ≤ 2 ^ bits) : Phase M := RamLayoutStraight.phase (rowOps wide)

set_option linter.unusedSimpArgs false in
private theorem run_row (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} {S : Scan.EdgeBank B} (G : Source S)
    {root : Fin n} (O : Order root) (parent : Fin n → Fin n) (i : Fin (n-1))
    (cursor : Cursor G i.val s) (sorted : SortedIDs O s.data) (parents : Parents G parent s.data) :
    ∃ t, run (row wide).code input 11 (Phase.initial s) = some ⟨t, 11⟩ ∧
      Cursor G (i.val+1) t ∧
      atCell t.data (S.row i.val) (O.edge i).val ∧
      atCell t.data (S.row i.val+1) (parent (O.edge i)).val ∧
      (∀ j, j ≠ S.row i.val → j ≠ S.row i.val+1 → t.data[j]? = s.data[j]?) := by
  let I := image s
  let e := O.edge i
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have sortBase : I.reg 2 = candSndABase n 0 := cursor.sorted
  have parentBase : I.reg 3 = G.parents := cursor.parents
  have idx : I.reg 7 = i.val := cursor.position
  have dst : I.reg 14 = S.row i.val := cursor.destination
  have readEdge : I.cell (candSndABase n 0 + i.val) = some e.val := sorted i
  have readParent : I.cell (G.parents + e.val) = some (parent e).val := parents e
  have sep := S.before
  have fit := B.fits
  have sortedBefore := G.aboveSort
  have parentsBefore := G.before
  have iFit := i.isLt
  have eFit := e.isLt
  have safe : Fits workCap (rowOps wide) I := by
    simp (disch := decide) only [rowOps, Fits, Op.fits, Op.eval, regSame, regOther,
      cellReg, regCell, Fin.val_mk, sortBase, parentBase, idx, dst, readEdge, readParent,
      Option.isSome_some, Option.getD_some, true_and, and_true]
    unfold Scan.EdgeBank.row
    unfold dictBase candSndBBase candFstBBase at sortedBefore
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (rowOps wide) initial safe
  have regs (r : Fin 15) (keep : some r ∉ (rowOps wide).map Op.destination) :
      (reg t r).val = (reg s r).val := by rw [out.1, RamLayoutStraight.eval_reg_eq _ _ _ keep]; rfl
  have cells (j : Nat) : (t.data[j]?).map Fin.val =
      ((I.setCell (S.row i.val) e.val).setCell (S.row i.val+1) (parent e).val).cell j := by
    rw [out.2]
    simp (disch := decide) only [eval, rowOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, regCell, cellReg, commuteWrite, Fin.val_mk,
      sortBase, parentBase, idx, dst, readEdge, readParent, Option.getD_some]
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (regs 2 (by simp [rowOps, Op.destination])).trans cursor.sorted
  · exact (regs 3 (by simp [rowOps, Op.destination])).trans cursor.parents
  · rw [out.1]
    simp (disch := decide) only [eval, rowOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, regCell, Fin.val_mk, idx]
  · exact (regs 10 (by simp [rowOps, Op.destination])).trans cursor.limit
  · rw [out.1 14]
    change I.reg 14 + 1 + 1 = S.row (i.val + 1)
    rw [dst]
    unfold Scan.EdgeBank.row
    omega
  · unfold atCell
    rw [cells]
    have distinct : S.row i.val ≠ S.row i.val + 1 := by omega
    simp [Image.setCell, distinct, e]
  · unfold atCell
    rw [cells]
    simp [Image.setCell, e]
  · intro j left right
    apply keepCell
    rw [cells]
    simp only [Image.setCell, left, right, ite_false]
    rfl

private def fill (wide : 8 ≤ 2 ^ bits) : Phase M :=
  PaperB.RamForestProgram.CountLoop.phase (row wide) 7 10

private theorem run_fill (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} {S : Scan.EdgeBank B} (G : Source S)
    {root : Fin n} (O : Order root) (parent : Fin n → Fin n)
    (cursor : Cursor G 0 s) (sorted : SortedIDs O s.data) (parents : Parents G parent s.data) :
    ∃ t work, work ≤ 12*(n-1)+2 ∧ run (fill wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t 10).val = n-1 ∧ Scan.EdgeWords S parent O t.data ∧
      (∀ j, j < S.base ∨ S.row (n-1) ≤ j → t.data[j]? = s.data[j]?) := by
  let P (k : Nat) (a : State M) : Prop :=
    Cursor G k a ∧ (∀ i : Fin (n-1), i.val < k →
      atCell a.data (S.row i.val) (O.edge i).val ∧ atCell a.data (S.row i.val+1) (parent (O.edge i)).val) ∧
      (∀ j, j < S.base ∨ S.row (n-1) ≤ j → a.data[j]? = s.data[j]?)
  have loop : Invariant (row wide) 7 10 input (n-1) 11 P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ regs mem old
      exact ⟨old.1.carry regs, by rw [mem]; exact old.2⟩
    · intro _ _ lt old
      rwa [old.1.position, old.1.limit]
    · intro _ old
      rw [old.1.position, old.1.limit]
      exact Nat.le_refl _
    · intro k a inside old
      have pastSort := G.aboveSort
      have pastParents := G.before
      have sortedA : SortedIDs O a.data := by
        intro i
        have fit := i.isLt
        have here : candSndABase n 0 + i.val < S.base := by
          unfold dictBase candSndBBase candFstBBase at pastSort
          omega
        unfold atCell
        rw [old.2.2 _ (Or.inl here)]
        exact sorted i
      have parentsA : Parents G parent a.data := by
        intro v
        have fit := v.isLt
        unfold atCell
        rw [old.2.2 _ (Or.inl (by omega))]
        exact parents v
      obtain ⟨t, ran, next, child, p, keep⟩ := run_row wide input a G O parent ⟨k, inside⟩ old.1 sortedA parentsA
      change ∀ j, j ≠ S.row k → j ≠ S.row k+1 → t.data[j]? = a.data[j]? at keep
      refine ⟨t, 11, Nat.le_refl _, ran, next, ?_, ?_⟩
      · intro i before
        by_cases eq : i.val = k
        · have same : i = (⟨k, inside⟩ : Fin (n-1)) := Fin.ext eq
          subst i
          exact ⟨child, p⟩
        have hi := old.2.1 i (by omega)
        unfold atCell at *
        constructor
        · rw [keep _ (by unfold Scan.EdgeBank.row; omega) (by unfold Scan.EdgeBank.row; omega)]
          exact hi.1
        · rw [keep _ (by unfold Scan.EdgeBank.row; omega) (by unfold Scan.EdgeBank.row; omega)]
          exact hi.2
      · intro j outside
        exact (keep j (by unfold Scan.EdgeBank.row at *; omega)
          (by unfold Scan.EdgeBank.row at *; omega)).trans (old.2.2 j outside)
  obtain ⟨t, work, _, cost, ran, _, _, h⟩ :=
    PaperB.RamForestProgram.CountLoop.run_phase loop s
      ⟨cursor, fun _ impossible => (Nat.not_lt_zero _ impossible).elim, fun _ _ => rfl⟩
  exact ⟨t, work, cost, ran, h.1.limit, fun i => h.2.1 i i.isLt, h.2.2⟩

private def finishOps (wide : 8 ≤ 2 ^ bits) : List (Op bits) :=
  [.constant 13 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 8) wide⟩,
    .add 0 10 13, .add 1 10 0, .read 11 13,
    .constant 13 ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 8) wide⟩, .read 5 13,
    .constant 13 ⟨5, Nat.lt_of_lt_of_le (by decide : 5 < 8) wide⟩, .read 14 13]

private def finish (wide : 8 ≤ 2 ^ bits) : Phase M := RamLayoutStraight.phase (finishOps wide)

set_option linter.unusedSimpArgs false in
private theorem run_finish (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} {S : Scan.EdgeBank B} (G : Source S) (root : Fin n)
    (header : Header G root s.data) (count : (reg s 10).val = n-1) :
    ∃ t, run (finish wide).code input 9 (Phase.initial s) = some ⟨t, 9⟩ ∧
      Init.Controls S root t ∧ t.data = s.data := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have pos := root.isLt
  have cb : I.reg 10 = n-1 := count
  have vCount : n - 1 + 1 = n := by omega
  have nodeEq : n - 1 + n = nodeCount n := by unfold nodeCount; omega
  have base : I.cell 1 = some B.base := header.union
  have rootId : I.cell 2 = some root.val := header.rootAt
  have edges : I.cell 5 = some S.base := header.destination
  have fit := B.fits
  have sep := S.before
  have first := G.aboveSort
  have second := G.before
  have low := dictLo n
  have safe : Fits workCap (finishOps wide) I := by
    simp (disch := decide) only [finishOps, Fits, Op.fits, Op.eval, regSame, regOther, cellReg,
      Fin.val_mk, cb, vCount, nodeEq, base, rootId, edges, Option.isSome_some, Option.getD_some,
      true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (finishOps wide) initial safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [out.1 0]
    change I.reg 10 + 1 = n
    rw [cb, vCount]
  · rw [out.1 1]
    change I.reg 10 + (I.reg 10 + 1) = nodeCount n
    rw [cb, vCount, nodeEq]
  · rw [out.1 11]
    change (I.cell 1).getD 0 = B.base
    rw [base]; rfl
  · rw [out.1 14]
    change (I.cell 5).getD 0 = S.base
    rw [edges]; rfl
  · rw [out.1 5]
    change (I.cell 2).getD 0 = root.val
    rw [rootId]; rfl
  · exact Array.ext_getElem? (fun j => keepCell j (out.2 j))

/-- Serialize the edge rows expected by reconstruction in one pass over
the sorted IDs. The parent and weight columns stay in place. -/
def gather (wide : 8 ≤ 2 ^ bits) : Phase M := pipelinePhase [setup wide, fill wide, finish wide]

theorem run_gather (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} {S : Scan.EdgeBank B} (G : Source S)
    {root : Fin n} (O : Order root) (parent : Fin n → Fin n)
    (header : Header G root s.data) (sortPtr : (reg s 1).val = candSndABase n 0)
    (count : (reg s 10).val = n - 1) (sorted : SortedIDs O s.data) (parents : Parents G parent s.data) :
    ∃ t work states, work ≤ 12*(n-1)+18 ∧
      run (gather wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (gather wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ Init.Controls S root t ∧
      Scan.EdgeWords S parent O t.data ∧
      (∀ j, j < S.base ∨ S.row (n-1) ≤ j → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, ra, init, ma⟩ := run_setup wide input s G root header sortPtr count
  obtain ⟨b, wb, cb, rb, countB, rows, mb⟩ := run_fill wide input a G O parent init
    (by rw [ma]; exact sorted) (by rw [ma]; exact parents)
  have setupLo : 6 ≤ S.base := by
    have h := dictLo n
    have first := G.aboveSort
    have second := G.before
    omega
  have headers : Header G root b.data := by
    have keep (j : Nat) (lo : j < 6) : b.data[j]? = s.data[j]? := by
      rw [mb j (Or.inl (by omega)), ma]
    constructor
    · unfold atCell; rw [keep _ (by decide)]; exact header.parents
    · unfold atCell; rw [keep _ (by decide)]; exact header.destination
    · unfold atCell; rw [keep _ (by decide)]; exact header.union
    · unfold atCell; rw [keep _ (by decide)]; exact header.rootAt
  obtain ⟨c, rc, controls, mc⟩ := run_finish wide input b G root headers countB
  have phases : PhasesRun input [setup wide, fill wide, finish wide] s (Phase.initial c)
      (6 + (wb + (9+1))) := .cons ra (.cons rb (.cons rc .nil))
  obtain ⟨t, states, regs, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  have keep (r : Fin 15) : reg t r = reg c r := MicroTableBuild.linked_register_eq regs r
  refine ⟨t, _, states, by omega, ran, trace, peak, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [keep, controls.nAt]
  · rw [keep, controls.mAt]
  · rw [keep, controls.baseAt]
  · rw [keep, controls.edgeAt]
  · rw [keep, controls.rootAt]
  · rwa [mem, Phase.initial_data, mc]
  · intro j outside
    rw [mem, Phase.initial_data, mc, mb j outside, ma]

end PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.Gather
