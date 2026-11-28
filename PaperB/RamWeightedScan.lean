module

public import PaperB.RamCountLoop
public import PaperB.RamWeightedMerge

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.Scan

open LabelledQuotient
open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open PaperB.RamForestProgram.CountLoop (Invariant)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- A row of the supplied edge bank stores an original child ID and
its parent ID. This bank precedes all mutable union columns. -/
structure EdgeBank (B : Banks n (nodeCount n) workCap) where
  base : Nat
  before : base + 2 * (n - 1) ≤ B.base

def EdgeBank.row {B : Banks n (nodeCount n) workCap} (S : EdgeBank B) (i : Nat) : Nat :=
  S.base + 2 * i

def EdgeWords {B : Banks n (nodeCount n) workCap} (S : EdgeBank B)
    {root : Fin n} (parent : Fin n → Fin n) (O : Order root) (data : Array (Word bits)) : Prop :=
  ∀ i : Fin (n - 1),
    atCell data (S.row i.val) (O.edge i).val ∧
    atCell data (S.row i.val + 1) (parent (O.edge i)).val

structure Cursor {B : Banks n (nodeCount n) workCap} (S : EdgeBank B)
    (i : Nat) (s : State M) : Prop where
  vertices : (reg s 0).val = n
  nodes : (reg s 1).val = nodeCount n
  base : (reg s 11).val = B.base
  remaining : (reg s 4).val = n - 1 - i
  zero : (reg s 5).val = 0
  current : (reg s 14).val = S.row i

theorem Cursor.carry {B : Banks n (nodeCount n) workCap} {S : EdgeBank B}
    {i : Nat} {s t : State M} (h : Cursor S i s) (regs : ∀ r, reg t r = reg s r) :
    Cursor S i t := by
  constructor
  · rw [regs, h.vertices]
  · rw [regs, h.nodes]
  · rw [regs, h.base]
  · rw [regs, h.remaining]
  · rw [regs, h.zero]
  · rw [regs, h.current]

private def image (s : State M) : Image :=
  ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩

private theorem regSame (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem regOther (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem cellReg (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem noStores {s t : State M} (same : ∀ a : Nat, (s.data[a]?).map Fin.val = (t.data[a]?).map Fin.val) :
    s.data = t.data := by
  apply Array.ext_getElem?
  intro a
  exact Option.map_injective (f := (Fin.val : Word bits → Nat))
    (fun _ _ e => Fin.ext e) (same a)

private def loadOps (wide : 2 < 2 ^ bits) : List (Op bits) :=
  [.constant 13 ⟨1, Nat.lt_trans (by decide : 1 < 2) wide⟩,
    .subtract 4 4 13, .read 5 14, .copy 2 5, .add 13 14 13, .read 3 13]

private def loadPhase (wide : 2 < 2 ^ bits) : Phase M :=
  RamLayoutStraight.phase (loadOps wide)

set_option linter.unusedSimpArgs false in
private theorem run_load (wide : 2 < 2 ^ bits) (input : Input M) {s : State M}
    {B : Banks n (nodeCount n) workCap} (S : EdgeBank B)
    {root : Fin n} (parent : Fin n → Fin n) (O : Order root) (i : Fin (n - 1))
    (cursor : Cursor S i.val s) (edges : EdgeWords S parent O s.data) :
    ∃ t, run (loadPhase wide).code input 7 (Phase.initial s) = some ⟨t, 7⟩ ∧
      Request B (O.edge i) (joinId i) t ∧
      (reg t 2).val = (O.edge i).val ∧ (reg t 3).val = (parent (O.edge i)).val ∧
      reg t 14 = reg s 14 ∧ t.data = s.data := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have index : I.reg 14 = S.row i.val := cursor.current
  have rest : I.reg 4 = n - 1 - i.val := cursor.remaining
  have e : I.cell (S.row i.val) = some (O.edge i).val := (edges i).1
  have p : I.cell (S.row i.val + 1) = some (parent (O.edge i)).val := (edges i).2
  have fit := B.fits
  have sep := S.before
  have iLt := i.isLt
  have safe : Fits workCap (loadOps wide) I := by
    simp (disch := decide) only [loadOps, Fits, Op.fits, Op.eval, regSame, regOther,
      cellReg, Fin.val_mk, index, rest, e, p, Option.isSome_some, Option.getD_some,
      true_and, and_true]
    unfold EdgeBank.row
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (loadOps wide) initial safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, noStores out.2⟩
  · rw [out.1, RamLayoutStraight.eval_reg_eq _ _ 0 (by simp [loadOps, Op.destination])]
    exact cursor.vertices
  · rw [out.1, RamLayoutStraight.eval_reg_eq _ _ 1 (by simp [loadOps, Op.destination])]
    exact cursor.nodes
  · rw [out.1, RamLayoutStraight.eval_reg_eq _ _ 11 (by simp [loadOps, Op.destination])]
    exact cursor.base
  · rw [out.1]
    simp (disch := decide) only [eval, loadOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, Fin.val_mk, index, rest, e, p, Option.getD_some, joinId]
    change n - 1 - i.val - 1 = n - 1 - (i.val + 1)
    omega
  · rw [out.1]
    simp (disch := decide) only [eval, loadOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, Fin.val_mk, index, rest, e, p, Option.getD_some] <;> rfl
  · rw [out.1]
    simp (disch := decide) only [eval, loadOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, Fin.val_mk, index, rest, e, p, Option.getD_some] <;> rfl
  · rw [out.1]
    simp (disch := decide) only [eval, loadOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, Fin.val_mk, index, rest, e, p, Option.getD_some]
  · apply Fin.ext
    rw [out.1, RamLayoutStraight.eval_reg_eq _ _ 14 (by simp [loadOps, Op.destination])]
    rfl

private def advanceOps (wide : 2 < 2 ^ bits) : List (Op bits) :=
  [.constant 13 ⟨2, wide⟩, .add 14 14 13, .constant 5 0]

private def advancePhase (wide : 2 < 2 ^ bits) : Phase M :=
  RamLayoutStraight.phase (advanceOps wide)

private theorem run_advance (wide : 2 < 2 ^ bits) (input : Input M) {s : State M}
    {B : Banks n (nodeCount n) workCap} (S : EdgeBank B)
    (i : Fin (n - 1)) (edge : Fin n) (req : Request B edge (joinId i) s)
    (index : (reg s 14).val = S.row i.val) :
    ∃ t, run (advancePhase wide).code input 4 (Phase.initial s) = some ⟨t, 4⟩ ∧
      Cursor S (i.val+1) t ∧ t.data = s.data := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have indexI : I.reg 14 = S.row i.val := index
  have fit := B.fits
  have sep := S.before
  have iLt := i.isLt
  have safe : Fits workCap (advanceOps wide) I := by
    simp [advanceOps, Fits, Op.fits, Op.eval, Image.setReg, indexI, EdgeBank.row]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (advanceOps wide) initial safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, noStores out.2⟩
  · rw [out.1]; exact req.originalCount
  · rw [out.1]; exact req.nodeCount
  · rw [out.1]; exact req.base
  · rw [out.1]; exact req.join
  · rw [out.1]; rfl
  · rw [out.1]
    simp [eval, advanceOps, Op.eval, Image.setReg, indexI, EdgeBank.row]
    omega

private def worker (wide : 2 < 2 ^ bits) : Phase M :=
  pipelinePhase [loadPhase wide, mergePhase, advancePhase wide]

private theorem run_worker (wide : 2 < 2 ^ bits) (input : Input M) {s : State M}
    {B : Banks n (nodeCount n) workCap} (S : EdgeBank B)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) (O : Order root) (i : Fin (n - 1))
    (cursor : Cursor S i.val s) (edges : EdgeWords S parent O s.data)
    (columns : Columns B (sweep parent O i.val).1 s.data) :
    ∃ t work, work ≤ 12 * (n.log2 + 1) + 60 ∧
      run (worker wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Cursor S (i.val+1) t ∧ Columns B (sweep parent O (i.val+1)).1 t.data ∧
      (∀ a, a < B.base ∨ B.limit ≤ a → t.data[a]? = s.data[a]?) := by
  obtain ⟨a, load, request, child, parentId, pointer, sameA⟩ :=
    run_load wide input S parent O i cursor edges
  obtain ⟨b, wb, _, cb, merge, _, _, filled, requestB, pointerB, frame⟩ :=
    run_sweep_step T O i input a B request (by rw [sameA]; exact columns) child parentId
  have index : (reg b 14).val = S.row i.val := by rw [pointerB, pointer, cursor.current]
  obtain ⟨c, advance, next, sameC⟩ := run_advance wide input S i (O.edge i) requestB index
  have exec : PhasesRun input [loadPhase wide, mergePhase, advancePhase wide] s
      (Phase.initial c) (7 + (wb + (4 + 1))) := .cons load (.cons merge (.cons advance .nil))
  obtain ⟨t, _, regs, mem, ran, _, _⟩ := run_pipeline exec
  refine ⟨t, 7 + (wb + (4 + 1)), by omega, ?_, next.carry
    (MicroTableBuild.linked_register_eq regs), ?_, ?_⟩
  · simpa only [worker, pipelinePhase_code] using ran
  · rw [mem, Phase.initial_data, sameC]
    exact filled
  · intro j outside
    rw [mem, Phase.initial_data, sameC, frame _ outside, sameA]

def scanPhase (wide : 2 < 2 ^ bits) : Phase M :=
  PaperB.RamForestProgram.CountLoop.phase (worker wide) 5 4

/-- The packed sorted sweep consumes the given edge rows once in
order. All union writes stay within the five final columns. -/
theorem run_scan (wide : 2 < 2 ^ bits) (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} (S : EdgeBank B)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) (O : Order root)
    (cursor : Cursor S 0 s) (edges : EdgeWords S parent O s.data)
    (initial : Columns B (sweep parent O 0).1 s.data) :
    ∃ t work states, work ≤ (12 * (n.log2 + 1) + 61) * (n - 1) + 2 ∧
      run (scanPhase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (scanPhase wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      Cursor S (n-1) t ∧ Columns B (final parent O) t.data ∧
      (∀ a, a < B.base ∨ B.limit ≤ a → t.data[a]? = s.data[a]?) := by
  let P (k : Nat) (a : State M) : Prop :=
    Cursor S k a ∧ Columns B (sweep parent O k).1 a.data ∧
      (∀ j, j < B.base ∨ B.limit ≤ j → a.data[j]? = s.data[j]?)
  have loop : Invariant (worker wide) 5 4 input (n - 1) (12 * (n.log2 + 1) + 60) P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ regs mem h
      exact ⟨h.1.carry regs, by rw [mem]; exact h.2.1, by rw [mem]; exact h.2.2⟩
    · intro i a inside h
      rw [h.1.zero, h.1.remaining]
      omega
    · intro a h
      rw [h.1.zero, h.1.remaining]
      omega
    · intro i a inside h
      have src : EdgeWords S parent O a.data := by
        intro j
        have hJ := j.isLt
        have sep := S.before
        have left : S.row j.val < B.base := by unfold EdgeBank.row; omega
        have right : S.row j.val + 1 < B.base := by unfold EdgeBank.row; omega
        unfold atCell
        rw [h.2.2 _ (Or.inl left), h.2.2 _ (Or.inl right)]
        exact edges j
      obtain ⟨t, work, cost, ran, cursorT, cols, frame⟩ :=
        run_worker wide input S T O ⟨i, inside⟩ h.1 src h.2.1
      exact ⟨t, work, cost, ran, cursorT, cols,
        fun j outside => (frame j outside).trans (h.2.2 j outside)⟩
  obtain ⟨t, work, states, cost, ran, trace, peak, state⟩ :=
    PaperB.RamForestProgram.CountLoop.run_phase loop s ⟨cursor, initial, fun _ _ => rfl⟩
  exact ⟨t, work, states, cost, ran, trace, peak, state.1, state.2.1, state.2.2⟩

end PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.Scan
