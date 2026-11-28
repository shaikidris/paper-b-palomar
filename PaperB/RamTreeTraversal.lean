module

public import PaperB.RamTreeRecordBuild
public import PaperB.RamDomAndStaticTree
public import PaperB.RamForestPackedFinish

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

namespace PaperB.StaticLookup.RamTreeTraversal

open LabelledQuotient
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout registers count cmd clk tinBase toutBase offsetBase childrenBase)
open RamForestProgram.Finish (Control ParentAt parentDegree rowPrefix parentFinishPhase
  run_parent_finish packed_parent_mass)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

variable {N bits workCap : Nat}

/-- Reserve the count, first positions and Euler visits below the two
traversal intervals and the reusable DFS workspace. -/
structure Banks (B : RamTreeRecords.Banks N workCap) where
  room : B.limit + 11*N + 2 ≤ workCap
  wordFit : B.limit + 11*N + 2 < 2^bits
  headerBefore : 3 ≤ B.parent

variable {B : RamTreeRecords.Banks N workCap}

def firstBase (B : RamTreeRecords.Banks N workCap) : Nat := B.limit + 1
def visitBase (B : RamTreeRecords.Banks N workCap) : Nat := firstBase B + N
def entryBase (B : RamTreeRecords.Banks N workCap) : Nat := visitBase B + 2*N
def stopBase (B : RamTreeRecords.Banks N workCap) : Nat := entryBase B + N
def stackBase (B : RamTreeRecords.Banks N workCap) : Nat := stopBase B + N

def finishArena (A : Banks (bits := bits) B) : RamForestProgram.Finish.Arena bits workCap N where
  base := stackBase B
  children := N
  room := by
    have h := A.room
    unfold stackBase stopBase entryBase visitBase firstBase
    omega
  wordFits := by
    have h := A.wordFit
    unfold stackBase stopBase entryBase visitBase firstBase
    omega

variable {inputCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

structure Header (B : RamTreeRecords.Banks N workCap) (data : Array (Word bits)) : Prop where
  parent : atCell data 0 B.parent
  depth : atCell data 1 B.depth
  count : atCell data 2 N
  eulerCount : atCell data B.limit N

theorem Header.keep {data after : Array (Word bits)} (h : Header B data)
    (frame : ∀ j, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = B.limit → after[j]? = data[j]?) :
    Header B after := by
  constructor
  · unfold atCell; rw [frame _ (Or.inl rfl)]; exact h.parent
  · unfold atCell; rw [frame _ (Or.inr (Or.inl rfl))]; exact h.depth
  · unfold atCell; rw [frame _ (Or.inr (Or.inr (Or.inl rfl)))]; exact h.count
  · unfold atCell; rw [frame _ (Or.inr (Or.inr (Or.inr rfl)))]; exact h.eulerCount

structure Intervals (B : RamTreeRecords.Banks N workCap) (root : Fin N)
    (parent : Fin N → Fin N) (depth : Fin N → Nat) (data : Array (Word bits)) : Prop where
  entry : ∀ v, atCell data (entryBase B + v.val) (LabelledQuotient.entry root parent depth v)
  stop : ∀ v, atCell data (stopBase B + v.val)
    (LabelledQuotient.entry root parent depth v + (dfsSubtree root parent depth v).length)

private def copySetupOps : List (Op bits) :=
  [.copy 11 1, .copy 9 0, .copy 2 0, .constant 10 0, .constant 7 0,
    .store 7 11, .store 5 4, .add 6 5 5, .store 6 9,
    .add 12 4 9, .store 12 9, .add 12 12 5, .add 6 9 9, .add 6 6 9, .add 12 12 6,
    .add 12 12 9, .add 12 12 9, .constant 8 0]

private def copySetup : Phase M := RamLayoutStraight.phase copySetupOps

private structure CopyReady (B : RamTreeRecords.Banks N workCap) (s : State M) : Prop where
  count : (reg s count).val = N
  zero : (reg s registers.zero).val = 0
  one : (reg s registers.one).val = 1
  fromBase : (reg s tinBase).val = B.parent
  toBase : (reg s toutBase).val = stackBase B
  remain : (reg s registers.remain).val = N
  clk : (reg s clk).val = 0
  root : (reg s cmd).val = 0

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

set_option linter.unusedSimpArgs false in
private theorem run_copySetup (input : Input M) (s : State M) (A : Banks (bits := bits) B)
    (pos : 0 < N) (cursor : RamTreeRecords.Cursor B N s) :
    ∃ t, run copySetup.code input 19 (Phase.initial s) = some ⟨t, 19⟩ ∧
      CopyReady B t ∧ Header B t.data ∧ (∀ j, 3 ≤ j → j < B.limit → t.data[j]? = s.data[j]?) := by
  let I : Image := ⟨fun r => (reg s r).val, fun j => (s.data[j]?).map Fin.val⟩
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have n : I.reg 0 = N := cursor.size
  have parent : I.reg 1 = B.parent := cursor.parent
  have dep : I.reg 4 = B.depth := cursor.depth
  have one : I.reg 5 = 1 := cursor.one
  have limit : B.depth + N = B.limit := rfl
  have dest : B.limit + 1 + (N+N+N) + N + N = stackBase B := by
    unfold stackBase stopBase entryBase visitBase firstBase
    omega
  have word := A.wordFit
  have room := A.room
  have safe : Fits workCap (copySetupOps (bits := bits)) I := by
    simp (disch := decide) only [copySetupOps, Fits, Op.fits, Op.eval,
      regSame, regOther, regCell, Fin.val_zero, n, parent, dep, one, limit, true_and, and_true]
    have lo : 3 ≤ B.limit := by
      have h := A.headerBefore
      have gap := B.apart
      unfold RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
      omega
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s copySetupOps init safe
  have cells (j : Nat) : (t.data[j]?).map Fin.val =
      ((((I.setCell 0 B.parent).setCell 1 B.depth).setCell 2 N).setCell B.limit N).cell j := by
    rw [out.2]
    simp (disch := decide) only [eval, copySetupOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, regCell, cellReg, commuteWrite, Fin.val_zero, n, parent, dep, one, limit]
  have limitLo : 3 ≤ B.limit := by
    have h := A.headerBefore
    have gap := B.apart
    unfold RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
    omega
  have get (j : Nat) (low : j < 3) : j ≠ B.limit := by omega
  refine ⟨t, ran, ⟨(out.1 9).trans n, out.1 7, (out.1 5).trans one, (out.1 11).trans parent,
    ?_, (out.1 2).trans n, out.1 10, out.1 8⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change (reg t 12).val = stackBase B
    rw [out.1 12]
    change I.reg 4 + I.reg 0 + I.reg 5 + (I.reg 0+I.reg 0+I.reg 0) + I.reg 0 + I.reg 0 = stackBase B
    rw [dep,n,one,limit,dest]
  · unfold atCell; rw [cells]; simp [Image.setCell, get 0 (by decide)]
  · unfold atCell; rw [cells]; simp [Image.setCell, get 1 (by decide)]
  · unfold atCell; rw [cells]; simp [Image.setCell, get 2 (by decide)]
  · unfold atCell; rw [cells]; simp [Image.setCell]
  · intro j low high
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    rw [cells]
    simp [Image.setCell, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
      show j ≠ B.limit by omega]
    rfl

private def finishSetupOps : List (Op bits) :=
  [.copy 1 12, .add 6 9 9, .add 11 1 6, .add 12 11 9, .add 13 12 9, .add 14 13 9, .add 14 14 5]

private def finishSetup : Phase M := RamLayoutStraight.phase finishSetupOps

set_option linter.unusedSimpArgs false in
private theorem run_finishSetup (input : Input M) (s : State M) (A : Banks (bits := bits) B)
    (zero : (reg s 7).val = 0) (one : (reg s 5).val = 1)
    (n : (reg s 9).val = N) (base : (reg s 12).val = stackBase B) (root : (reg s 8).val = 0) :
    ∃ t, run finishSetup.code input 8 (Phase.initial s) = some ⟨t, 8⟩ ∧
      Control (finishArena A) t ∧ (reg t cmd).val = 0 ∧ t.data = s.data := by
  let I : Image := ⟨fun r => (reg s r).val, fun j => (s.data[j]?).map Fin.val⟩
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have count : I.reg 9 = N := n
  have loc : I.reg 12 = stackBase B := base
  have step : I.reg 5 = 1 := one
  have fit := A.wordFit
  have safe : Fits workCap (finishSetupOps (bits := bits)) I := by
    simp (disch := decide) only [finishSetupOps, Fits, Op.fits, Op.eval, regSame, regOther,
      count, loc, step, true_and, and_true]
    unfold stackBase stopBase entryBase visitBase firstBase at *
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s finishSetupOps init safe
  refine ⟨t, ran, ⟨(out.1 9).trans n, (out.1 5).trans one, (out.1 7).trans zero,
    (out.1 1).trans base, ?_, ?_, ?_, ?_⟩, (out.1 8).trans root, ?_⟩
  · change (reg t 11).val = stackBase B + 2*N
    rw [out.1 11]
    change I.reg 12 + (I.reg 9+I.reg 9) = stackBase B + 2*N
    rw [loc,count]
    omega
  · change (reg t 12).val = stackBase B + 3*N
    rw [out.1 12]
    change I.reg 12 + (I.reg 9+I.reg 9) + I.reg 9 = stackBase B + 3*N
    rw [loc,count]
    omega
  · change (reg t 13).val = stackBase B + 4*N
    rw [out.1 13]
    change I.reg 12 + (I.reg 9+I.reg 9) + I.reg 9 + I.reg 9 = stackBase B + 4*N
    rw [loc,count]
    omega
  · change (reg t 14).val = stackBase B + 5*N + 1
    rw [out.1 14]
    change I.reg 12 + (I.reg 9+I.reg 9) + I.reg 9 + I.reg 9 + I.reg 9 + I.reg 5 = stackBase B+5*N+1
    rw [loc,count,step]
    omega
  · apply Array.ext_getElem?
    intro j
    exact Option.map_injective (f := (Fin.val : Word bits → Nat))
      (fun _ _ eq => Fin.ext eq) (out.2 j)

def build : Phase M :=
  pipelinePhase [copySetup, RamDomAndStaticTree.copyLoopPhase hi hw, finishSetup, parentFinishPhase]

/-- Run the existing DFS interval builder with the parents copied from
the actual tree. Its workspace is separate from all static source banks. -/
theorem run_build (input : Input M) (s : State M) (A : Banks (bits := bits) B)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) (rootId : root.val = 0)
    (cursor : RamTreeRecords.Cursor B N s) (parents : RamTreeRecords.ParentAt B parent s.data) :
    ∃ t work states, work ≤ 113*N + 74 ∧
      run build.code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace build.code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ Header B t.data ∧
      Intervals B root parent depth t.data ∧
      (∀ j, 3 ≤ j → j < B.limit → t.data[j]? = s.data[j]?) := by
  let arena := finishArena A
  have pos := root.isLt
  have big := A.room
  have wide := A.wordFit
  have sep := B.apart
  have endBefore : B.records ≤ B.limit := by
    unfold RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
    omega
  have sourceBelow : B.parent+N ≤ B.limit := Nat.le_trans sep endBefore
  have entryAt : arena.base - 2*N = entryBase B := by
    change stackBase B - 2*N = entryBase B
    unfold stackBase stopBase
    omega
  have endEntry : B.limit < entryBase B := by unfold entryBase visitBase firstBase; omega
  have endStack : B.limit < stackBase B := by unfold stackBase stopBase entryBase visitBase firstBase; omega
  have limitLo : 3 ≤ B.limit := Nat.le_trans A.headerBefore (Nat.le_trans (Nat.le_add_right _ _) sourceBelow)
  obtain ⟨a, ra, ready, header, keepA⟩ := run_copySetup input s A (Nat.zero_lt_of_lt pos) cursor
  obtain ⟨b, rb, zero, one, n, copied, keepB, regs⟩ :=
    RamDomAndStaticTree.run_copyLoop_frame (input := input) (Q := N) (src := B.parent)
      (dst := stackBase B) (len := N) (by omega)
      (by unfold stackBase stopBase entryBase visitBase firstBase; omega)
      (Or.inl (by omega)) (by omega) a ready.zero ready.one ready.count ready.fromBase ready.toBase ready.remain ready.clk
  have base : (reg b 12).val = stackBase B := by
    rw [regs 12 (by decide) (by decide) (by decide)]
    exact ready.toBase
  have rootB : (reg b 8).val = 0 := by
    rw [regs 8 (by decide) (by decide) (by decide)]
    exact ready.root
  obtain ⟨c, rc, controls, rootC, memC⟩ := run_finishSetup input b A zero one n base rootB
  have supplied : ParentAt arena parent c.data := by
    intro v
    change atCell c.data (stackBase B+v.val) (parent v).val
    unfold atCell
    have fit := v.isLt
    have low := A.headerBefore
    rw [memC, copied _ fit, keepA _ (by omega) (by omega)]
    exact parents v
  let x : PackedStaticLayout.Input N :=
    ⟨root, PackedStaticLayout.tabulate parent, PackedStaticLayout.tabulate depth⟩
  have peq : x.parent.read = parent := funext (PackedStaticLayout.read_tabulate _)
  have deq : x.depth.read = depth := funext (PackedStaticLayout.read_tabulate _)
  have treeX : ValidDepthTree x.root x.parent.read x.depth.read := by
    rw [peq,deq]
    exact tree
  have mass : rowPrefix (parentDegree root parent) N ≤ arena.children := by
    have spec := packed_parent_mass x treeX
    have fact : rowPrefix (parentDegree root parent) N = N-1 := by
      simpa only [peq] using spec
    rw [fact]
    exact Nat.sub_le _ _
  have reserved : 2*N ≤ arena.base := by
    change 2*N ≤ stackBase B
    unfold stackBase stopBase
    omega
  obtain ⟨d, _, wd, en, st, md, bound, rd, _, _⟩ :=
    run_parent_finish input (a := arena) tree mass (Nat.le_refl N) reserved c controls
      (rootC.trans rootId.symm) supplied
  rw [← RamForestProgram.Finish.parentFinishPhase_code] at rd
  have phases : PhasesRun input [copySetup, RamDomAndStaticTree.copyLoopPhase hi hw,
      finishSetup, parentFinishPhase] s (Phase.initial d) (19+(7*N+2+(8+(wd+1)))) :=
    .cons ra (.cons rb (.cons rc (.cons rd .nil)))
  obtain ⟨t, states, _, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  have before (j : Nat) (low : j ≤ B.limit) : t.data[j]? = a.data[j]? := by
    rw [mem, Phase.initial_data, md _ (by rw [entryAt]; omega), memC, keepB _ (Or.inl (by omega))]
  refine ⟨t, _, states, by omega, ran, trace, peak, header.keep ?_, ⟨?_, ?_⟩, ?_⟩
  · intro j loc
    exact before _ (by omega)
  · intro v
    have semantic := (ForestLayout.layout_bucket_correct _ root parent depth tree
      (ForestLayout.bucketChildLists_get root parent)).2.2 v
    unfold atCell
    rw [mem, Phase.initial_data, ← entryAt, en, Array.getElem?_eq_getElem]
    · exact congrArg some semantic.1
    · rw [ForestLayout.State.entries_size]; exact v.isLt
  · intro v
    have semantic := (ForestLayout.layout_bucket_correct _ root parent depth tree
      (ForestLayout.bucketChildLists_get root parent)).2.2 v
    unfold atCell stopBase
    rw [mem, Phase.initial_data, ← entryAt, st, Array.getElem?_eq_getElem]
    · exact congrArg some semantic.2
    · rw [ForestLayout.State.ends_size]; exact v.isLt
  · intro j low high
    rw [before _ (by omega), keepA _ low high]

end PaperB.StaticLookup.RamTreeTraversal
