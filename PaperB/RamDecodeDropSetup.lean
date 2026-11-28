module

public import PaperB.RamDropControl
public import PaperB.RamNativeDropSlots

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace PaperB.StaticLookup.RamDecodeDrops

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamDropControl (Board)
open RamDropSlots (KeyColumns)
open RamCanonicalDrops (Numbering PackedDrops)
open RamEndpointRows (Banks)
open RamLadder (atCell)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^bits} {hw : workCap ≤ 2 ^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Directory {n : Nat} (B : Banks n workCap) (data : Array (Word bits)) : Prop where
  records : atCell data B.descriptor B.records
  left : atCell data (B.descriptor+1) B.left
  right : atCell data (B.descriptor+2) B.right
  rows : atCell data (B.descriptor+3) B.rows

structure Params {n : Nat} (B : Banks n workCap) (pivot threshold : Nat) (s : State M) : Prop where
  pivotAt : (image s).reg 2 = pivot
  cutoffAt : (image s).reg 3 = threshold
  recBase : (image s).reg 4 = B.records
  leftBase : (image s).reg 5 = B.left
  rightBase : (image s).reg 6 = B.right
  rowBase : (image s).reg 7 = B.rows

theorem Params.keep {n : Nat} {B : Banks n workCap} {p h : Nat} {s t : State M}
    (v : Params B p h s) (f : ∀ r : Fin 15, 2 ≤ r.val → r.val ≤ 7 → (image t).reg r = (image s).reg r) :
    Params B p h t :=
  ⟨(f 2 (by decide) (by decide)).trans v.pivotAt, (f 3 (by decide) (by decide)).trans v.cutoffAt,
   (f 4 (by decide) (by decide)).trans v.recBase, (f 5 (by decide) (by decide)).trans v.leftBase,
   (f 6 (by decide) (by decide)).trans v.rightBase, (f 7 (by decide) (by decide)).trans v.rowBase⟩

private def lit (wide : 5 < 2^bits) (k : Nat) (bound : k ≤ 5) : Word bits :=
  ⟨k, Nat.lt_of_le_of_lt bound wide⟩

private def loadOps (wide : 5 < 2^bits) (board dir : Word bits) : List (Op bits) :=
  [.constant 1 board, .read 11 1,
   .constant 10 (lit wide 4 (by decide)), .add 10 10 1, .read 3 10,
   .constant 10 dir, .constant 14 (lit wide 1 (by decide)), .read 4 10,
   .add 10 10 14, .read 5 10, .add 10 10 14, .read 6 10, .add 10 10 14, .read 7 10,
   .add 11 6 11, .read 2 11, .add 2 2 14,
   .constant 10 (lit wide 5 (by decide)), .add 1 1 10, .constant 8 0, .constant 9 0]

/-- Load the starting pair's pivot and cutoff, set the four bank bases,
and initialize both output accumulators. The right hit stays in register 0. -/
def prepare (wide : 5 < 2^bits) (board dir : Word bits) : Phase M :=
  opsPhase (loadOps wide board dir)

theorem memory_eq {s t : State M} {ops : List (Op bits)} (same : image t = eval ops (image s))
    (frame : ∀ j, (eval ops (image s)).cell j = (image s).cell j) : t.data = s.data := by
  apply Array.ext_getElem?
  intro j
  apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
  exact (congrArg (fun I : Image => I.cell j) same).trans (frame j)

set_option linter.unusedSimpArgs false in
theorem run_prepare {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F} (D : Numbering H rank F valid)
    (wide : 5 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (C : Board bits workCap) (B : Banks F.size workCap) (dir : Word bits)
    (dirAt : dir.val = B.descriptor) (hd : Directory B s.data) (keys : KeyColumns D B s.data)
    (keyFit : H.vertexCount < 2^bits) (a : Fin F.size) {A : CutPair H}
    (key : (buildProperLossForest H rank).nodeKey? (D.image a) = some A)
    (start : atCell s.data C.base.val a.val) (cut : atCell s.data (C.base.val+4) (F.depthOf a.val)) :
    ∃ t, run (prepare (hi := hi) (hw := hw) wide C.base dir).code input 22 (Phase.initial s) = some ⟨t, 22⟩ ∧
      t.data = s.data ∧ Params B (A.snd.val+1) (F.depthOf a.val) t ∧
      (image t).reg 1 = C.base.val+5 ∧ (image t).reg 0 = (image s).reg 0 ∧
      (image t).reg 8 = 0 ∧ (image t).reg 9 = 0 := by
  let I := image s
  have rA : I.cell C.base.val = some a.val := start
  have rCut : I.cell (4+C.base.val) = some (F.depthOf a.val) := by
    rw [Nat.add_comm]; exact cut
  have r0 : I.cell dir.val = some B.records := by rw [dirAt]; exact hd.records
  have r1 : I.cell (dir.val+1) = some B.left := by rw [dirAt]; exact hd.left
  have r2 : I.cell (dir.val+1+1) = some B.right := by rw [dirAt]; exact hd.right
  have r3 : I.cell (dir.val+1+1+1) = some B.rows := by rw [dirAt]; exact hd.rows
  have pr : D.right a.val = A.snd.val := by
    rw [Numbering.right, D.key_val, key]
    rfl
  have rPivot : I.cell (B.right+a.val) = some A.snd.val := by rw [← pr]; exact keys.right a
  have safe : Fits workCap (loadOps wide C.base dir) I := by
    simp [loadOps, Fits, Op.fits, Op.eval, Image.setReg, lit, rA, rCut, r0,r1,r2,r3,rPivot]
    have p := C.fits
    have q := B.fits
    have r := B.descriptorBefore
    have k := B.rightBefore
    have z := a.isLt
    have hs := A.snd.isLt
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  have same (r : Fin 15) : (image t).reg r = (eval (loadOps wide C.base dir) I).reg r :=
    congrArg (fun V : Image => V.reg r) eq
  refine ⟨t, ran, memory_eq eq (fun _ => rfl), ⟨?_,?_,?_,?_,?_,?_⟩, ?_, same 0, same 8, same 9⟩
  · rw [same 2]; simp [eval, loadOps, Op.eval, Image.setReg, lit, rA,r0,r1,r2,r3,rPivot]
  · rw [same 3]; simp [eval, loadOps, Op.eval, Image.setReg, lit, rCut]
  · rw [same 4]; simp [eval, loadOps, Op.eval, Image.setReg, lit, r0]
  · rw [same 5]; simp [eval, loadOps, Op.eval, Image.setReg, lit, r1]
  · rw [same 6]; simp [eval, loadOps, Op.eval, Image.setReg, lit, r2]
  · rw [same 7]; simp [eval, loadOps, Op.eval, Image.setReg, lit, r3]
  · exact same 1

private def nextOps (wide : 1 < 2^bits) : List (Op bits) :=
  [.read 0 1, .constant 14 ⟨1, wide⟩, .add 1 1 14]

def next (wide : 1 < 2^bits) : Phase M := opsPhase (nextOps wide)

theorem run_next (wide : 1 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) {cursor child : Nat}
    (fit : cursor < workCap) (atCursor : (image s).reg 1 = cursor)
    (found : atCell s.data cursor child) :
    ∃ t, run (next (hi := hi) (hw := hw) wide).code input 4 (Phase.initial s) = some ⟨t, 4⟩ ∧
      t.data = s.data ∧ (image t).reg 0 = child ∧ (image t).reg 1 = cursor+1 ∧
      ∀ r : Fin 15, 2 ≤ r.val → r.val ≤ 9 → (image t).reg r = (image s).reg r := by
  have read : (image s).cell cursor = some child := found
  have safe : Fits workCap (nextOps wide) (image s) := by
    simp [nextOps, Fits, Op.fits, Op.eval, Image.setReg, atCursor, fit, read]
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  have same (r : Fin 15) := congrArg (fun V : Image => V.reg r) eq
  refine ⟨t, ran, memory_eq eq (fun _ => rfl), ?_, ?_, ?_⟩
  · rw [same 0]; simp [eval, nextOps, Op.eval, Image.setReg, atCursor, read]
  · rw [same 1]; simp [eval, nextOps, Op.eval, Image.setReg, atCursor]
  · intro r lo hi
    rw [same]
    apply RamLayoutStraight.eval_reg_eq
    have ne (j : Fin 15) (outside : j.val < 2 ∨ 9 < j.val) : r ≠ j :=
      fun eq => by rw [eq] at lo hi; omega
    simp [nextOps, Op.destination, ne 0 (by decide), ne 1 (by decide), ne 14 (by decide)]

end PaperB.StaticLookup.RamDecodeDrops
