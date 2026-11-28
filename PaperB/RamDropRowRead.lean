module

public import PaperB.RamCanonicalDrops
public import PaperB.RamQuotientCopyOps
public import PaperB.StaticOccurrenceTree

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace PaperB.StaticLookup.RamDropSlots

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout)
open RamLadder (atCell)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)
open RamEndpointRows (Banks)
open RamForestProgram.DepthSeek (Records)
open RamCanonicalDrops (Numbering PackedDrops)
open _root_.EX24.PreStep (boundedJumpParent)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure KeyColumns {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F} (D : Numbering H rank F valid) (B : Banks F.size workCap)
    (data : Array (Word bits)) : Prop where
  records : Records B.records F data
  left : ∀ p : Fin F.size, atCell data (B.left+p.val) (D.left p.val)
  right : ∀ p : Fin F.size, atCell data (B.right+p.val) (D.right p.val)

private def small (wide : 3 < 2^bits) (k : Nat) (fit : k ≤ 3) : Word bits :=
  ⟨k, Nat.lt_of_le_of_lt fit wide⟩

private def readOps (wide : 3 < 2^bits) : List (Op bits) :=
  [.add 10 0 0, .add 10 10 0, .add 10 10 4, .read 10 10,
   .add 11 5 10, .read 11 11, .add 10 6 10, .read 10 10,
   .constant 14 (small wide 1 (by decide)), .add 10 10 14,
   .add 14 0 0, .add 14 14 14, .add 13 14 0, .add 13 7 13,
   .constant 12 (small wide 2 (by decide)), .add 13 13 12, .read 12 13,
   .constant 14 (small wide 1 (by decide)), .add 13 13 14, .read 13 13,
   .add 14 0 0, .add 14 14 14, .constant 0 (small wide 3 (by decide)), .add 14 14 0]

/-- Load both parent endpoint keys and both drop depths for one child.
The keys use the same one-based encoding, and register 14 holds the
first slot's occurrence leaf ID. The inputs and output accumulators
in registers 1 through 9 remain live. -/
def readEdge (wide : 3 < 2^bits) : Phase M := opsPhase (readOps wide)

structure EdgeFields {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat} {F : JumpForest}
    {valid : ValidJumpForest F} (D : Numbering H rank F valid) (e : Fin F.size) (t : State M) : Prop where
  leftKey : (reg t (liftReg 11)).val = D.left (F.parentOf e.val)
  rightKey : (reg t (liftReg 10)).val = D.right (F.parentOf e.val) + 1
  leftDepth : (reg t (liftReg 12)).val = (D.row (D.image e)).dropLeft
  rightDepth : (reg t (liftReg 13)).val = (D.row (D.image e)).dropRight
  firstLeaf : (reg t (liftReg 14)).val = (Occurrence.Site.drop e 0).id.val

set_option linter.unusedSimpArgs false in
theorem run_readEdge {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F} (D : Numbering H rank F valid)
    (wide : 3 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (B : Banks F.size workCap)
    (keyFit : H.vertexCount < 2^bits) (tables : KeyColumns D B s.data) (rows : PackedDrops D B s.data)
    (e : Fin F.size) (seen : (reg s (liftReg 0)).val = e.val)
    (rb : (reg s (liftReg 4)).val = B.records)
    (lb : (reg s (liftReg 5)).val = B.left) (sb : (reg s (liftReg 6)).val = B.right)
    (db : (reg s (liftReg 7)).val = B.rows) :
    ∃ t, run (readEdge (hi := hi) (hw := hw) wide).code input 25 (Phase.initial s) = some ⟨t, 25⟩ ∧
      EdgeFields D e t ∧ t.data = s.data ∧
      ∀ r : Fin 15, 1 ≤ r.val → r.val ≤ 9 → reg t (liftReg r) = reg s (liftReg r) := by
  let I := image s
  let parent := F.parentOf e.val
  let row := D.row (D.image e)
  have hp := valid.parentOf_lt_size e.isLt
  have edge : I.reg 0 = e.val := seen
  have recBase : I.reg 4 = B.records := rb
  have leftBase : I.reg 5 = B.left := lb
  have rightBase : I.reg 6 = B.right := sb
  have dropBase : I.reg 7 = B.rows := db
  have recordAddr : e.val+e.val+e.val+B.records = B.records+3*e.val := by omega
  have record : I.cell (B.records+3*e.val) = some parent := tables.records.parent e.val e.isLt
  have left : I.cell (B.left+parent) = some (D.left parent) := tables.left (boundedJumpParent valid e)
  have right : I.cell (B.right+parent) = some (D.right parent) := tables.right (boundedJumpParent valid e)
  have rowAddr : e.val+e.val+(e.val+e.val)+e.val = 5*e.val := by omega
  have dataRow := rows.row (D.image e)
  rw [D.packed_image] at dataRow
  have leftBirth : I.cell (B.rows+5*e.val+2) = some row.dropLeft := dataRow.dropLeft
  have rightBirth : I.cell (B.rows+5*e.val+2+1) = some row.dropRight := dataRow.dropRight
  have rightFit : D.right parent+1 < 2^bits := by
    unfold Numbering.right
    cases key : D.key parent with
    | none => change 1 < 2^bits; omega
    | some pair => change pair.snd.val + 1 < 2^bits; have := pair.snd.isLt; omega
  have safe : Fits workCap (readOps wide) I := by
    simp [readOps, Fits, Op.fits, Op.eval, Image.setReg, small, edge, recBase,leftBase,rightBase,
      dropBase, recordAddr, record, left, right, rowAddr, leftBirth, rightBirth, rightFit]
    have pSize : parent < F.size := hp
    have facts := B.fits
    have a := B.recordsBefore
    have b := B.leftBefore
    have c := B.rightBefore
    have d := e.isLt
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  have out (r : Fin 15) : (reg t (liftReg r)).val = (eval (readOps wide) I).reg r :=
    congrArg (fun V : Image => V.reg r) eq
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [out 11]
    simp [eval, readOps, Op.eval, Image.setReg, small, edge, recBase,leftBase, recordAddr, record, left]
    rfl
  · rw [out 10]
    simp [eval, readOps, Op.eval, Image.setReg, small, edge, recBase,rightBase, recordAddr, record, right]
    rfl
  · rw [out 12]
    simp [eval, readOps, Op.eval, Image.setReg, small, edge, dropBase, rowAddr, leftBirth]
    rfl
  · rw [out 13]
    simp [eval, readOps, Op.eval, Image.setReg, small, edge, dropBase, rowAddr, rightBirth]
    rfl
  · rw [out 14]
    simp [eval, readOps, Op.eval, Image.setReg, small, edge, Occurrence.Site.id]
    omega
  · apply Array.ext_getElem?
    intro j
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    exact congrArg (fun V : Image => V.cell j) eq
  · intro r lower upper
    apply Fin.ext
    rw [out]
    apply RamLayoutStraight.eval_reg_eq
    have other (x : Fin 15) (out : x.val = 0 ∨ 10 ≤ x.val) : r ≠ x :=
      fun h => by rw [h] at lower upper; omega
    simp [readOps, Op.destination, other 0 (by decide), other 10 (by decide), other 11 (by decide),
      other 12 (by decide), other 13 (by decide), other 14 (by decide)]

end PaperB.StaticLookup.RamDropSlots
