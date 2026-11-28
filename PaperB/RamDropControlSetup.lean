module

public import PaperB.RamDropSchedule
public import PaperB.RamQuotientCopy

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace PaperB.StaticLookup.RamDropControl

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout)
open RamWeightedWindow (Scratch)
open RamLadder (atCell)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)
open RamForestProgram.DepthSeek (Records)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- Eight controller words followed by the four writable words of a
weighted query. All input records and resident tables are outside it. -/
structure Board (bits cap : Nat) where
  base : Word bits
  fits : base.val+12 ≤ cap

def Board.scratch (B : Board bits workCap) : Scratch workCap := ⟨B.base.val+8, B.fits⟩

def Board.cutoff (B : Board bits workCap) (fits : workCap < 2^bits) : Word bits :=
  ⟨B.base.val+4, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 12) _) B.fits) fits⟩

def Board.Outside (B : Board bits workCap) (j : Nat) : Prop :=
  j < B.base.val ∨ B.base.val+12 ≤ j

def Board.Frame (B : Board bits workCap) (original current : Array (Word bits)) : Prop :=
  ∀ j, B.Outside j → current[j]? = original[j]?

theorem Board.Frame.trans {B : Board bits workCap} {x y z : Array (Word bits)}
    (xy : B.Frame x y) (yz : B.Frame y z) : B.Frame x z :=
  fun j outside => (yz j outside).trans (xy j outside)

def Board.Separate (B : Board bits workCap) (base words : Nat) : Prop :=
  base+words ≤ B.base.val ∨ B.base.val+12 ≤ base

theorem Board.Separate.outside {B : Board bits workCap} {base words : Nat}
    (S : B.Separate base words) {j : Nat} (fit : j < words) : B.Outside (base+j) := by
  unfold Board.Outside
  rcases S with left | right <;> omega

private def lit (wide : 6 < 2^bits) (k : Nat) (fit : k ≤ 6) : Word bits :=
  ⟨k, Nat.lt_of_le_of_lt fit wide⟩

/-- Save the two endpoints and directory addresses and read the cutoff
from the starting node's original packed depth column. -/
private def startOps (wide : 6 < 2^bits) (base : Word bits) : List (Op bits) :=
  [.constant 4 base, .constant 1 (lit wide 1 (by decide)),
   .store 4 10, .add 4 4 1, .store 4 11, .add 4 4 1,
   .store 4 9, .add 4 4 1, .store 4 7, .add 4 4 1,
   .add 2 10 10, .add 2 2 10, .add 2 2 7, .add 2 2 1, .read 2 2, .store 4 2]

def start (wide : 6 < 2^bits) (base : Word bits) : Phase M := opsPhase (startOps wide base)

structure Saved (B : Board bits workCap) (a c dir records cutoff : Nat)
    (data : Array (Word bits)) : Prop where
  left : atCell data B.base.val a
  right : atCell data (B.base.val+1) c
  directory : atCell data (B.base.val+2) dir
  records : atCell data (B.base.val+3) records
  cutoff : atCell data (B.base.val+4) cutoff

theorem Saved.keep {B : Board bits workCap} {a c dir records cutoff : Nat}
    {x y : Array (Word bits)} (saved : Saved B a c dir records cutoff x)
    (keep : ∀ j, j < B.base.val+5 → y[j]? = x[j]?) :
    Saved B a c dir records cutoff y := by
  constructor <;> unfold atCell
  · rw [keep _ (by omega)]; exact saved.left
  · rw [keep _ (by omega)]; exact saved.right
  · rw [keep _ (by omega)]; exact saved.directory
  · rw [keep _ (by omega)]; exact saved.records
  · rw [keep _ (by omega)]; exact saved.cutoff

private theorem reg_after {s t : State M} {ops : List (Op bits)}
    (eq : image t = eval ops (image s)) (r : Fin 15) :
    (reg t (liftReg r)).val = (eval ops (image s)).reg r :=
  congrArg (fun V : Image => V.reg r) eq

private theorem word_after {s t : State M} {ops : List (Op bits)}
    (eq : image t = eval ops (image s)) (j : Nat)
    (keep : (eval ops (image s)).cell j = (image s).cell j) :
    t.data[j]? = s.data[j]? := by
  apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
  exact (congrArg (fun V : Image => V.cell j) eq).trans keep

set_option linter.unusedSimpArgs false in
theorem run_start {F : JumpForest} (wide : 6 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (B : Board bits workCap) (a c : Fin F.size)
    {dir records : Nat} (packed : Records records F s.data)
    (apart : B.Separate records (3*F.size))
    (ra : (reg s (liftReg 10)).val = a.val) (rc : (reg s (liftReg 11)).val = c.val)
    (rd : (reg s (liftReg 9)).val = dir) (rr : (reg s (liftReg 7)).val = records) :
    ∃ t, run (start (hi := hi) (hw := hw) wide B.base).code input 17 (Phase.initial s) = some ⟨t, 17⟩ ∧
      Saved B a.val c.val dir records (F.depthOf a.val) t.data ∧ B.Frame s.data t.data ∧
      (reg t (liftReg 10)).val = a.val ∧ (reg t (liftReg 11)).val = c.val ∧
      (reg t (liftReg 9)).val = dir := by
  let I := image s
  let pos := records+3*a.val+1
  have posBound : pos < workCap := by have f := packed.fit; rw [s.data_size] at f; change _ ≤ workCap at f; have := a.isLt; dsimp [pos]; omega
  have posOutside : B.Outside pos := by
    rw [show pos = records+(3*a.val+1) by dsimp [pos]; omega]
    exact apart.outside (by have := a.isLt; omega)
  have dp : I.cell pos = some (F.depthOf a.val) := by
    dsimp [I, image, pos]
    rw [show records+3*a.val+1 = records+1+3*a.val by omega]
    exact packed.depth a.val a.isLt
  have ia : I.reg 10 = a.val := ra
  have ic : I.reg 11 = c.val := rc
  have id : I.reg 9 = dir := rd
  have ir : I.reg 7 = records := rr
  have fit := B.fits
  have apart0 : pos ≠ B.base.val := by unfold Board.Outside at posOutside; omega
  have apart1 : pos ≠ B.base.val+1 := by unfold Board.Outside at posOutside; omega
  have apart2 : pos ≠ B.base.val+1+1 := by unfold Board.Outside at posOutside; omega
  have apart3 : pos ≠ B.base.val+1+1+1 := by unfold Board.Outside at posOutside; omega
  have addr : a.val+a.val+a.val+records+1 = pos := by dsimp [pos]; omega
  have safe : Fits workCap (startOps wide B.base) I := by
    simp [startOps, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell, lit,
      ia, ir, addr, apart0, apart1, apart2, apart3, dp]
    have := a.isLt
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  have cell (j : Nat) := congrArg (fun V : Image => V.cell j) eq
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
    (reg_after eq 10).trans ra, (reg_after eq 11).trans rc, (reg_after eq 9).trans rd⟩
  · unfold atCell
    change (image t).cell B.base.val = _
    rw [cell B.base.val]
    change (eval (startOps wide B.base) I).cell B.base.val = _

    have n2 : B.base.val ≠ B.base.val+1+1 := by omega
    have n3 : B.base.val ≠ B.base.val+1+1+1 := by omega
    have n4 : B.base.val ≠ B.base.val+1+1+1+1 := by omega
    simp [eval, startOps, Op.eval, Image.setReg, Image.setCell, lit, ia, ic, id, ir, n2,n3,n4]
  · unfold atCell
    change (image t).cell (B.base.val+1) = _
    rw [cell (B.base.val+1)]
    change (eval (startOps wide B.base) I).cell (B.base.val+1) = _

    simp [eval, startOps, Op.eval, Image.setReg, Image.setCell, lit, ia, ic, id, ir]
  · unfold atCell
    change (image t).cell (B.base.val+2) = _
    rw [cell (B.base.val+2)]
    change (eval (startOps wide B.base) I).cell (B.base.val+2) = _

    simp [eval, startOps, Op.eval, Image.setReg, Image.setCell, lit, ia, ic, id, ir]
  · unfold atCell
    change (image t).cell (B.base.val+3) = _
    rw [cell (B.base.val+3)]
    change (eval (startOps wide B.base) I).cell (B.base.val+3) = _

    simp [eval, startOps, Op.eval, Image.setReg, Image.setCell, lit, ia, ic, id, ir]
  · unfold atCell
    change (image t).cell (B.base.val+4) = _
    rw [cell (B.base.val+4)]
    change (eval (startOps wide B.base) I).cell (B.base.val+4) = _

    simp [eval, startOps, Op.eval, Image.setReg, Image.setCell, lit, ia, ir, addr, apart0, apart1, apart2, apart3, dp]
  · intro j outside
    apply word_after eq
    unfold Board.Outside at outside
    have n0 : j ≠ B.base.val := by omega
    have n1 : j ≠ B.base.val+1 := by omega
    have n2 : j ≠ B.base.val+1+1 := by omega
    have n3 : j ≠ B.base.val+1+1+1 := by omega
    have n4 : j ≠ B.base.val+1+1+1+1 := by omega
    simp [eval, startOps, Op.eval, Image.setReg, Image.setCell, lit, n0,n1,n2,n3,n4]

/-- Preserve the returned first edge and initialize the left result to
zero before choosing whether any residual calls are necessary. -/
private def saveOps (wide : 6 < 2^bits) (base : Word bits) : List (Op bits) :=
  [.constant 4 base, .constant 1 (lit wide 5 (by decide)), .add 4 4 1, .store 4 0,
   .constant 1 (lit wide 1 (by decide)), .add 4 4 1, .constant 8 0, .store 4 8]

def saveMain (wide : 6 < 2^bits) (base : Word bits) : Phase M := opsPhase (saveOps wide base)

set_option linter.unusedSimpArgs false in
theorem run_saveMain (wide : 6 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (B : Board bits workCap) :
    ∃ t, run (saveMain (hi := hi) (hw := hw) wide B.base).code input 9 (Phase.initial s) = some ⟨t, 9⟩ ∧
      (reg t (liftReg 8)).val = 0 ∧ (reg t (liftReg 0)).val = (reg s (liftReg 0)).val ∧
      atCell t.data (B.base.val+5) (reg s (liftReg 0)).val ∧ atCell t.data (B.base.val+6) 0 ∧
      (∀ j, j ≠ B.base.val+5 → j ≠ B.base.val+6 → t.data[j]? = s.data[j]?) := by
  have room := B.fits
  have safe : Fits workCap (saveOps wide B.base) (image s) := by
    simp [saveOps, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell, lit]
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t, ran, reg_after eq 8, reg_after eq 0, ?_, ?_, ?_⟩
  · unfold atCell
    change (image t).cell (B.base.val+5) = _
    rw [congrArg (fun V : Image => V.cell (B.base.val+5)) eq]
    simp [eval, saveOps, Op.eval, Image.setReg, Image.setCell, lit] <;> rfl
  · unfold atCell
    change (image t).cell (B.base.val+6) = _
    rw [congrArg (fun V : Image => V.cell (B.base.val+6)) eq]
    simp [eval, saveOps, Op.eval, Image.setReg, Image.setCell, lit] <;> rfl
  · intro j n5 n6
    apply word_after eq
    simp [eval, saveOps, Op.eval, Image.setReg, Image.setCell, lit, n5, show j ≠ B.base.val+5+1 from n6]

end PaperB.StaticLookup.RamDropControl

namespace PaperB.StaticLookup.RamDropControl

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout)
open RamLadder (atCell)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)
open RamForestProgram.DepthSeek (Records)
open _root_.EX24.PreStep (boundedJumpParent)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def leftOps (wide : 6 < 2^bits) (base : Word bits) : List (Op bits) :=
  [.constant 4 base, .read 10 4, .constant 1 (lit wide 2 (by decide)), .add 4 4 1,
   .read 9 4, .constant 1 (lit wide 1 (by decide)), .add 4 4 1, .read 7 4,
   .add 2 0 0, .add 2 2 0, .add 2 7 2, .read 11 2]

def setupLeft (wide : 6 < 2^bits) (base : Word bits) : Phase M := opsPhase (leftOps wide base)

set_option linter.unusedSimpArgs false in
theorem run_setupLeft {F : JumpForest} {valid : ValidJumpForest F} (wide : 6 < 2^bits)
    (word : workCap < 2^bits) (input : Input M) (s : State M) (B : Board bits workCap)
    (a c e : Fin F.size) {dir records cutoff : Nat}
    (packed : Records records F s.data) (control : Saved B a.val c.val dir records cutoff s.data)
    (hit : (reg s (liftReg 0)).val = e.val) :
    ∃ t, run (setupLeft (hi := hi) (hw := hw) wide B.base).code input 13 (Phase.initial s) = some ⟨t, 13⟩ ∧
      (reg t (liftReg 9)).val = dir ∧ (reg t (liftReg 10)).val = a.val ∧
      (reg t (liftReg 11)).val = (boundedJumpParent valid e).val ∧ t.data = s.data := by
  let I := image s
  have h0 : I.cell B.base.val = some a.val := control.left
  have h2 : I.cell (B.base.val+2) = some dir := control.directory
  have h3 : I.cell (B.base.val+2+1) = some records := control.records
  have addr : records+(e.val+e.val+e.val) = records+3*e.val := by omega
  have body : I.cell (records+3*e.val) = some (F.parentOf e.val) := packed.parent e.val e.isLt
  have bound : records+3*e.val < workCap := by
    have h := packed.fit
    rw [s.data_size] at h
    change _ ≤ workCap at h
    have := e.isLt
    omega
  have hitI : I.reg 0 = e.val := hit
  have room := B.fits
  have safe : Fits workCap (leftOps wide B.base) I := by
    simp [leftOps, Fits, Op.fits, Op.eval, Image.setReg, lit, h0,h2,h3, hitI, addr, body]
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t, ran, ?_, ?_, ?_, ?_⟩
  · rw [reg_after eq 9]
    change (eval (leftOps wide B.base) I).reg 9 = _
    simp [eval, leftOps, Op.eval, Image.setReg, lit, h0,h2,h3]
  · rw [reg_after eq 10]
    change (eval (leftOps wide B.base) I).reg 10 = _
    simp [eval, leftOps, Op.eval, Image.setReg, lit, h0,h2,h3]
  · rw [reg_after eq 11]
    change (eval (leftOps wide B.base) I).reg 11 = F.parentOf e.val
    simp [eval, leftOps, Op.eval, Image.setReg, lit, h0,h2,h3, hitI, addr, body]
  · apply Array.ext_getElem?
    intro j
    exact word_after eq j rfl

private def rightOps (wide : 6 < 2^bits) (base : Word bits) : List (Op bits) :=
  [.constant 4 base, .constant 1 (lit wide 1 (by decide)), .add 4 4 1, .read 11 4,
   .add 4 4 1, .read 9 4, .constant 4 base, .constant 1 (lit wide 5 (by decide)), .add 4 4 1,
   .read 10 4, .constant 1 (lit wide 1 (by decide)), .add 4 4 1, .store 4 0]

def setupRight (wide : 6 < 2^bits) (base : Word bits) : Phase M := opsPhase (rightOps wide base)

set_option linter.unusedSimpArgs false in
theorem run_setupRight (wide : 6 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (B : Board bits workCap)
    {a c dir records cutoff main : Nat} (control : Saved B a c dir records cutoff s.data)
    (first : atCell s.data (B.base.val+5) main) :
    ∃ t, run (setupRight (hi := hi) (hw := hw) wide B.base).code input 14 (Phase.initial s) = some ⟨t, 14⟩ ∧
      (reg t (liftReg 9)).val = dir ∧ (reg t (liftReg 10)).val = main ∧
      (reg t (liftReg 11)).val = c ∧ atCell t.data (B.base.val+6) (reg s (liftReg 0)).val ∧
      (∀ j, j ≠ B.base.val+6 → t.data[j]? = s.data[j]?) := by
  let I := image s
  have h1 : I.cell (B.base.val+1) = some c := control.right
  have h2 : I.cell (B.base.val+1+1) = some dir := control.directory
  have h5 : I.cell (B.base.val+5) = some main := first
  have room := B.fits
  have safe : Fits workCap (rightOps wide B.base) I := by
    simp [rightOps, Fits, Op.fits, Op.eval, Image.setReg, lit, h1,h2,h5]
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t, ran, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_after eq 9]
    change (eval (rightOps wide B.base) I).reg 9 = _
    simp [eval, rightOps, Op.eval, Image.setReg, Image.setCell, lit, h1,h2,h5]
  · rw [reg_after eq 10]
    change (eval (rightOps wide B.base) I).reg 10 = _
    simp [eval, rightOps, Op.eval, Image.setReg, Image.setCell, lit, h1,h2,h5]
  · rw [reg_after eq 11]
    change (eval (rightOps wide B.base) I).reg 11 = _
    simp [eval, rightOps, Op.eval, Image.setReg, Image.setCell, lit, h1,h2,h5]
  · unfold atCell
    change (image t).cell (B.base.val+6) = _
    rw [congrArg (fun V : Image => V.cell (B.base.val+6)) eq]
    change (eval (rightOps wide B.base) I).cell (B.base.val+6) = _
    simp [eval, rightOps, Op.eval, Image.setReg, Image.setCell, lit, h1,h2,h5]
    rfl
  · intro j keep
    apply word_after eq
    simp [eval, rightOps, Op.eval, Image.setReg, Image.setCell, lit, h1,h2,h5,
      show j ≠ B.base.val+5+1 from keep]

end PaperB.StaticLookup.RamDropControl
