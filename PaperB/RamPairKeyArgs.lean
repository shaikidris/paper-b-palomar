module

public import PaperB.RamPairTape

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace PaperB.StaticLookup.RamPairKeyArgs

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamDropControl (Board)
open Occurrence.RamPairTape (Tape)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (memory_eq)
open RamLayoutStraight (Op Image Fits eval eval_reg_eq)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
variable {board : Board bits workCap}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def address (T : Tape board) (word : workCap < 2^bits) (j : Nat) (fits : j < 11) : Word bits :=
  ⟨T.start+j, Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left fits _) T.fits) word⟩

private def saveOps (T : Tape board) (word : workCap < 2^bits) : List (Op bits) :=
  [.constant 10 (address T word 0 (by decide)), .store 10 6,
   .constant 10 (address T word 1 (by decide)), .store 10 7,
   .constant 10 (address T word 2 (by decide)), .store 10 11]

def save (T : Tape board) (word : workCap < 2^bits) : Phase M :=
  opsPhase (saveOps T word)

structure Request (T : Tape board) (m : Array (Word bits)) (x y t : Nat) : Prop where
  left : atCell m T.start x
  right : atCell m (T.start+1) y
  target : atCell m (T.start+2) t

theorem Request.keep {T : Tape board} {x y target : Nat} {a b : Array (Word bits)}
    (h : Request T a x y target) (frame : board.Frame a b) : Request T b x y target :=
  ⟨Occurrence.RamPairTape.cell_board (T := T) (k := 0) frame h.left,
   Occurrence.RamPairTape.cell_board (T := T) frame h.right,
   Occurrence.RamPairTape.cell_board (T := T) frame h.target⟩

private theorem unchanged {s t : State M} {ops : List (Op bits)} {j : Nat}
    (eq : image t = eval ops (image s)) (stable : (eval ops (image s)).cell j = (image s).cell j) :
    t.data[j]? = s.data[j]? := by
  apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
  exact (congrArg (fun I : Image => I.cell j) eq).trans stable

set_option linter.unusedSimpArgs false in
theorem run_save (T : Tape board) (word : workCap < 2^bits) (input : Input M) (s : State M) :
    ∃ t, run (save T word).code input 7 (Phase.initial s) = some ⟨t,7⟩ ∧
      Request T t.data ((image s).reg 6) ((image s).reg 7) ((image s).reg 11) ∧
      T.SuffixFrame s.data t.data ∧ (∀ r : Fin 15, r ≠ 10 → (image t).reg r = (image s).reg r) := by
  have safe : Fits workCap (saveOps T word) (image s) := by
    simp [saveOps, address, Fits, Op.eval, Op.fits, Image.setReg]
    have h : T.start+11 ≤ workCap := T.fits
    omega
  obtain ⟨a, ran, eq⟩ := run_ops input s _ safe
  have cell (i : Nat) : (image a).cell i = (eval (saveOps T word) (image s)).cell i :=
    congrArg (fun V : Image => V.cell i) eq
  refine ⟨a,ran,⟨?_,?_,?_⟩,?_,?_⟩
  all_goals try
    change (image a).cell _ = _
    rw [cell]
    simp [eval, saveOps, address, Op.eval, Image.setReg, Image.setCell, Nat.add_right_cancel_iff]
  · intro i outside
    apply unchanged eq
    have other (k : Nat) (fit : k < 11) : i ≠ T.start+k := by
      rcases outside with before | after <;> omega
    have nz : i ≠ T.start := by simpa using other 0 (by decide)
    simp [eval, saveOps, address, Op.eval, Image.setReg, Image.setCell, nz, other 1 (by decide),
      other 2 (by decide)]
  · intro r h
    rw [eq]
    exact eval_reg_eq _ _ _ (by simpa [saveOps, Op.destination] using h)

private def saveLabelOps (T : Tape board) (word : workCap < 2^bits) : List (Op bits) :=
  [.constant 1 (address T word 3 (by decide)), .store 1 11]

def saveLabel (T : Tape board) (word : workCap < 2^bits) : Phase M :=
  opsPhase (saveLabelOps T word)

set_option linter.unusedSimpArgs false in
theorem run_saveLabel (T : Tape board) (word : workCap < 2^bits) (input : Input M) (s : State M) :
    ∃ t, run (saveLabel T word).code input 3 (Phase.initial s) = some ⟨t,3⟩ ∧
      atCell t.data (T.start+3) ((image s).reg 11) ∧
      (∀ i, i ≠ T.start+3 → t.data[i]? = s.data[i]?) ∧
      (∀ r : Fin 15, r ≠ 1 → (image t).reg r = (image s).reg r) := by
  have safe : Fits workCap (saveLabelOps T word) (image s) := by
    simp [saveLabelOps, address, Fits, Op.eval, Op.fits, Image.setReg]
    have h : T.start+11 ≤ workCap := T.fits
    omega
  obtain ⟨a, ran, eq⟩ := run_ops input s _ safe
  refine ⟨a,ran,?_,?_,?_⟩
  · change (image a).cell _ = _
    rw [eq]
    simp [eval, saveLabelOps, address, Op.eval, Image.setReg, Image.setCell]
  · intro i other
    apply unchanged eq
    simp [eval, saveLabelOps, address, Op.eval, Image.setReg, Image.setCell, other]
  · intro r h
    rw [eq]
    exact eval_reg_eq _ _ _ (by simpa [saveLabelOps, Op.destination] using h)

private def keyOps (wide : 1 < 2^bits) (T : Tape board) (word : workCap < 2^bits)
    (descriptor : Word bits) : List (Op bits) :=
  [.constant 1 (address T word 0 (by decide)), .read 2 1,
   .constant 1 (address T word 1 (by decide)), .read 3 1,
   .constant 1 ⟨1,wide⟩, .add 2 2 1, .constant 8 descriptor,
   .read 4 8, .add 8 8 1, .read 5 8, .constant 8 0]

def keys (wide : 1 < 2^bits) (T : Tape board) (word : workCap < 2^bits)
    (descriptor : Word bits) : Phase M :=
  opsPhase (keyOps wide T word descriptor)

set_option linter.unusedSimpArgs false in
theorem run_keys (wide : 1 < 2^bits) (T : Tape board) (word : workCap < 2^bits)
    (descriptor : Word bits) (input : Input M) (s : State M)
    {x y v left right : Nat} (req : Request T s.data x y v)
    (leftFits : x+1 < 2^bits) (room : descriptor.val+2 ≤ workCap)
    (readLeft : atCell s.data descriptor.val left) (readRight : atCell s.data (descriptor.val+1) right) :
    ∃ t, run (keys wide T word descriptor).code input 12 (Phase.initial s) = some ⟨t,12⟩ ∧
      (image t).reg 0 = (image s).reg 0 ∧ (image t).reg 2 = x+1 ∧ (image t).reg 3 = y ∧
      (image t).reg 4 = left ∧ (image t).reg 5 = right ∧ (image t).reg 8 = 0 ∧ t.data = s.data := by
  have k0 : (image s).cell T.start = some x := req.left
  have k1 : (image s).cell (T.start+1) = some y := req.right
  have p0 : (image s).cell descriptor.val = some left := readLeft
  have p1 : (image s).cell (descriptor.val+1) = some right := readRight
  have safe : Fits workCap (keyOps wide T word descriptor) (image s) := by
    simp [keyOps, address, Fits, Op.eval, Op.fits, Image.setReg, k0,k1,p0,p1,leftFits]
    have h : T.start+11 ≤ workCap := T.fits
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t,ran,?_,?_,?_,?_,?_,?_,memory_eq eq (fun _ => rfl)⟩ <;>
    rw [eq] <;> simp [eval, keyOps, address, Op.eval, Image.setReg, k0,k1,p0,p1]

end PaperB.StaticLookup.RamPairKeyArgs
