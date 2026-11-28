module

public import PaperB.RamDecodeDropSetup

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamPairCandidateArgs

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamDropControl (Board)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (memory_eq)
open RamLayoutStraight (Op Image Fits eval eval_reg_eq)
open RamLadder (atCell)
open RamForestProgram.DepthSeek (Records)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def addressWord (C : Board bits workCap) (word : workCap < 2^bits)
    (i : Nat) (inside : i < 12) : Word bits :=
  ⟨C.base.val+i, Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) C.fits) word⟩

private def stashOps (C : Board bits workCap) (word : workCap < 2^bits) : List (Op bits) :=
  [.constant 6 (addressWord C word 0 (by decide)), .store 6 11,
   .constant 6 (addressWord C word 1 (by decide)), .store 6 9,
   .constant 6 (addressWord C word 2 (by decide)), .store 6 8]

def stash (C : Board bits workCap) (word : workCap < 2^bits) : Phase M :=
  opsPhase (stashOps C word)

structure Saved (C : Board bits workCap) (data : Array (Word bits)) (target header records : Nat) : Prop where
  target : atCell data C.base.val target
  header : atCell data (C.base.val+1) header
  records : atCell data (C.base.val+2) records

set_option linter.unusedSimpArgs false in
theorem run_stash (C : Board bits workCap) (word : workCap < 2^bits) (input : Input M) (s : State M) :
    ∃ t, run (stash C word).code input 7 (Phase.initial s) = some ⟨t,7⟩ ∧
      Saved C t.data ((image s).reg 11) ((image s).reg 9) ((image s).reg 8) ∧
      C.Frame s.data t.data ∧ (∀ r : Fin 15, r ≠ 6 → (image t).reg r = (image s).reg r) := by
  have safe : Fits workCap (stashOps C word) (image s) := by
    simp [stashOps, addressWord, Fits, Op.eval, Op.fits, Image.setReg]
    have := C.fits
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  have cells (j : Nat) : (image t).cell j = (eval (stashOps C word) (image s)).cell j :=
    congrArg (fun V : Image => V.cell j) eq
  refine ⟨t,ran,⟨?_,?_,?_⟩,?_,?_⟩
  all_goals try
    change (image t).cell _ = _
    rw [cells]
    simp [eval, stashOps, addressWord, Op.eval, Image.setReg, Image.setCell, Nat.add_right_cancel_iff]
  · intro i outside
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ e => Fin.ext e)
    have away (k : Nat) (fit : k < 12) : i ≠ C.base.val+k := by
      rcases outside with before | after <;> omega
    have a0 : i ≠ C.base.val := by simpa using away 0 (by decide)
    rw [show (t.data[i]?).map Fin.val = (image t).cell i from rfl, cells]
    simp [eval, stashOps, addressWord, Op.eval, Image.setReg, Image.setCell, a0, away 1 (by decide), away 2 (by decide)]
    rfl
  · intro r distinct
    rw [eq]
    apply eval_reg_eq
    simpa [stashOps, Op.destination] using distinct

private def restoreOps (C : Board bits workCap) (word : workCap < 2^bits) : List (Op bits) :=
  [.constant 6 (addressWord C word 0 (by decide)), .read 3 6,
   .constant 6 (addressWord C word 1 (by decide)), .read 13 6,
   .constant 6 (addressWord C word 2 (by decide)), .read 8 6]

def restore (C : Board bits workCap) (word : workCap < 2^bits) : Phase M :=
  opsPhase (restoreOps C word)

set_option linter.unusedSimpArgs false in
theorem run_restore (C : Board bits workCap) (word : workCap < 2^bits) (input : Input M) (s : State M)
    {target header records : Nat} (saved : Saved C s.data target header records) :
    ∃ t, run (restore C word).code input 7 (Phase.initial s) = some ⟨t,7⟩ ∧
      (image t).reg 3 = target ∧ (image t).reg 13 = header ∧ (image t).reg 8 = records ∧
      (image t).reg 0 = (image s).reg 0 ∧ t.data = s.data := by
  have h0 : (image s).cell C.base.val = some target := saved.target
  have h1 : (image s).cell (C.base.val+1) = some header := saved.header
  have h2 : (image s).cell (C.base.val+2) = some records := saved.records
  have safe : Fits workCap (restoreOps C word) (image s) := by
    simp [restoreOps, addressWord, Fits, Op.eval, Op.fits, Image.setReg, h0, h1, h2]
    have := C.fits
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t,ran,?_,?_,?_,?_,memory_eq eq (fun _ => rfl)⟩ <;>
    rw [eq] <;> simp [eval, restoreOps, addressWord, Op.eval, Image.setReg, h0, h1, h2]

private def depthOps (wide : 1 < 2^bits) : List (Op bits) :=
  [.add 14 0 0, .add 14 14 0, .add 14 8 14,
   .constant 7 ⟨1,wide⟩, .add 14 14 7, .read 14 14, .add 14 14 7]

/-- Prepare the level just below the LCA from its packed depth record. -/
def depth (wide : 1 < 2^bits) : Phase M := opsPhase (depthOps wide)

set_option linter.unusedSimpArgs false in
theorem run_depth (wide : 1 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) {F : JumpForest} {records : Nat}
    (rows : Records records F s.data) (a : Fin F.size)
    (id : (image s).reg 0 = a.val) (base : (image s).reg 8 = records)
    (fit : F.depthOf a.val+1 < 2^bits) :
    ∃ t, run (depth wide).code input 8 (Phase.initial s) = some ⟨t,8⟩ ∧
      (image t).reg 14 = F.depthOf a.val+1 ∧
      (image t).reg 3 = (image s).reg 3 ∧ (image t).reg 13 = (image s).reg 13 ∧
      t.data = s.data := by
  have address : records+(a.val+a.val+a.val)+1 = records+(1+3*a.val) := by omega
  have cell : (image s).cell (records+(1+3*a.val)) = some (F.depthOf a.val) := by
    change (s.data[records+(1+3*a.val)]?).map Fin.val = _
    simpa only [Nat.add_assoc] using rows.depth a.val a.isLt
  have safe : Fits workCap (depthOps wide) (image s) := by
    simp [depthOps, Fits, Op.fits, Op.eval, Image.setReg, base, id, address, cell, fit]
    have h : records+3*F.size ≤ workCap := Nat.le_trans rows.fit (Nat.le_of_eq s.data_size)
    have b := a.isLt
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t,ran,?_,?_,?_,memory_eq eq (fun _ => rfl)⟩ <;>
    rw [eq] <;> simp [eval, depthOps, Op.eval, Image.setReg, base, id, address, cell]

end PaperB.StaticLookup.RamPairCandidateArgs
