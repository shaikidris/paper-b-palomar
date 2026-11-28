module

public import PaperB.RamDropControlSetup
public import PaperB.RamDecodeDropSetup

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

namespace PaperB.StaticLookup.Occurrence.RamBoard

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout Slot)
open RamDropControl (Board)
open RamLadder (atCell)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (memory_eq)
open RamLayoutStraight (Op Image Fits eval eval_reg_eq)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def field (B : Board bits workCap) (word : workCap < 2 ^ bits)
    (k : Nat) (offset : k < 8) : Word bits :=
  ⟨B.base.val+k, Nat.lt_trans
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left offset _)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 12) _) B.fits)) word⟩

structure Saved (B : Board bits workCap) (data : Array (Word bits))
    (start finish base slot top dir : Nat) : Prop where
  fromSite : atCell data B.base.val start
  toSite : atCell data (B.base.val+1) finish
  baseRow : atCell data (B.base.val+2) base
  baseSlot : atCell data (B.base.val+3) slot
  neutral : atCell data (B.base.val+4) top
  directory : atCell data (B.base.val+6) dir

def BeforeScratch (B : Board bits workCap) (old new : Array (Word bits)) : Prop :=
  ∀ i, i < B.base.val+8 → new[i]? = old[i]?

theorem Saved.keep {B : Board bits workCap} {old new : Array (Word bits)}
    {start finish base slot top dir : Nat} (s : Saved B old start finish base slot top dir)
    (frame : BeforeScratch B old new) : Saved B new start finish base slot top dir := by
  have keep (i k : Nat) (below : i < B.base.val+8) (h : atCell old i k) : atCell new i k := by
    unfold atCell at *
    rw [frame i below]
    exact h
  exact ⟨keep _ _ (by omega) s.fromSite, keep _ _ (by omega) s.toSite,
    keep _ _ (by omega) s.baseRow, keep _ _ (by omega) s.baseSlot,
    keep _ _ (by omega) s.neutral, keep _ _ (by omega) s.directory⟩

private def store (B : Board bits workCap) (word : workCap < 2 ^ bits) (k : Nat) (offset : k < 8) (r : Fin 15) :
    List (Op bits) := [.constant 14 (field B word k offset), .store 14 r]

private def read (B : Board bits workCap) (word : workCap < 2 ^ bits) (k : Nat) (offset : k < 8) (r : Fin 15) :
    List (Op bits) := [.constant 14 (field B word k offset), .read r 14]

private def saveOps (B : Board bits workCap) (word : workCap < 2 ^ bits) : List (Op bits) :=
  store B word 0 (by decide) 10 ++ store B word 1 (by decide) 11 ++ store B word 2 (by decide) 2 ++
    store B word 3 (by decide) 12 ++ store B word 4 (by decide) 8 ++ store B word 6 (by decide) 9

/-- Save the selected occurrence and base slot across both weighted calls. -/
def save (B : Board bits workCap) (word : workCap < 2 ^ bits) : Phase M :=
  opsPhase (saveOps B word)

private theorem wordFrame {s t : State M} {ops : List (Op bits)}
    (eq : image t = eval ops (image s)) {i : Nat}
    (outside : (eval ops (image s)).cell i = (image s).cell i) :
    t.data[i]? = s.data[i]? := by
  apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
  exact (congrArg (fun V : Image => V.cell i) eq).trans outside

set_option linter.unusedSimpArgs false in
theorem run_save (B : Board bits workCap) (word : workCap < 2 ^ bits)
    (input : Input M) (s : State M) :
    ∃ t, run (save B word).code input 13 (Phase.initial s) = some ⟨t, 13⟩ ∧
      Saved B t.data ((image s).reg 10) ((image s).reg 11) ((image s).reg 2)
        ((image s).reg 12) ((image s).reg 8) ((image s).reg 9) ∧
      (∀ r : Fin 15, r ≠ 14 → (image t).reg r = (image s).reg r) ∧ B.Frame s.data t.data := by
  have safe : Fits workCap (saveOps B word) (image s) := by
    simp [saveOps, store, field, Fits, Op.eval, Op.fits, Image.setReg]
    have := B.fits
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  have written (i : Nat) : (image t).cell i = (eval (saveOps B word) (image s)).cell i :=
    congrArg (fun V : Image => V.cell i) eq
  refine ⟨t,ran,⟨?_,?_,?_,?_,?_,?_⟩,?_ ,?_⟩
  all_goals try
    change (image t).cell _ = _
    rw [written]
    simp [eval, saveOps, store, field, Op.eval, Image.setReg, Image.setCell, Nat.add_right_cancel_iff]
  · intro r keep
    rw [eq]
    apply eval_reg_eq
    simpa [saveOps, store, Op.destination] using keep
  · intro i outside
    apply wordFrame eq
    have misses : ∀ k < 8, i ≠ B.base.val+k := by
      intro k hk e
      rcases outside with h | h <;> omega
    have nz : i ≠ B.base.val := by simpa using misses 0 (by decide)
    simp [eval, saveOps, store, field, Op.eval, Image.setReg, Image.setCell, misses 1 (by decide), misses 2 (by decide),
      misses 3 (by decide), misses 4 (by decide), misses 6 (by decide), nz]

private def upperOps (B : Board bits workCap) (word : workCap < 2 ^ bits) : List (Op bits) :=
  store B word 5 (by decide) 1 ++ read B word 0 (by decide) 10 ++ read B word 1 (by decide) 11 ++ read B word 4 (by decide) 8 ++ read B word 6 (by decide) 9

/-- Save the lower result and reissue the same endpoints for the upper call. -/
def setupUpper (B : Board bits workCap) (word : workCap < 2 ^ bits) : Phase M :=
  opsPhase (upperOps B word)

set_option linter.unusedSimpArgs false in
theorem run_setupUpper (B : Board bits workCap) (word : workCap < 2 ^ bits)
    (input : Input M) (s : State M) {x z row slot top dir : Nat}
    (saved : Saved B s.data x z row slot top dir) :
    ∃ t, run (setupUpper B word).code input 11 (Phase.initial s) = some ⟨t, 11⟩ ∧
      (image t).reg 10 = x ∧ (image t).reg 11 = z ∧ (image t).reg 8 = top ∧
      (image t).reg 9 = dir ∧ atCell t.data (B.base.val+5) ((image s).reg 1) ∧
      (∀ j, j ≠ B.base.val+5 → t.data[j]? = s.data[j]?) := by
  have x0 : (image s).cell B.base.val = some x := saved.fromSite
  have x1 : (image s).cell (B.base.val+1) = some z := saved.toSite
  have x4 : (image s).cell (B.base.val+4) = some top := saved.neutral
  have x6 : (image s).cell (B.base.val+6) = some dir := saved.directory
  have safe : Fits workCap (upperOps B word) (image s) := by
    simp [upperOps, read, store, field, Fits, Op.eval, Op.fits, Image.setReg, Image.setCell,
      Nat.add_right_cancel_iff, x0, x1, x4, x6]
    have := B.fits
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t, ran, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    change (image t).cell _ = _
  all_goals try
    rw [eq]
    simp [eval, upperOps, read, store, field, Op.eval, Image.setReg, Image.setCell,
      Nat.add_right_cancel_iff, x0, x1, x4, x6]
  intro j other
  apply wordFrame eq
  simp [eval, upperOps, read, store, field, Op.eval, Image.setReg, Image.setCell, other]

private def finishOps (B : Board bits workCap) (word : workCap < 2 ^ bits) : List (Op bits) :=
  read B word 5 (by decide) 0 ++ read B word 2 (by decide) 2 ++ read B word 3 (by decide) 3 ++ [.constant 4 0]

/-- Restore the two encoded extrema and the arguments for the base join. -/
def finish (B : Board bits workCap) (word : workCap < 2 ^ bits) : Phase M :=
  opsPhase (finishOps B word)

set_option linter.unusedSimpArgs false in
theorem run_finish (B : Board bits workCap) (word : workCap < 2 ^ bits)
    (input : Input M) (s : State M) {row slot lower : Nat}
    (savedLow : atCell s.data (B.base.val+5) lower)
    (savedRow : atCell s.data (B.base.val+2) row)
    (savedSlot : atCell s.data (B.base.val+3) slot) :
    ∃ t, run (finish B word).code input 8 (Phase.initial s) = some ⟨t, 8⟩ ∧
      (image t).reg 0 = lower ∧ (image t).reg 1 = (image s).reg 1 ∧
      (image t).reg 2 = row ∧ (image t).reg 3 = slot ∧
      (image t).reg 4 = 0 ∧ t.data = s.data := by
  have x5 : (image s).cell (B.base.val+5) = some lower := savedLow
  have x2 : (image s).cell (B.base.val+2) = some row := savedRow
  have x3 : (image s).cell (B.base.val+3) = some slot := savedSlot
  have safe : Fits workCap (finishOps B word) (image s) := by
    simp [finishOps, read, field, Fits, Op.eval, Op.fits, Image.setReg, x5, x2, x3]
    have := B.fits
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t,ran,?_,?_,?_,?_,?_,memory_eq eq (fun _ => rfl)⟩ <;>
    rw [eq] <;> simp [eval, finishOps, read, field, Op.eval, Image.setReg, x5, x2, x3]

end PaperB.StaticLookup.Occurrence.RamBoard
