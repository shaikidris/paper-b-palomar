module

public import PaperB.RamForestSweepBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamLayoutAccumulate

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

structure Registers where
  cursor : Fin 15
  output : Fin 15
  outputCursor : output ≠ cursor
  oneCursor : 8 ≠ cursor
  oneOutput : 8 ≠ output

/-- An operand is either the current output for doubling or a live
    register that stays fixed while the output accumulates. -/
inductive Operand (R : Registers) where
  | current
  | fixed (source : Fin 15) (cursor : source ≠ R.cursor) (output : source ≠ R.output)

def Operand.register {R : Registers} (operand : Operand R) : Fin 15 :=
  match operand with
  | .current => R.output
  | .fixed source _ _ => source

def Operand.delta {R : Registers} (operand : Operand R) (s : State M) (x : Nat) : Nat :=
  match operand with
  | .current => x
  | .fixed source _ _ => (reg s source).val

def repeatAdd (delta : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => repeatAdd delta k (x + delta x)

theorem repeatAdd_ge (delta : Nat → Nat) (k x : Nat) : x ≤ repeatAdd delta k x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

theorem repeatAdd_fixed (k x d : Nat) : repeatAdd (fun _ => d) k x = x + k * d := by
  induction k generalizing x with
  | zero => simp [repeatAdd]
  | succ k ih =>
    rw [repeatAdd, ih, Nat.succ_mul]
    omega

theorem repeatAdd_current (k x : Nat) : repeatAdd id k x = 2 ^ k * x := by
  induction k generalizing x with
  | zero => simp [repeatAdd]
  | succ k ih =>
    rw [repeatAdd, ih, id_eq, ← Nat.two_mul x, ← Nat.mul_assoc, ← Nat.pow_succ]

def code (R : Registers) (operand : Operand R) : Program M :=
  #[.branchLt R.cursor 8 4 1, .add R.output R.output operand.register,
    .sub R.cursor R.cursor 8, .goto 0, .halt]

def phase (R : Registers) (operand : Operand R) : Phase M :=
  Phase.ofLast (code (hi := hi) (hw := hw) R operand) 4 rfl rfl rfl

private theorem steps_loop (R : Registers) (operand : Operand R) (input : Input M) (k : Nat) :
    ∀ (s : State M) (x : Nat), s.pc = 0 → (reg s R.cursor).val = k → (reg s 8).val = 1 →
      (reg s R.output).val = x → repeatAdd (operand.delta s) k x < 2 ^ bits →
      ∃ t, Steps (code (hi := hi) (hw := hw) R operand) input (4 * k + 1) s t ∧ t.pc = 4 ∧
        (reg t R.output).val = repeatAdd (operand.delta s) k x ∧ t.data = s.data ∧
        (∀ r : Fin 15, r ≠ R.cursor → r ≠ R.output → reg t r = reg s r) := by
  let rom := code (hi := hi) (hw := hw) R operand
  induction k with
  | zero =>
    intro s x pc cursor one regX _
    obtain ⟨t, decide, loc, keep, data⟩ := step_branchLt_true (input := input) (code := rom)
      (x := R.cursor) (y := 8) (yesPC := 4) (noPC := 1)
      (by rw [pc]; rfl) (by rw [cursor, one]; decide) (by change 4 < 5; decide)
    exact ⟨t, .cons decide (.zero t), loc, by rw [keep, regX]; rfl, data, fun r _ _ => keep r⟩
  | succ k ih =>
    intro s x pc cursor one regX fits
    obtain ⟨a, decide, apc, ka, da⟩ := step_branchLt_false (input := input) (code := rom)
      (x := R.cursor) (y := 8) (yesPC := 4) (noPC := 1)
      (by rw [pc]; rfl) (by rw [cursor, one]; omega) (by change 1 < 5; decide)
    have delta : (reg a operand.register).val = operand.delta s x := by
      rw [ka]
      cases operand with
      | current => exact regX
      | fixed source nc no => rfl
    have left : (reg a R.output).val = x := by rw [ka, regX]
    have smaller : x + operand.delta s x < 2 ^ bits :=
      Nat.lt_of_le_of_lt (repeatAdd_ge _ _ _) fits
    obtain ⟨b, add, bpc, sum, kb, db⟩ := step_add15_at (input := input) (code := rom)
      (d := R.output) (lhs := R.output) (rhs := operand.register)
      (by rw [apc]; rfl) (by rw [apc]; change 2 < 5; decide)
    have total : (reg b R.output).val = x + operand.delta s x := by
      rw [sum, WordOps.add_no_wrap _ _ (by rwa [left, delta]), left, delta]
    obtain ⟨c, sub, cpc, rem, kc, dc⟩ := step_sub15_at (input := input) (code := rom)
      (d := R.cursor) (lhs := R.cursor) (rhs := 8)
      (by rw [bpc, apc]; rfl) (by rw [bpc, apc]; change 3 < 5; decide)
    have bCursor : (reg b R.cursor).val = k + 1 := by rw [kb _ R.outputCursor.symm, ka, cursor]
    have bOne : (reg b 8).val = 1 := by rw [kb _ R.oneOutput, ka, one]
    let d : State M := {c with pc := 0}
    have go : step rom input c = some (.next d) :=
      step_goto_at (by rw [cpc, bpc, apc]; rfl) (by change 0 < 5; decide)
    have count : (reg d R.cursor).val = k := by
      change (reg c R.cursor).val = k
      rw [rem, sub_val_exact (by rw [bCursor, bOne]; omega), bCursor, bOne, Nat.add_sub_cancel]
    have stable (r : Fin 15) (nc : r ≠ R.cursor) (no : r ≠ R.output) : reg d r = reg s r := by
      change reg c r = reg s r
      rw [kc r nc, kb r no, ka]
    have dOne : (reg d 8).val = 1 := by rw [stable 8 R.oneCursor R.oneOutput, one]
    have out : (reg d R.output).val = x + operand.delta s x := by
      change (reg c R.output).val = _
      rw [kc _ R.outputCursor, total]
    have sameDelta : operand.delta d = operand.delta s := by
      cases operand with
      | current => rfl
      | fixed src nc no =>
        funext x
        change (reg d src).val = (reg s src).val
        rw [stable src nc no]
    obtain ⟨t, tail, loc, result, data, keep⟩ := ih d _ rfl count dOne out
      (by rw [sameDelta]; exact fits)
    have prefixSteps : Steps rom input 4 s d :=
      .cons decide (.cons add (.cons sub (.cons go (.zero d))))
    have cost : 4 * (k + 1) + 1 = 4 + (4 * k + 1) := by omega
    refine ⟨t, cost.symm ▸ prefixSteps.append tail, loc, ?_, ?_, ?_⟩
    · rw [result, sameDelta]
      rfl
    · rw [data]
      change c.data = s.data
      rw [dc, db, da]
    · intro r nc no
      rw [keep r nc no, stable r nc no]

/-- Execute precisely the additions and cursor updates accounted for
    by the allocation arithmetic, in the same arena as other phases. -/
theorem run_repeatAdd (R : Registers) (operand : Operand R) (input : Input M) (s : State M)
    {k x : Nat} (count : (reg s R.cursor).val = k) (one : (reg s 8).val = 1)
    (out : (reg s R.output).val = x) (fit : repeatAdd (operand.delta s) k x < 2 ^ bits) :
    ∃ t, run (phase (hi := hi) (hw := hw) R operand).code input
        (4 * k + 2) (Phase.initial s) = some ⟨t, 4 * k + 2⟩ ∧
      (reg t R.output).val = repeatAdd (operand.delta s) k x ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ R.cursor → r ≠ R.output → reg t r = reg s r) := by
  obtain ⟨t, steps, pc, answer, data, frame⟩ := steps_loop R operand input k (Phase.initial s) x
    rfl count one out fit
  have halt := step_halt_at (code := code (hi := hi) (hw := hw) R operand) (input := input) (s := t)
    (by rw [pc]; rfl)
  exact ⟨t, steps.halts halt, answer, data, frame⟩

end PaperB.StaticLookup.RamLayoutAccumulate
