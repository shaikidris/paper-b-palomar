module

public import PaperB.RamForestSweepBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamLayoutCounter

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

inductive Reduction where
  | halve
  | subtract

def Reduction.instruction {bits : Nat} (mode : Reduction) (cursor limit : Fin 15) : Instr bits 15 :=
  match mode with
  | .halve => .shr1 cursor cursor
  | .subtract => .sub cursor cursor limit

def Reduction.next (mode : Reduction) (x stop : Nat) : Nat :=
  match mode with
  | .halve => x / 2
  | .subtract => x - stop

structure Registers where
  cursor : Fin 15
  counter : Fin 15
  limit : Fin 15
  counterCursor : counter ≠ cursor
  limitCursor : limit ≠ cursor
  limitCounter : limit ≠ counter
  unitCursor : 8 ≠ cursor
  unitCounter : 8 ≠ counter

/-- Count halvings or subtractions down to a fixed limit. All source
    values except the cursor remain in their original registers. -/
def code (R : Registers) (mode : Reduction) (start : Word bits) : Program M :=
  #[.imm R.counter start, .branchLt R.cursor R.limit 5 2,
    mode.instruction R.cursor R.limit, .add R.counter R.counter 8, .goto 1, .halt]

def phase (R : Registers) (mode : Reduction) (start : Word bits) : Phase M :=
  Phase.ofLast (code (hi := hi) (hw := hw) R mode start) 5 rfl rfl (by cases mode <;> rfl)

private theorem shrink (R : Registers) (mode : Reduction) (start : Word bits) (input : Input M)
    {s : State M} {x limit : Nat} (pc : s.pc = 2)
    (cursor : (reg s R.cursor).val = x) (threshold : (reg s R.limit).val = limit) (active : limit ≤ x) :
    ∃ t, step (code (hi := hi) (hw := hw) R mode start) input s = some (.next t) ∧
      t.pc = 3 ∧ (reg t R.cursor).val = mode.next x limit ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ R.cursor → reg t r = reg s r) := by
  cases mode with
  | halve =>
    obtain ⟨t, op, loc, out, keep, data⟩ := step_shr15_at (input := input)
      (code := code (hi := hi) (hw := hw) R .halve start) (d := R.cursor) (src := R.cursor)
      (by rw [pc]; rfl) (by rw [pc]; change 3 < 6; decide)
    exact ⟨t, op, by rw [loc, pc], by rw [out, cursor]; rfl, data, keep⟩
  | subtract =>
    obtain ⟨t, op, loc, out, keep, data⟩ := step_sub15_at (input := input)
      (code := code (hi := hi) (hw := hw) R .subtract start)
      (d := R.cursor) (lhs := R.cursor) (rhs := R.limit)
      (by rw [pc]; rfl) (by rw [pc]; change 3 < 6; decide)
    have h : (reg s R.limit).val ≤ (reg s R.cursor).val := by rwa [threshold, cursor]
    exact ⟨t, op, by rw [loc, pc], by rw [out, sub_val_exact h, cursor, threshold]; rfl, data, keep⟩

private theorem count_loop (R : Registers) (mode : Reduction) (start : Word bits) (input : Input M)
    (limit : Nat) (remaining : Nat → Nat)
    (stop : ∀ x, x < limit → remaining x = 0)
    (again : ∀ x, limit ≤ x → remaining x = remaining (mode.next x limit) + 1)
    (fuel : Nat) : ∀ x, remaining x = fuel → ∀ k (s : State M),
    s.pc = 1 → (reg s R.cursor).val = x → (reg s R.limit).val = limit →
    (reg s R.counter).val = k → (reg s 8).val = 1 → k + fuel < 2 ^ bits →
    ∃ t, Steps (code (hi := hi) (hw := hw) R mode start) input (4 * fuel + 1) s t ∧
      t.pc = 5 ∧ (reg t R.counter).val = k + fuel ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ R.cursor → r ≠ R.counter → reg t r = reg s r) := by
  let rom := code (hi := hi) (hw := hw) R mode start
  induction fuel with
  | zero =>
    intro x rank k s pc cursor threshold count _ _
    have finished : x < limit := by
      by_cases h : x < limit
      · exact h
      · have := again x (by omega)
        omega
    obtain ⟨t, branch, loc, keep, data⟩ := step_branchLt_true (input := input) (code := rom)
      (x := R.cursor) (y := R.limit) (yesPC := 5) (noPC := 2)
      (by rw [pc]; rfl) (by rwa [cursor, threshold]) (by change 5 < 6; decide)
    exact ⟨t, .cons branch (.zero t), loc, by rw [keep, count]; rfl, data, fun r _ _ => keep r⟩
  | succ fuel ih =>
    intro x rank k s pc cursor threshold count unit fit
    have active : limit ≤ x := by
      by_cases h : limit ≤ x
      · exact h
      · have := stop x (by omega)
        omega
    obtain ⟨a, branch, apc, ka, da⟩ := step_branchLt_false (input := input) (code := rom)
      (x := R.cursor) (y := R.limit) (yesPC := 5) (noPC := 2)
      (by rw [pc]; rfl) (by rwa [cursor, threshold]) (by change 2 < 6; decide)
    obtain ⟨b, reduce, bpc, bx, db, kb⟩ := shrink R mode start input apc
      (by rw [ka, cursor]) (by rw [ka, threshold]) active
    obtain ⟨c, increment, cpc, out, kc, dc⟩ := step_add15_at (input := input) (code := rom)
      (d := R.counter) (lhs := R.counter) (rhs := 8)
      (by rw [bpc]; rfl) (by rw [bpc]; change 4 < 6; decide)
    have bCounter : (reg b R.counter).val = k := by rw [kb R.counter R.counterCursor, ka, count]
    have bUnit : (reg b 8).val = 1 := by rw [kb 8 R.unitCursor, ka, unit]
    have inc : (reg c R.counter).val = k + 1 := by
      rw [out, WordOps.add_no_wrap _ _ (by rw [bCounter, bUnit]; omega), bCounter, bUnit]
    let d : State M := {c with pc := 1}
    have go : step rom input c = some (.next d) :=
      step_goto_at (by rw [cpc, bpc]; rfl) (by change 1 < 6; decide)
    have nextRank : remaining (mode.next x limit) = fuel := by
      have := again x active
      omega
    obtain ⟨t, loop, loc, answer, data, keep⟩ := ih _ nextRank (k+1) d rfl
      (by change (reg c R.cursor).val = _; rw [kc _ R.counterCursor.symm, bx])
      (by change (reg c R.limit).val = _; rw [kc _ R.limitCounter, kb _ R.limitCursor, ka, threshold])
      inc (by change (reg c 8).val = _; rw [kc _ R.unitCounter, bUnit]) (by omega)
    have steps : Steps rom input 4 s d :=
      .cons branch (.cons reduce (.cons increment (.cons go (.zero d))))
    have cost : 4 * (fuel + 1) + 1 = 4 + (4 * fuel + 1) := by omega
    refine ⟨t, cost.symm ▸ steps.append loop, loc, by rw [answer]; omega, ?_, ?_⟩
    · rw [data]
      change c.data = s.data
      rw [dc, db, da]
    · intro r cx ct
      rw [keep r cx ct]
      change reg c r = reg s r
      rw [kc r ct, kb r cx, ka]

theorem run_count (R : Registers) (mode : Reduction) (start : Word bits) (input : Input M) (s : State M)
    {x limit : Nat} (remaining : Nat → Nat)
    (stop : ∀ x, x < limit → remaining x = 0)
    (again : ∀ x, limit ≤ x → remaining x = remaining (mode.next x limit) + 1)
    (cursor : (reg s R.cursor).val = x) (threshold : (reg s R.limit).val = limit)
    (unit : (reg s 8).val = 1) (fit : start.val + remaining x < 2 ^ bits) :
    ∃ t,
      run (phase (hi := hi) (hw := hw) R mode start).code input
        (4 * remaining x + 3) (Phase.initial s) = some ⟨t, 4 * remaining x + 3⟩ ∧
      (reg t R.counter).val = start.val + remaining x ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ R.cursor → r ≠ R.counter → reg t r = reg s r) := by
  let rom := code (hi := hi) (hw := hw) R mode start
  obtain ⟨a, init, apc, value, ka, da⟩ := step_imm_at (input := input) (code := rom)
    (s := Phase.initial s) (d := R.counter) (w := start) rfl (by change 1 < 6; decide)
  obtain ⟨t, loop, loc, count, data, keep⟩ := count_loop R mode start input limit remaining stop again
    (remaining x) x rfl start.val a apc
    (by rw [ka R.cursor R.counterCursor.symm]; exact cursor)
    (by rw [ka R.limit R.limitCounter]; exact threshold) (congrArg Fin.val value)
    (by rw [ka 8 R.unitCounter]; exact unit) fit
  have halted := step_halt_at (code := rom) (input := input) (s := t) (by rw [loc]; rfl)
  have work : 1 + (4 * remaining x + 1) + 1 = 4 * remaining x + 3 := by omega
  have ran := ((Steps.cons init (.zero a)).append loop).halts halted
  refine ⟨t, ?_, count, ?_, ?_⟩
  · change run rom input _ _ = _
    simpa only [work] using ran
  · rw [data, da]
    rfl
  · intro r cx ct
    rw [keep r cx ct, ka r ct]
    rfl

theorem log2_step (x : Nat) (h : 2 ≤ x) : x.log2 = (x / 2).log2 + 1 := by
  rw [Nat.log2_def x, ite_eq_left h]

theorem quotient_step {width x : Nat} (pos : 0 < width) (h : width ≤ x) :
    x / width = (x - width) / width + 1 := by
  have sum := Nat.sub_add_cancel h
  calc
    x / width = (x - width + 1 * width) / width := by rw [Nat.one_mul, sum]
    _ = (x - width) / width + 1 := Nat.add_mul_div_right _ _ pos

end PaperB.StaticLookup.RamLayoutCounter
