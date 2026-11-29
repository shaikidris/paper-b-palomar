module

public import V14MeteredStep

@[expose] public section

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true

namespace PaperB.RamV14ROMBanks

open RamProgram RamProgram.PackedROM
open RamDagReach (layout16)

structure MeteredResult {bits : Nat} (L : Layout bits) where
  result : Result L
  operations : Nat

/-- Tail recursion over the same state and counters as the resident loop.
The work accumulator is an observation of the charged operations. -/
def runMetered {bits : Nat} {L : Layout bits} (next : State L → Costed (Transition L)) (control : Nat) :
    Nat → Nat → Nat → State L → Option (MeteredResult L)
  | 0, _, _, _ => none
  | k + 1, count, spent, s =>
    let event := next s
    let done := spent + event.work + control
    Option.casesOn event.value none fun transition =>
      Transition.casesOn transition
        (fun t => runMetered next control k (count + 1) done t)
        (fun t => some ⟨⟨t, count + 1⟩, done⟩)

theorem runMetered_of_runAccum {bits : Nat} {L : Layout bits} (next : State L → Costed (Transition L))
    (step : State L → Option (Transition L)) (controls limit : Nat)
    (agrees : ∀ s, (next s).value = step s) (bounded : ∀ s, (next s).work + controls ≤ limit)
    (fuel count spent : Nat) (start : State L) (out : Result L)
    (ran : runAccum step fuel count start = some out) :
    ∃ w, runMetered next controls fuel count spent start = some ⟨out, w⟩ ∧
      w + limit * count ≤ spent + limit * out.executed := by
  induction fuel generalizing count spent start with
  | zero => simp [runAccum] at ran
  | succ k ih =>
    unfold runAccum at ran
    unfold runMetered
    dsimp only
    rw [agrees]
    cases runStep : step start with
    | none => rw [runStep] at ran; contradiction
    | some stepOut =>
      cases stepOut with
      | halted t =>
        rw [runStep] at ran
        cases ran
        refine ⟨_, rfl, ?_⟩
        have bound := bounded start
        rw [Nat.mul_succ]
        omega
      | next t =>
        rw [runStep] at ran
        obtain ⟨w, done, cost⟩ := ih (count + 1) (spent + (next start).work + controls) t ran
        refine ⟨w, done, ?_⟩
        have bound := bounded start
        rw [Nat.mul_succ] at cost
        omega

theorem runTemplate_metered {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 16 ≤ 2 ^ bits) (rom : Array (TemplateRow small))
    (width : small ≤ bits) (p : Parameters bits) (input : Input (layout16 bits inputCap workCap hi hw))
    (fuel : Nat) (s : State (layout16 bits inputCap workCap hi hw))
    (out : Result (layout16 bits inputCap workCap hi hw))
    (ran : runTemplate rom width p input fuel s = some out) :
    ∃ w, runMetered (builderStepCosted wide (builderBanks rom) width (parameterBank p) input) 12 fuel 0 0 s =
        some ⟨out, w⟩ ∧ w ≤ 58 * out.executed := by
  have steps (state : State (layout16 bits inputCap workCap hi hw)) :
      (builderStepCosted wide (builderBanks rom) width (parameterBank p) input state).value =
        stepTemplate rom width p input state :=
    (builderStepCosted_value wide _ width p input state).trans (bankedBuilderStep_eq rom width p input state)
  have budget (state : State (layout16 bits inputCap workCap hi hw)) :
      (builderStepCosted wide (builderBanks rom) width (parameterBank p) input state).work + 12 ≤ 58 :=
    Nat.add_le_add_right (builderStepCosted_work wide _ width _ input state) 12
  obtain ⟨w, hit, bound⟩ := runMetered_of_runAccum _ _ 12 58 steps budget fuel 0 0 s out ran
  exact ⟨w, hit, by simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using bound⟩

theorem runResident_metered {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 16 ≤ 2 ^ bits) (rom : Array (Row small))
    (width : small ≤ bits) (input : Input (layout16 bits inputCap workCap hi hw))
    (fuel : Nat) (s : State (layout16 bits inputCap workCap hi hw))
    (out : Result (layout16 bits inputCap workCap hi hw))
    (ran : runResident rom width input fuel s = some out) :
    ∃ w, runMetered (queryStepCosted wide (banks rom) width input) 12 fuel 0 0 s =
        some ⟨out, w⟩ ∧ w ≤ 52 * out.executed := by
  have steps (state : State (layout16 bits inputCap workCap hi hw)) :
      (queryStepCosted wide (banks rom) width input state).value = stepResident rom width input state :=
    (queryStepCosted_value wide _ width input state).trans (bankedStep_eq rom width input state)
  have budget (state : State (layout16 bits inputCap workCap hi hw)) :
      (queryStepCosted wide (banks rom) width input state).work + 12 ≤ 52 :=
    Nat.add_le_add_right (queryStepCosted_work wide _ width input state) 12
  obtain ⟨w, hit, bound⟩ := runMetered_of_runAccum _ _ 12 52 steps budget fuel 0 0 s out ran
  exact ⟨w, hit, by simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using bound⟩

end PaperB.RamV14ROMBanks

#print axioms PaperB.RamV14ROMBanks.runTemplate_metered
#print axioms PaperB.RamV14ROMBanks.runResident_metered
