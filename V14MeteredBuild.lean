module

public import V14MeteredRun
public import V14MeteredSeal

@[expose] public section

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true

namespace PaperB.RamV14MeteredBuild

open RamProgram RamProgram.PackedROM RamV14ROMBanks
open RamDagReach (layout16)
open RamV14UniformBuild (prepareWords observeInput reportCore charge)
open RamV14PackedPreparation (preparationROM)
open RamV14AddressSetup (filtReg treeReg capReg)
open RamDataSliceAdapter (liftReg)
open OracleContract (BuildObservation)
open RamV14MeteredSeal (reportMetered reportMetered_refines)

private theorem executed_bound {bits : Nat} {L : Layout bits} (step : State L → Option (Transition L))
    (fuel count : Nat) (s : State L) (out : Result L)
    (ran : runAccum step fuel count s = some out) : out.executed ≤ count + fuel := by
  induction fuel generalizing s count with
  | zero => simp [runAccum] at ran
  | succ k ih =>
    unfold runAccum at ran
    split at ran
    · contradiction
    · cases ran
      change count + 1 ≤ count + (k + 1)
      omega
    · have := ih _ _ ran
      omega

def meterPrepareWith {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) (wide : 16 ≤ 2 ^ bits)
    (prep : Banks 21) (input : Input (layout16 bits inputCap workCap hi hw)) : Option (Parameters bits × Nat) :=
  let zeroInput : Input (layout16 bits inputCap 0 hi (Nat.zero_le _)) := ⟨input.words, input.size_eq⟩
  (runMetered (queryStepCosted wide prep width zeroInput)
      12 44 0 0 (SealedBuild.initialState _)).map fun m =>
    let t := m.result.finalState
    (⟨readReg t (4 : Fin 16), readReg t (5 : Fin 16), readReg t (6 : Fin 16)⟩, m.operations + 32)

abbrev meterPrepare {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) (wide : 16 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) :=
  meterPrepareWith width wide (banks preparationROM) input

theorem meterPrepare_refines {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) (wide : 16 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) {p : Parameters bits}
    (ok : prepareWords width input = some p) :
    ∃ work, meterPrepare width wide input = some (p, work) ∧ work ≤ 64 * 64 := by
  unfold prepareWords at ok
  dsimp only at ok
  let zeroInput : Input (layout16 bits inputCap 0 hi (Nat.zero_le _)) := ⟨input.words, input.size_eq⟩
  let start := SealedBuild.initialState (layout16 bits inputCap 0 hi (Nat.zero_le _))
  cases ran : runResident preparationROM width zeroInput 44 start with
  | none =>
    change (runResident preparationROM width zeroInput 44 start).map _ = some p at ok
    rw [ran] at ok
    contradiction
  | some out =>
    change (runResident preparationROM width zeroInput 44 start).map _ = some p at ok
    rw [ran, Option.map_some] at ok
    cases ok
    obtain ⟨w, measured, work⟩ := runResident_metered wide preparationROM width zeroInput 44 start out ran
    have budget := executed_bound _ 44 0 start out ran
    refine ⟨w + 32, ?_, by omega⟩
    unfold meterPrepare meterPrepareWith
    dsimp only
    erw [measured]
    rfl

def observeInputWith {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (prep : Banks 21) (body : BuilderBanks small)
    (width : 21 ≤ bits) (romWidth : small ≤ bits)
    (romSpace fuel : Nat) (wide : 16 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) : Option (BuildObservation bits) :=
  (meterPrepareWith width wide prep input).bind fun (p, prep) =>
    (runMetered (builderStepCosted wide body romWidth (parameterBank p) input)
      12 fuel 0 0 (SealedBuild.initialState _)).bind fun result =>
        reportMetered input wide result.result result.operations prep romSpace

abbrev observeMeteredInput {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (rom : Array (TemplateRow small))
    (width : 21 ≤ bits) (romWidth : small ≤ bits)
    (romSpace fuel : Nat) (wide : 16 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) :=
  observeInputWith (banks preparationROM) (builderBanks rom) width romWidth romSpace fuel wide input

/-- The pre-existing upper observation dominates the measured execution
and has exactly the same retained words and peak allocation. -/
theorem observeMeteredInput_refines {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (rom : Array (TemplateRow small))
    (width : 21 ≤ bits) (romWidth : small ≤ bits)
    (romSpace fuel : Nat) (wide : 16 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) {upper : BuildObservation bits}
    (ok : observeInput rom width romWidth 64 romSpace fuel wide input = some upper) :
    ∃ measured, observeMeteredInput rom width romWidth romSpace fuel wide input = some measured ∧
      measured.words = upper.words ∧ measured.operations ≤ upper.operations ∧
      measured.peakLiveWords = upper.peakLiveWords ∧ measured.retainedWords = upper.retainedWords := by
  unfold observeInput at ok
  cases prep : prepareWords width input with
  | none => rw [prep] at ok; contradiction
  | some p =>
    rw [prep, Option.bind_some] at ok
    let start := SealedBuild.initialState (layout16 bits inputCap workCap hi hw)
    cases ran : runTemplate rom romWidth p input fuel start with
    | none => rw [ran] at ok; contradiction
    | some result =>
      rw [ran, Option.bind_some] at ok
      cases core : reportCore input wide result with
      | none => rw [core] at ok; contradiction
      | some b =>
        rw [core, Option.map_some] at ok
        cases ok
        obtain ⟨pWork, pRan, pBound⟩ := meterPrepare_refines width wide input prep
        obtain ⟨w, concrete, work⟩ := runTemplate_metered wide rom romWidth p input fuel start result ran
        obtain ⟨observed, meter, eq, cost, peak, kept⟩ :=
          reportMetered_refines input wide result w pWork romSpace core work pBound
        refine ⟨observed, ?_, eq, cost, peak, kept⟩
        unfold observeMeteredInput observeInputWith
        change (meterPrepare width wide input).bind _ = _
        rw [pRan, Option.bind_some]
        change (runMetered (builderStepCosted wide (builderBanks rom) romWidth
          (parameterBank p) input) 12 fuel 0 0 start).bind _ = _
        rw [concrete, Option.bind_some]
        exact meter

end PaperB.RamV14MeteredBuild

#print axioms PaperB.RamV14MeteredBuild.meterPrepare_refines
#print axioms PaperB.RamV14MeteredBuild.observeMeteredInput_refines
