module

public import V14PackedPreparation
public import V14CSRInput
public import PaperB.RamV14Contract

@[expose] public section

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true

namespace PaperB.RamV14UniformBuild

open Machine (Word)
open RamProgram RamProgram.PackedROM
open OracleContract OracleContractV14
open OracleSealedIndexLayout (hdrTotalWords)
open RamDagReach (layout16 RawDagInput rawDagInputCap rawInputOfDigraph rawInputOfDigraph_valid)
open RamV14PackedPreparation (preparationROM preparationStorage run_packed_preparation)
open RamV14AddressSetup (filtReg treeReg capReg)
open RamDataSliceAdapter (liftReg)

theorem width_fits (n m : Nat) : 21 ≤ wordBits oracleWordSlackV14 n m :=
  Nat.add_le_add_right (one_le_L (n + m)) 20

def prepareWords {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wordWidth : 21 ≤ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) :
    Option (Parameters bits) :=
  let smallInput : Input (layout16 bits inputCap 0 hi (Nat.zero_le _)) :=
    ⟨input.words, input.size_eq⟩
  (runResident preparationROM wordWidth smallInput 44 (SealedBuild.initialState _)).map fun result =>
    ⟨reg result.finalState (liftReg filtReg), reg result.finalState (liftReg treeReg),
      reg result.finalState (liftReg capReg)⟩

def reportCore {bits : Nat} {L : Layout bits} (input : Input L)
    (hRegs : L.registerCount ≤ 2 ^ bits) (result : Result L) : Option (BuildObservation bits) :=
  let k := ((result.finalState.data[hdrTotalWords]?).map Fin.val).getD 0
  if hk : k ≤ L.workCap then
    let cfg : SealedBuild.SealLayout L := ⟨hRegs, k, hk⟩
    let retained := SealedBuild.copyPrefix cfg result.finalState
    some ⟨retained, result.executed + L.registerCount + L.workCap + retained.size,
      input.words.size + L.registerCount + L.workCap + retained.size, retained.size⟩
  else none

private theorem reportCore_run {bits : Nat} {L : Layout bits} (input : Input L)
    (hRegs : L.registerCount ≤ 2 ^ bits) (code : Program L) (fuel : Nat) :
    (run code input fuel (SealedBuild.initialState _)).bind (reportCore input hRegs) =
      RamSealedOracleObservation.executeSealedState code input fuel hRegs := by
  unfold RamSealedOracleObservation.executeSealedState RamSealedOracleObservation.observeSealedState
  cases run code input fuel (SealedBuild.initialState L) <;> rfl

private theorem bind_map_eq {α β γ : Type} (x : Option α) (f : α → Option β) (g : β → γ) :
    x.bind (fun a => (f a).map g) = (x.bind f).map g := by
  cases x <;> rfl

/-- A fixed code image is included in the live and retained bounds.
The operation multiplier is the selected per-operation charging budget;
the transfer theorem below keeps this choice explicit. -/
def charge {bits : Nat} (perCore allROM : Nat) (b : BuildObservation bits) : BuildObservation bits :=
  { b with operations := perCore * (b.operations + 44 + 64)
           peakLiveWords := b.peakLiveWords + allROM + 64
           retainedWords := b.retainedWords + allROM }

def observeInput {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (builderROM : Array (TemplateRow small))
    (wordWidth : 21 ≤ bits) (romWidth : small ≤ bits)
    (perCore allROM fuel : Nat) (regFit : 16 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) :
    Option (BuildObservation bits) :=
  (prepareWords wordWidth input).bind fun parameters =>
    (runTemplate builderROM romWidth parameters input fuel (SealedBuild.initialState _)).bind
      fun result => (reportCore input regFit result).map (charge perCore allROM)

/-- Executable entry point: the outgoing CSR supplied by the caller is
already in RAM. Graph dimensions determine the layout and fuel bound. -/
def observeRaw {small : Nat} (builderROM : Array (TemplateRow small)) (residentFits : small ≤ 21)
    (perCore auxiliaryROM n m : Nat)
    (input : Input (layout16 (wordBits oracleWordSlackV14 n m)
      (rawDagInputCap n m) (masterWorkCapV14 n m)
      (rawDagInputCap_fits_v14 n m) (masterWorkCapV14_fits n m))) :
    Option (BuildObservation (wordBits oracleWordSlackV14 n m)) :=
  let width := width_fits n m
  let allROM := storageWords preparationROM + templateStorageWords builderROM + auxiliaryROM
  observeInput builderROM width (Nat.le_trans residentFits width) perCore allROM
    (masterBuildFuelV14 n m) (Nat.le_trans (by decide : 16 ≤ 32) (masterV14_h32 n m)) input

/-- Graph-indexed view used for the comparison with the old specification. -/
def observe {small : Nat} (builderROM : Array (TemplateRow small)) (residentFits : small ≤ 21)
    (perCore auxiliaryROM : Nat) (g : Digraph) (r : Fin g.vertexCount) :
    Option (BuildObservation (wordBits oracleWordSlackV14 g.vertexCount g.arcCount)) :=
  let n := g.vertexCount
  let m := g.arcCount
  observeRaw builderROM residentFits perCore auxiliaryROM n m
    (rawInputOfDigraph g r (rawDagInputCap_fits_v14 n m) (masterWorkCapV14_fits n m))

theorem observeRaw_eq {small : Nat} (rom : Array (TemplateRow small)) (residentFits : small ≤ 21)
    (perCore auxiliaryROM : Nat) (g : Digraph) (r : Fin g.vertexCount)
    (input : Input (layout16 (wordBits oracleWordSlackV14 g.vertexCount g.arcCount)
      (rawDagInputCap g.vertexCount g.arcCount) (masterWorkCapV14 g.vertexCount g.arcCount)
      (rawDagInputCap_fits_v14 g.vertexCount g.arcCount) (masterWorkCapV14_fits g.vertexCount g.arcCount)))
    (valid : RawDagInput input g r) :
    observeRaw rom residentFits perCore auxiliaryROM g.vertexCount g.arcCount input =
      observe rom residentFits perCore auxiliaryROM g r := by
  rw [RamV14CSRInput.input_eq g r input valid]
  rfl

private theorem observeInput_refine {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (rom : Array (TemplateRow small))
    (wordWidth : 21 ≤ bits) (romWidth : small ≤ bits)
    (perCore allROM fuel : Nat) (regFit : 16 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) (p : Parameters bits)
    (code : Program (layout16 bits inputCap workCap hi hw))
    (computed : prepareWords wordWidth input = some p)
    (fit : code.size < 2 ^ bits)
    (image : rom.map (TemplateRow.resolve romWidth p) = pack code)
    {b : BuildObservation bits}
    (baseline : RamSealedOracleObservation.executeSealedState code input fuel regFit = some b) :
    observeInput rom wordWidth romWidth perCore allROM fuel regFit input =
      some (charge perCore allROM b) := by
  unfold observeInput
  rw [computed, Option.bind_some, runTemplate_eq rom romWidth p code input regFit fit image]
  rw [bind_map_eq, reportCore_run, baseline]
  rfl

/-- The loaded operands and original input determine the entire execution.
Only the fixed resident ROM is supplied. The reference program appears
in the proof, to connect the original correctness and cost theorems. -/
theorem observe_of_image {small : Nat} (rom : Array (TemplateRow small)) (residentFits : small ≤ 21)
    (reference : BuildCodeV14) (perCore auxiliaryROM : Nat)
    (g : Digraph) (r : Fin g.vertexCount)
    (fit : (reference g.vertexCount g.arcCount).size <
      2 ^ wordBits oracleWordSlackV14 g.vertexCount g.arcCount)
    (image : ∀ p : Parameters (wordBits oracleWordSlackV14 g.vertexCount g.arcCount),
      p.filteredArena.val = RamV14GlobalPack.filtBaseV14 g.vertexCount g.arcCount →
      p.treePointer.val = RamV14GlobalPack.gtPtrSlotV14 g.vertexCount g.arcCount →
      p.ownerCapacity.val = masterWorkCapV14 g.vertexCount g.arcCount / 64 →
      rom.map (TemplateRow.resolve (Nat.le_trans residentFits (width_fits _ _)) p) =
        pack (reference g.vertexCount g.arcCount))
    {b : BuildObservation (wordBits oracleWordSlackV14 g.vertexCount g.arcCount)}
    (baseline : executeBuilderV14 reference g r = some b) :
    observe rom residentFits perCore auxiliaryROM g r =
      some (charge perCore (220 + templateStorageWords rom + auxiliaryROM) b) := by
  let n := g.vertexCount
  let m := g.arcCount
  let hi := rawDagInputCap_fits_v14 n m
  let hw := masterWorkCapV14_fits n m
  let input := rawInputOfDigraph g r hi hw
  let zeroCap : 0 ≤ 2 ^ wordBits oracleWordSlackV14 n m := Nat.zero_le _
  let smallInput := rawInputOfDigraph g r hi zeroCap
  let start := SealedBuild.initialState (layout16 _ _ _ hi zeroCap)
  have valid := rawInputOfDigraph_valid g r hi zeroCap
  obtain ⟨t, prepared, a, k, c, _⟩ :=
    run_packed_preparation g r _ _ (width_fits n m) smallInput valid start
  let p : Parameters (wordBits oracleWordSlackV14 n m) :=
    ⟨reg t (liftReg filtReg), reg t (liftReg treeReg), reg t (liftReg capReg)⟩
  have computed : prepareWords (width_fits n m) input = some p := by
    unfold prepareWords
    dsimp only
    change (runResident preparationROM (width_fits n m) smallInput 44
      (FixedROM.Phase.initial start)).map _ = some p
    rw [prepared]
    rfl
  have n16 := Nat.le_trans (by decide : 16 ≤ 32) (masterV14_h32 n m)
  have same := observeInput_refine rom (width_fits n m)
    (Nat.le_trans residentFits (width_fits n m)) perCore
    (storageWords preparationROM + templateStorageWords rom + auxiliaryROM)
    (masterBuildFuelV14 n m) n16 input p (reference n m) computed fit (image p a k c) baseline
  simpa only [observe, observeRaw, preparationStorage] using same

/-- Explicit overhead on top of the established build bounds. -/
theorem charge_bounds {bits : Nat} (perCore allROM : Nat) (b : BuildObservation bits)
    (work live retained : Nat)
    (hwork : b.operations ≤ work) (hlive : b.peakLiveWords ≤ live)
    (hretained : b.retainedWords ≤ retained) :
    (charge perCore allROM b).operations ≤ perCore * (work + 108) ∧
    (charge perCore allROM b).peakLiveWords ≤ live + allROM + 64 ∧
    (charge perCore allROM b).retainedWords ≤ retained + allROM := by
  exact ⟨Nat.mul_le_mul_left _ (by omega), by simp [charge]; omega, by simp [charge]; omega⟩

/-- An input-dependent padded bytecode family cannot be the image of a
single fixed ROM, even when the operand words vary at every input size. -/
theorem no_padded_family {small : Nat} (rom : Array (TemplateRow small))
    (bits : Nat → Nat) (width : ∀ n, small ≤ bits n)
    (words : ∀ n, Parameters (bits n))
    (source : ∀ n, Array (Instr (bits n) 16)) :
    ¬ ∀ n, rom.map (TemplateRow.resolve (width n) (words n)) =
      pack (source n ++ Array.replicate (2 ^ n) .halt) := by
  intro proposed
  have lengths := congrArg Array.size (proposed rom.size)
  simp only [Array.size_map, pack, Array.size_append, Array.size_replicate] at lengths
  have lt := Nat.lt_two_pow_self (n := rom.size)
  omega

end PaperB.RamV14UniformBuild

#print axioms PaperB.RamV14UniformBuild.observe_of_image
#print axioms PaperB.RamV14UniformBuild.charge_bounds

#print axioms PaperB.RamV14UniformBuild.no_padded_family

#print axioms PaperB.RamV14UniformBuild.observeRaw_eq
