module

public import V14AddressSetup
public import V14PackedROM
public import V14WidthTransport

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14PackedPreparation

open RamProgram RamProgram.FixedROM RamProgram.PackedROM
open RamDagReach (layout16 RawDagInput)
open RamDataSliceAdapter (liftReg)
open OracleContractV14
open RamV14AddressSetup
open RamV14WidthTransport (instr PhaseWidth phaseWidth_of_code phaseLink_width embedded_width)
open StaticLookup.RamLayoutStraight
open StaticLookup.RamQuotientSources (embedded)

/-- The same 44 instructions are resident for all input dimensions. -/
def residentPreparation : Array (Instr 21 16) :=
  (fullPreparation (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 1 < 2 ^ 21)).code

def preparationROM : Array (Row 21) := pack residentPreparation

private theorem phaseLink_size {bits : Nat} {L : Layout bits} (p q : Phase L) :
    (p.link q).code.size = p.code.size + q.code.size := by
  simp [Phase.link, join]

theorem preparationSize : residentPreparation.size = 44 := by
  unfold residentPreparation fullPreparation
  erw [phaseLink_size]
  change (headerPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 1 < 2 ^ 21)).code.size +
    (embedProgram _ (prepareOperandsPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _)
      (by decide : 1 < 2 ^ 21)).code).size = 44
  erw [size_embedProgram]
  unfold prepareOperandsPhase
  erw [phaseLink_size, phaseLink_size]
  rfl

theorem preparationStorage : storageWords preparationROM = 220 := by
  rw [preparationROM, pack_storage, preparationSize]

private theorem instr_widen {small big : Nat} (width : small ≤ big) :
    (instr width : Instr small 16 → Instr big 16) = widenInstr width := by
  funext op
  cases op <;> rfl

private theorem header_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : 21 ≤ bits) (wide : 1 < 2 ^ bits) :
    PhaseWidth width
      (headerPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 1 < 2 ^ 21))
      (headerPhase (hi := hi) (hw := hw) wide) := by
  apply phaseWidth_of_code width
  simp only [headerPhase, Phase.ofLast, RamV14ReadHeader.code]
  rw [List.map_toArray]
  rfl

private theorem shifts_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) :
    PhaseWidth width
      (ownerShiftPhase (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _))
      (ownerShiftPhase (hi := hi) (hw := hw)) := by
  apply phaseWidth_of_code width
  simp only [ownerShiftPhase, Phase.ofLast, ownerShifts]
  rw [List.map_toArray]
  rfl

private theorem straightWidth {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : 21 ≤ bits) (ops₀ : List (Op 21)) (ops₁ : List (Op bits))
    (same : (ops₀.map Op.instr).map (instr width) = ops₁.map Op.instr) :
    PhaseWidth width (phase (hi := Nat.zero_le _) (hw := Nat.zero_le _) ops₀)
      (phase (hi := hi) (hw := hw) ops₁) := by
  apply phaseWidth_of_code width
  simp only [phase, RamForestProgram.Sweep.mkPhase, Phase.ofLast, List.map_toArray,
    List.map_append, List.map_cons, List.map_nil, instr, same]

set_option maxRecDepth 4096 in
theorem preparation_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : 21 ≤ bits) (wide : 1 < 2 ^ bits) :
    residentPreparation.map (widenInstr width) =
      (fullPreparation (hi := hi) (hw := hw) wide).code := by
  rw [← instr_widen width]
  unfold residentPreparation fullPreparation
  apply (phaseLink_width width (header_width width wide) ?_).1
  apply embedded_width width
  unfold prepareOperandsPhase
  apply phaseLink_width width
  · apply straightWidth width
    rfl
  · apply phaseLink_width width _ (shifts_width width)
    apply straightWidth width
    rfl

/-- Running the packed resident preparatory image returns all three words
directly from the raw CSR input. Only this image and the original arena
need to be live, along with the constant-sized interpreter state. -/
theorem run_packed_preparation (g : Digraph) (r : Fin g.vertexCount)
    (inputCap workCap : Nat)
    {hi : inputCap ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 g.vertexCount g.arcCount}
    {hw : workCap ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 g.vertexCount g.arcCount}
    (width : 21 ≤ OracleContract.wordBits oracleWordSlackV14 g.vertexCount g.arcCount)
    (input : Input (layout16 _ inputCap workCap hi hw)) (raw : RawDagInput input g r)
    (s : State (layout16 _ inputCap workCap hi hw)) :
    let n := g.vertexCount
    let m := g.arcCount
    ∃ t, runResident preparationROM width input 44 (Phase.initial s) = some ⟨t, 44⟩ ∧
      (reg t (liftReg filtReg)).val = RamV14GlobalPack.filtBaseV14 n m ∧
      (reg t (liftReg treeReg)).val = RamV14GlobalPack.gtPtrSlotV14 n m ∧
      (reg t (liftReg capReg)).val = masterWorkCapV14 n m / 64 ∧ t.data = s.data := by
  dsimp only
  let wide := one_fits g.vertexCount g.arcCount
  let actual := (fullPreparation (hi := hi) (hw := hw) wide).code
  have same : residentPreparation.map (widenInstr width) = actual := preparation_width width wide
  have baseFits : residentPreparation.size < 2 ^ 21 := by rw [preparationSize]; decide
  have actualFits : actual.size < 2 ^ OracleContract.wordBits oracleWordSlackV14 g.vertexCount g.arcCount := by
    rw [← same, Array.size_map]
    exact Nat.lt_of_lt_of_le baseFits (Nat.pow_le_pow_right (by decide) width)
  have image : preparationROM.map (Row.widen width) = pack actual := by
    rw [preparationROM, pack_widen width _ (by decide) baseFits, same]
  have n16 : 16 ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 g.vertexCount g.arcCount :=
    Nat.le_trans (by decide : 16 ≤ 2 ^ 21) (Nat.pow_le_pow_right (by decide) width)
  obtain ⟨t, _, ran, _, _, filt, tree, capacity, data⟩ :=
    run_full_preparation g r inputCap workCap input raw s
  rw [runResident_eq preparationROM width actual input n16 actualFits image]
  exact ⟨t, ran, filt, tree, capacity, data⟩

end PaperB.RamV14PackedPreparation

#print axioms PaperB.RamV14PackedPreparation.preparationStorage
#print axioms PaperB.RamV14PackedPreparation.run_packed_preparation
