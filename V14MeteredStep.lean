module

public import V14MeteredCore

@[expose] public section

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true

namespace PaperB.RamV14ROMBanks

open Machine (Word)
open RamProgram RamProgram.PackedROM
open RamDagReach (layout16)

def parameterBank {bits : Nat} (p : Parameters bits) : Array (Word bits) :=
  #[p.filteredArena, p.treePointer, p.ownerCapacity]

def resolveCosted {small bits : Nat} (width : small ≤ bits) (parameters : Array (Word bits))
    (entry : TemplateRow small) : Costed (Row bits) :=
  let base := entry.fixed.widen width
  if entry.parameter.val = 0 then ⟨some base, 2⟩
  else ((Costed.read parameters (entry.parameter.val - 1)).bind
    (fun arg => ⟨some { base with b := arg }, 1⟩)).addWork 3

theorem resolveCosted_value {small bits : Nat} (width : small ≤ bits) (p : Parameters bits)
    (entry : TemplateRow small) :
    (resolveCosted width (parameterBank p) entry).value = some (entry.resolve width p) := by
  obtain ⟨fixed, ⟨v, hv⟩⟩ := entry
  match v with
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 => omega

theorem resolveCosted_work {small bits : Nat} (width : small ≤ bits) (parameters : Array (Word bits))
    (entry : TemplateRow small) :
    (resolveCosted width parameters entry).work ≤ 5 := by
  unfold resolveCosted
  dsimp only
  split
  · exact (show 2 ≤ 5 by decide)
  · exact Nat.add_le_add_right (Costed.work_bind _ _ 1 (fun _ => Nat.le_refl _)) 3

def queryStepCosted {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 16 ≤ 2 ^ bits) (B : Banks small) (width : small ≤ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) : Costed (Transition (layout16 bits inputCap workCap hi hw)) :=
  (B.fetchCosted s.pc).bind fun row =>
    (decodeCosted wide (row.widen width)).bind (executeCosted B.opcode.size input s)

theorem queryStepCosted_value {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 16 ≤ 2 ^ bits) (B : Banks small) (width : small ≤ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) (s : State (layout16 bits inputCap workCap hi hw)) :
    (queryStepCosted wide B width input s).value = bankedStep B width input s := by
  unfold queryStepCosted bankedStep
  simp only [Costed.value_bind, Banks.fetchCosted_value, decodeCosted_value, executeCosted_value]
  generalize B.fetch s.pc = got
  cases got with
  | none => rfl
  | some row =>
    generalize decode (row.widen width) = decoded
    cases decoded <;> rfl

theorem queryStepCosted_work {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 16 ≤ 2 ^ bits) (B : Banks small) (width : small ≤ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) (s : State (layout16 bits inputCap workCap hi hw)) :
    (queryStepCosted wide B width input s).work ≤ 40 := by
  unfold queryStepCosted
  have first := B.fetchCosted_work s.pc
  apply Nat.le_trans (Costed.work_bind _ _ 35 ?_) (by omega)
  intro row
  have dec := decodeCosted_work wide (row.widen width)
  exact Nat.le_trans (Costed.work_bind _ _ 8 (executeCosted_work B.opcode.size input s)) (by omega)

def builderStepCosted {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 16 ≤ 2 ^ bits) (B : BuilderBanks small)
    (width : small ≤ bits) (params : Array (Word bits))
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) : Costed (Transition (layout16 bits inputCap workCap hi hw)) :=
  (B.fetchCosted s.pc).bind fun entry =>
    (resolveCosted width params entry).bind fun row =>
      (decodeCosted wide row).bind (executeCosted B.body.opcode.size input s)

theorem builderStepCosted_value {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 16 ≤ 2 ^ bits) (B : BuilderBanks small)
    (width : small ≤ bits) (p : Parameters bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) (s : State (layout16 bits inputCap workCap hi hw)) :
    (builderStepCosted wide B width (parameterBank p) input s).value = bankedBuilderStep B width p input s := by
  unfold builderStepCosted bankedBuilderStep
  simp only [Costed.value_bind, BuilderBanks.fetchCosted_value, resolveCosted_value, Option.bind_some,
    decodeCosted_value, executeCosted_value]
  generalize B.fetch s.pc = got
  cases got with
  | none => rfl
  | some row =>
    generalize decode (row.resolve width p) = decoded
    cases decoded <;> rfl

theorem builderStepCosted_work {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 16 ≤ 2 ^ bits) (B : BuilderBanks small)
    (width : small ≤ bits) (params : Array (Word bits))
    (input : Input (layout16 bits inputCap workCap hi hw)) (s : State (layout16 bits inputCap workCap hi hw)) :
    (builderStepCosted wide B width params input s).work ≤ 46 := by
  unfold builderStepCosted
  have first := B.fetchCosted_work s.pc
  apply Nat.le_trans (Costed.work_bind _ _ 40 ?_) (by omega)
  intro entry
  have tag := resolveCosted_work width params entry
  apply Nat.le_trans (Costed.work_bind _ _ 35 ?_) (by omega)
  intro row
  have dec := decodeCosted_work wide row
  exact Nat.le_trans (Costed.work_bind _ _ 8 (executeCosted_work B.body.opcode.size input s)) (by omega)

end PaperB.RamV14ROMBanks

#print axioms PaperB.RamV14ROMBanks.builderStepCosted_value
#print axioms PaperB.RamV14ROMBanks.builderStepCosted_work
#print axioms PaperB.RamV14ROMBanks.queryStepCosted_work
