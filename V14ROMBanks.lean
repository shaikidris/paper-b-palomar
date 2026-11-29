module

public import V14PackedROM

@[expose] public section

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true

namespace PaperB.RamV14ROMBanks

open Machine (Word)
open RamProgram RamProgram.PackedROM
open RamDagReach (layout16)

/-- A resident instruction image occupies five read-only word banks. The
word address of a field is the instruction PC in that field's bank. -/
structure Banks (bits : Nat) where
  opcode : Array (Word bits)
  a : Array (Word bits)
  b : Array (Word bits)
  c : Array (Word bits)
  d : Array (Word bits)

def banks {bits : Nat} (rom : Array (Row bits)) : Banks bits :=
  ⟨rom.map Row.opcode, rom.map Row.a, rom.map Row.b, rom.map Row.c, rom.map Row.d⟩

def Banks.fetch {bits : Nat} (B : Banks bits) (pc : Nat) : Option (Row bits) := do
  let op ← B.opcode[pc]?
  let a ← B.a[pc]?
  let b ← B.b[pc]?
  let c ← B.c[pc]?
  let d ← B.d[pc]?
  pure ⟨op, a, b, c, d⟩

def Banks.wordCount {bits : Nat} (B : Banks bits) : Nat :=
  B.opcode.size + B.a.size + B.b.size + B.c.size + B.d.size

theorem bankWordCount {bits : Nat} (rom : Array (Row bits)) :
    (banks rom).wordCount = PackedROM.storageWords rom := by
  simp [Banks.wordCount, banks, PackedROM.storageWords]
  omega

theorem fetch_banks {bits : Nat} (rom : Array (Row bits)) (pc : Nat) :
    (banks rom).fetch pc = rom[pc]? := by
  simp only [Banks.fetch, banks, Array.getElem?_map]
  cases found : rom[pc]? with
  | none => rfl
  | some row => cases row; rfl

/-- All five addresses fit at the same word width as the instruction PC.
The factored banks avoid needing a word address for 5 * code.size. -/
theorem bankAddressFits {bits small : Nat} (rom : Array (Row small)) (pc : Nat)
    (pcFits : pc < rom.size) (imageFits : rom.size ≤ 2 ^ bits) :
    pc < 2 ^ bits ∧ pc < (banks rom).opcode.size ∧ pc < (banks rom).a.size ∧
      pc < (banks rom).b.size ∧ pc < (banks rom).c.size ∧ pc < (banks rom).d.size := by
  simpa only [banks, Array.size_map] using
    And.intro (Nat.lt_of_lt_of_le pcFits imageFits)
      (And.intro pcFits (And.intro pcFits (And.intro pcFits (And.intro pcFits pcFits))))

/-- The builder adds one tag bank to the same five instruction banks. -/
structure BuilderBanks (bits : Nat) where
  body : Banks bits
  tag : Array (Fin 4)

def builderBanks {bits : Nat} (rom : Array (TemplateRow bits)) : BuilderBanks bits :=
  ⟨banks (rom.map TemplateRow.fixed), rom.map TemplateRow.parameter⟩

def BuilderBanks.fetch {bits : Nat} (B : BuilderBanks bits) (pc : Nat) : Option (TemplateRow bits) := do
  let body ← B.body.fetch pc
  let tag ← B.tag[pc]?
  pure ⟨body, tag⟩

def BuilderBanks.wordCount {bits : Nat} (B : BuilderBanks bits) : Nat :=
  B.body.wordCount + B.tag.size

theorem builderWords {bits : Nat} (rom : Array (TemplateRow bits)) :
    (builderBanks rom).wordCount + 3 = templateStorageWords rom := by
  simp [BuilderBanks.wordCount, builderBanks, bankWordCount, PackedROM.storageWords, templateStorageWords]
  omega

theorem fetch_builderBanks {bits : Nat} (rom : Array (TemplateRow bits)) (pc : Nat) :
    (builderBanks rom).fetch pc = rom[pc]? := by
  simp only [BuilderBanks.fetch, builderBanks, fetch_banks, Array.getElem?_map]
  cases found : rom[pc]? with
  | none => rfl
  | some row => cases row; rfl

def bankedStep {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (B : Banks small) (width : small ≤ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) :
    Option (Transition (layout16 bits inputCap workCap hi hw)) :=
  stepFrom B.opcode.size input s ((B.fetch s.pc).bind fun row => decode (row.widen width))

theorem bankedStep_eq {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (rom : Array (Row small)) (width : small ≤ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) :
    bankedStep (banks rom) width input s = stepResident rom width input s := by
  unfold bankedStep stepResident
  rw [fetch_banks]
  simp only [banks, Array.size_map]

def bankedBuilderStep {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (B : BuilderBanks small) (width : small ≤ bits) (p : Parameters bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) :
    Option (Transition (layout16 bits inputCap workCap hi hw)) :=
  stepFrom B.body.opcode.size input s ((B.fetch s.pc).bind fun row => decode (row.resolve width p))

theorem bankedBuilderStep_eq {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (rom : Array (TemplateRow small)) (width : small ≤ bits)
    (p : Parameters bits) (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) :
    bankedBuilderStep (builderBanks rom) width p input s = stepTemplate rom width p input s := by
  unfold bankedBuilderStep stepTemplate
  rw [fetch_builderBanks]
  simp only [builderBanks, banks, Array.size_map]

end PaperB.RamV14ROMBanks

#print axioms PaperB.RamV14ROMBanks.bankedStep_eq
#print axioms PaperB.RamV14ROMBanks.bankedBuilderStep_eq
