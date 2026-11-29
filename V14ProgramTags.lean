module

public import V14PackedROM
public import V14WidthTransport

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14ProgramTags

open Machine (Word)
open RamProgram RamProgram.FixedROM RamProgram.PackedROM
open RamV14WidthTransport (instr word)

inductive Parameter where
  | filterBase
  | treePointer
  | capacity

def Parameter.tag : Parameter → Fin 4
  | .filterBase => 1
  | .treePointer => 2
  | .capacity => 3

def Parameter.eval {bits : Nat} (args : Parameters bits) : Parameter → Word bits
  | .filterBase => args.filteredArena
  | .treePointer => args.treePointer
  | .capacity => args.ownerCapacity

/-- Code resident before seeing the three input-derived operands. -/
inductive Slot (bits : Nat) where
  | fixed (op : Instr bits 16)
  | immediate (dst : Fin 16) (param : Parameter)

def Slot.exec {small bits : Nat} (width : small ≤ bits) (args : Parameters bits) :
    Slot small → Instr bits 16
  | .fixed op => instr width op
  | .immediate dst p => .imm dst (p.eval args)

def Slot.relocate {small : Nat} (pc : Nat) : Slot small → Slot small
  | .fixed op => .fixed (relocateInstr pc op)
  | .immediate dst p => .immediate dst p

theorem exec_relocate {small bits : Nat} (width : small ≤ bits) (args : Parameters bits)
    (pc : Nat) (slot : Slot small) :
    (slot.relocate pc).exec width args = relocateInstr pc (slot.exec width args) := by
  cases slot with
  | immediate => rfl
  | fixed op => cases op <;> rfl

def tagJoin {small : Nat} (left right : Array (Slot small)) (pc : Nat)
    (valid : pc < left.size) : Array (Slot small) :=
  (left.set pc (.fixed (.goto left.size)) valid) ++ right.map (Slot.relocate left.size)

theorem exec_join {small bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : small ≤ bits) (args : Parameters bits)
    (left right : Array (Slot small)) (pc : Nat) (valid : pc < left.size) :
    (tagJoin left right pc valid).map (Slot.exec width args) =
      @join bits (RamDagReach.layout16 bits inputCap workCap hi hw)
        (left.map (Slot.exec width args)) (right.map (Slot.exec width args)) pc
        (by simpa only [Array.size_map] using valid) := by
  have commutes :
      Slot.exec width args ∘ Slot.relocate left.size =
        relocateInstr left.size ∘ Slot.exec width args := funext (exec_relocate width args left.size)
  unfold tagJoin join
  simp only [Array.map_append, Array.map_set, Array.map_map, Array.size_map, commutes, Slot.exec, instr]

def Slot.row {small : Nat} (size : Nat) : Slot small → TemplateRow small
  | .fixed op => ⟨encode size op, 0⟩
  | .immediate dst p =>
    ⟨encode size (.imm dst ⟨0, Nat.pow_pos (by decide)⟩), p.tag⟩

theorem resolve_row {small bits : Nat} (width : small ≤ bits) (args : Parameters bits)
    (room : 16 ≤ 2 ^ small) {size : Nat} (sizeFit : size < 2 ^ small) (slot : Slot small) :
    (slot.row size).resolve width args = encode size (slot.exec width args) := by
  cases slot with
  | fixed op =>
    have widens : instr width op = widenInstr width op := by cases op <;> rfl
    change (encode size op).widen width = encode size (instr width op)
    rw [widens, encode_widen width size room sizeFit]
  | immediate dst pa =>
    let z : Word small := ⟨0, Nat.pow_pos (by decide)⟩
    have widens : (encode size (.imm dst z)).widen width =
        encode size (.imm dst (word width z)) :=
      encode_widen width size room sizeFit (.imm dst z)
    have replace (a v : Word bits) :
        { encode size (.imm dst a) with b := v } = encode size (.imm dst v) := by
      have exactValue : (Fin.ofNat (2 ^ bits) v.val : Word bits) = v := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt v.isLt
      change { encode size (.imm dst a) with b := v } =
        { encode size (.imm dst a) with b := Fin.ofNat (2 ^ bits) v.val }
      rw [exactValue]
    cases pa with
    | filterBase =>
      change { (encode size (.imm dst z)).widen width with b := args.filteredArena } =
        encode size (.imm dst args.filteredArena)
      rw [widens, replace]
    | treePointer =>
      change { (encode size (.imm dst z)).widen width with b := args.treePointer } =
        encode size (.imm dst args.treePointer)
      rw [widens, replace]
    | capacity =>
      change { (encode size (.imm dst z)).widen width with b := args.ownerCapacity } =
        encode size (.imm dst args.ownerCapacity)
      rw [widens, replace]

def assembleROM {small : Nat} (code : Array (Slot small)) : Array (TemplateRow small) :=
  code.map (Slot.row code.size)

theorem resolve_ROM {small bits : Nat} (width : small ≤ bits) (args : Parameters bits)
    (room : 16 ≤ 2 ^ small) (code : Array (Slot small)) (sizeFit : code.size < 2 ^ small) :
    (assembleROM code).map (TemplateRow.resolve width args) = pack (code.map (Slot.exec width args)) := by
  unfold assembleROM pack
  simp only [Array.size_map, Array.map_map]
  congr 1
  exact funext (resolve_row width args room sizeFit)

end PaperB.RamV14ProgramTags

#print axioms PaperB.RamV14ProgramTags.exec_join
#print axioms PaperB.RamV14ProgramTags.resolve_ROM
