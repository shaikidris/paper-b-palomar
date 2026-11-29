module

public import V14ProgramTags
public import V14RedirectTemplate

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14TaggedRedirect

open Machine (Word)
open RamProgram RamProgram.PackedROM
open RamV14WidthTransport
open RamV14ProgramTags
open RamV14GlobalRedirect (stride3Code stride3InstrAt)
open RamDataSliceAdapter (liftCode liftInstrAt)
open RamV14RedirectTemplate (makeSlot liftSlot)

def convert {bits : Nat} (p : Parameter) : RamV14RedirectTemplate.Slot bits → Slot bits
  | .literal op => .fixed op
  | .address dst => .immediate dst p

private theorem strideSlot_width {small bits : Nat} (width : small ≤ bits) (args : Parameters bits)
    (tmp : Fin 16 → Fin 16) (size k off : Nat) (op : Instr small 16) :
    (convert .filterBase (makeSlot tmp size k off op)).exec width args =
      stride3InstrAt args.filteredArena tmp size k off (instr width op) := by
  cases op with
  | loadInput dst addr =>
    by_cases same : dst = addr <;>
      match off with
      | 0 => simp [makeSlot, convert, Slot.exec, Parameter.eval, stride3InstrAt, instr, same]
      | 1 => simp [makeSlot, convert, Slot.exec, stride3InstrAt, instr, same]
      | 2 => simp [makeSlot, convert, Slot.exec, stride3InstrAt, instr, same]
      | off + 3 => rfl
  | imm | mov | add | sub | band | loadData | storeData | branchLt | goto | halt | shr1 =>
    match off with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | off + 3 => rfl

def taggedStride {small : Nat} (tmp : Fin 16 → Fin 16) (code : Array (Instr small 16)) : Array (Slot small) :=
  (RamV14RedirectTemplate.template tmp code).map (convert .filterBase)

theorem exec_taggedStride {small bits : Nat} (width : small ≤ bits) (args : Parameters bits)
    (tmp : Fin 16 → Fin 16) (code : Array (Instr small 16)) :
    (taggedStride tmp code).map (Slot.exec width args) =
      stride3Code args.filteredArena tmp (code.map (instr width)) := by
  unfold taggedStride RamV14RedirectTemplate.template stride3Code
  apply Array.ext
  · simp
  · intro i hs ht
    simp only [Array.getElem_map, Array.getElem_ofFn, Array.size_map]
    split
    · exact strideSlot_width width args tmp _ _ _ _
    · rfl

private theorem liftSlot_width {small bits : Nat} (width : small ≤ bits) (args : Parameters bits)
    (pin : Word small) (ret k off : Nat) (op : Instr small 15) :
    (convert .treePointer (liftSlot pin ret k off op)).exec width args =
      liftInstrAt (word width pin) args.treePointer ret k (instr width op) off := by
  match off with
  | 0 => cases op <;> rfl
  | 1 => cases op <;> rfl
  | 2 => cases op <;> rfl
  | 3 => cases op <;> rfl
  | off + 4 => cases op <;> rfl

def taggedLift {small : Nat} (pin : Word small) (code : Array (Instr small 15)) : Array (Slot small) :=
  (RamV14RedirectTemplate.liftTemplate pin code).map (convert .treePointer)

theorem exec_taggedLift {small bits : Nat} (width : small ≤ bits) (args : Parameters bits)
    (pin : Word small) (code : Array (Instr small 15)) :
    (taggedLift pin code).map (Slot.exec width args) =
      liftCode (word width pin) args.treePointer (code.map (instr width)) := by
  unfold taggedLift RamV14RedirectTemplate.liftTemplate liftCode
  apply Array.ext
  · simp
  · intro i hs ht
    simp only [Array.getElem_map, Array.getElem_ofFn, Array.size_map]
    split
    · exact liftSlot_width width args pin _ _ _ _
    · rfl

end PaperB.RamV14TaggedRedirect

#print axioms PaperB.RamV14TaggedRedirect.exec_taggedStride
#print axioms PaperB.RamV14TaggedRedirect.exec_taggedLift
