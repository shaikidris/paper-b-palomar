module

public import PaperB.RamV14GlobalRedirect
public import PaperB.RamDataSliceAdapter
public import PaperB.RamV14GlobalBuild

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14RedirectTemplate

open Machine (Word)
open RamProgram RamV14GlobalRedirect

/-- A tagged address operand originates in a redirect or lift. An ordinary
immediate remains literal even if its value happens to equal the offset. -/
inductive Slot (bits : Nat) where
  | literal (op : Instr bits 16)
  | address (dst : Fin 16)

def Slot.resolve {bits : Nat} (base : Word bits) : Slot bits → Instr bits 16
  | .literal op => op
  | .address dst => .imm dst base

def makeSlot {bits : Nat} (tmpOf : Fin 16 → Fin 16) (size k off : Nat)
    (op : Instr bits 16) : Slot bits :=
  match op, off with
  | .loadInput d a, 0 => .address (if d = a then tmpOf d else d)
  | op, off => .literal (stride3InstrAt (WordOps.zero bits) tmpOf size k off op)

private theorem resolve_makeSlot {bits : Nat} (base : Word bits)
    (tmpOf : Fin 16 → Fin 16) (size k off : Nat) (op : Instr bits 16) :
    (makeSlot tmpOf size k off op).resolve base = stride3InstrAt base tmpOf size k off op := by
  match off with
  | 0 => cases op <;> simp [makeSlot, Slot.resolve, stride3InstrAt] <;> split <;> rfl
  | 1 => cases op <;> rfl
  | 2 => cases op <;> rfl
  | off + 3 => cases op <;> rfl

/-- Three resident instructions per source instruction and a final halt.
The template does not read the graph's filter-arena offset. -/
def template {bits : Nat} (tmpOf : Fin 16 → Fin 16)
    (code : Array (Instr bits 16)) : Array (Slot bits) :=
  Array.ofFn fun idx : Fin (3 * code.size + 1) =>
    if h : idx.val < 3 * code.size then
      let k := idx.val / 3
      let off := idx.val % 3
      have hk : k < code.size := by omega
      makeSlot tmpOf code.size k off (code[k]'hk)
    else
      .literal .halt

theorem template_size {bits : Nat} (tmpOf : Fin 16 → Fin 16)
    (code : Array (Instr bits 16)) :
    (template tmpOf code).size = 3 * code.size + 1 := by
  simp [template]

/-- Filling the tagged placements yields the exact redirect bytecode used in
the existing execution proofs for stages 2a, 4a and 4b. -/
theorem resolve_template {bits : Nat} (base : Word bits) (tmpOf : Fin 16 → Fin 16)
    (code : Array (Instr bits 16)) :
    (template tmpOf code).map (Slot.resolve base) = stride3Code base tmpOf code := by
  unfold template stride3Code
  apply Array.ext
  · simp
  · intro i hs ht
    simp only [Array.getElem_map, Array.getElem_ofFn]
    split
    · exact resolve_makeSlot ..
    · rfl

open RamDataSliceAdapter (liftCode liftInstrAt scratchReg)

/-- Lifting the static-tree program also permits a single variable operand,
the pointer slot for the outer data arena. The input pointer stays literal. -/
def liftSlot {bits : Nat} (inPtr : Word bits) (exitPC k off : Nat)
    (op : Instr bits 15) : Slot bits :=
  match op, off with
  | .loadData .., 0 | .storeData .., 0 => .address scratchReg
  | op, off => .literal (liftInstrAt inPtr (WordOps.zero bits) exitPC k op off)

private theorem resolve_liftSlot {bits : Nat} (inPtr dataPtr : Word bits)
    (exitPC k off : Nat) (op : Instr bits 15) :
    (liftSlot inPtr exitPC k off op).resolve dataPtr =
      liftInstrAt inPtr dataPtr exitPC k op off := by
  match off with
  | 0 => cases op <;> rfl
  | 1 => cases op <;> rfl
  | 2 => cases op <;> rfl
  | 3 => cases op <;> rfl
  | off + 4 => cases op <;> rfl

def liftTemplate {bits : Nat} (inPtr : Word bits)
    (code : Array (Instr bits 15)) : Array (Slot bits) :=
  Array.ofFn fun idx : Fin (4 * code.size + 1) =>
    if h : idx.val < 4 * code.size then
      let k := idx.val / 4
      let off := idx.val % 4
      have hk : k < code.size := by omega
      liftSlot inPtr (4 * code.size) k off (code[k]'hk)
    else
      .literal .halt

/-- Filling the data-pointer tag yields the exact lifted program of stage 3. -/
theorem resolve_liftTemplate {bits : Nat} (inPtr dataPtr : Word bits)
    (code : Array (Instr bits 15)) :
    (liftTemplate inPtr code).map (Slot.resolve dataPtr) = liftCode inPtr dataPtr code := by
  unfold liftTemplate liftCode
  apply Array.ext
  · simp
  · intro i hs ht
    simp only [Array.getElem_map, Array.getElem_ofFn]
    split
    · exact resolve_liftSlot ..
    · rfl

open RamDagReach (layout16 r10)
open RamV14GlobalPack (gtPtrSlotV14)
open RamV14GlobalBuild (stage3bCode)

/-- Stage 3b has the same code as the fixed zero-dimension template after
replacing the immediate in instruction slot five. -/
theorem stage3b_address_patch {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (wide : 32 ≤ 2 ^ bits) (slotFits : gtPtrSlotV14 n m < 2 ^ bits)
    (templateFits : gtPtrSlotV14 0 0 < 2 ^ bits) :
    let fixed := stage3bCode (hi := hi) (hw := hw) 0 0 wide templateFits
    fixed.setIfInBounds 5 (.imm r10 ⟨gtPtrSlotV14 n m, slotFits⟩) =
      stage3bCode (hi := hi) (hw := hw) n m wide slotFits := by
  dsimp only
  unfold stage3bCode RamV14GlobalPack.joinHalt RamProgram.FixedROM.join
  rw [Array.setIfInBounds_append_left (by change 5 < 14; decide)]
  rfl

end PaperB.RamV14RedirectTemplate

#print axioms PaperB.RamV14RedirectTemplate.resolve_template
#print axioms PaperB.RamV14RedirectTemplate.resolve_liftTemplate
#print axioms PaperB.RamV14RedirectTemplate.stage3b_address_patch
