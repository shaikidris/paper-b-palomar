module

public import V14ProgramTags
public import V14OwnerImage
public import V14RedirectTemplate

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14TaggedStages

open RamProgram RamProgram.FixedROM RamProgram.PackedROM RamV14ProgramTags
open RamV14WidthTransport RamV14OwnerShell RamV14OwnerOperands
open RamDagReach (layout16 r10)
open RamV14GlobalBuild (stage3bCode)
open RamV14GlobalPack (gtPtrSlotV14 copyRangeCode joinHalt)

private theorem toList_set {α : Type} (arr : Array α) (i : Nat) (x : α) :
    (arr.setIfInBounds i x).toList = arr.toList.set i x := by
  unfold Array.setIfInBounds
  split
  · simp [Array.toList_set]
  · rename_i no
    rw [List.set_eq_of_length_le (by simpa only [Array.length_toList] using Nat.le_of_not_lt no)]

theorem exec_tagSet {small bits : Nat} (width : small ≤ bits) (args : Parameters bits)
    (array : Array (Slot small)) (pc : Nat) (slot : Slot small) :
    (array.setIfInBounds pc slot).map (Slot.exec width args) =
      (array.map (Slot.exec width args)).setIfInBounds pc (slot.exec width args) := by
  unfold Array.setIfInBounds
  simp only [Array.size_map]
  split
  · exact Array.map_set
  · rfl

theorem exec_fixed {small bits : Nat} (width : small ≤ bits) (args : Parameters bits)
    (code : Array (Instr small 16)) :
    (code.map Slot.fixed).map (Slot.exec width args) = code.map (instr width) := by
  rw [Array.map_map]
  rfl

def taggedOwner : Array (Slot 21) :=
  let once := (ownerBaseImage.map Slot.fixed).setIfInBounds (ownerCapacitySite 34) (.immediate 13 .capacity)
  once.setIfInBounds (ownerCapacitySite 146) (.immediate 13 .capacity)

set_option maxHeartbeats 1100000 in
theorem exec_taggedOwner {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (width : 21 ≤ bits)
    (args : Parameters bits) (capacity : args.ownerCapacity = vCapacity (hw := hw) (wide := fit) (arena := arena)) :
    taggedOwner.map (Slot.exec width args) =
      StaticLookup.RamOwnerFamilyLoop.realOwnerCode (hi := hi) hw fit arena := by
  have destination := (nativeOwnerImage (hi := hi) hw fit arena width).symm
  apply Array.toList_inj.mp
  unfold taggedOwner
  dsimp only
  rw [exec_tagSet, exec_tagSet, exec_fixed, toList_set, toList_set]
  simp only [Slot.exec, Parameter.eval, capacity]
  exact destination

open Lean Elab Tactic in
local elab "unfold_stage3b_setup" : tactic => do
  let name := (Name.num `_private.PaperB.RamV14GlobalBuild 0) ++
    `PaperB.RamV14GlobalBuild.stage3bSetupCode
  evalTactic (← `(tactic| unfold $(mkIdent name)))

set_option maxRecDepth 4096 in
private theorem stage3bZero_width {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) (wide : 32 ≤ 2 ^ bits)
    (slotFits : gtPtrSlotV14 0 0 < 2 ^ bits) :
    (stage3bCode (hi := Nat.zero_le _) (hw := Nat.zero_le _) 0 0 (by decide : 32 ≤ 2 ^ 21)
      (by decide : gtPtrSlotV14 0 0 < 2 ^ 21)).map (instr width) =
       stage3bCode (hi := hi) (hw := hw) 0 0 wide slotFits := by
  unfold stage3bCode joinHalt
  apply joinCode_width width
  · unfold_stage3b_setup
    rw [List.map_toArray]
    rfl
  · unfold copyRangeCode
    rw [List.map_toArray]
    rfl
  · rfl

def tagged3b : Array (Slot 21) :=
  ((stage3bCode (hi := Nat.zero_le _) (hw := Nat.zero_le _) 0 0 (by decide : 32 ≤ 2 ^ 21)
    (by decide : gtPtrSlotV14 0 0 < 2 ^ 21)).map Slot.fixed).setIfInBounds 5 (.immediate r10 .treePointer)

theorem exec_tagged3b {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) (wide : 32 ≤ 2 ^ bits)
    (args : Parameters bits) (n m : Nat) (slotFits : gtPtrSlotV14 n m < 2 ^ bits)
    (slot : args.treePointer.val = gtPtrSlotV14 n m) :
    tagged3b.map (Slot.exec width args) = stage3bCode (hi := hi) (hw := hw) n m wide slotFits := by
  have baseFits : gtPtrSlotV14 0 0 < 2 ^ bits := by
    exact Nat.lt_of_lt_of_le (by decide : gtPtrSlotV14 0 0 < 2 ^ 21) (Nat.pow_le_pow_right (by decide) width)
  unfold tagged3b
  rw [exec_tagSet, exec_fixed, stage3bZero_width (hi := hi) (hw := hw) width wide baseFits]
  have eq : args.treePointer = ⟨gtPtrSlotV14 n m, slotFits⟩ := Fin.ext slot
  simp only [Slot.exec, Parameter.eval, eq]
  exact RamV14RedirectTemplate.stage3b_address_patch n m wide slotFits baseFits

end PaperB.RamV14TaggedStages

#print axioms PaperB.RamV14TaggedStages.exec_taggedOwner
#print axioms PaperB.RamV14TaggedStages.exec_tagged3b
