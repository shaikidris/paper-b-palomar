module

public import V14OwnerOffsets
public import V14VirtualImage

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14OwnerShell

open RamProgram RamV14WidthTransport RamV14VirtualImage RamV14OwnerOperands
open RamDagReach (layout16)
open StaticLookup.RamOwnerFamilyLoop

theorem nativeOwnerPre_width {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap)
    (width : 21 ≤ bits) :
    (nativeOwnerPre (hi := Nat.zero_le _) (by decide : 5000 ≤ 2 ^ 21) (by decide) (by decide)
      (vPreAt (by decide : 5000 ≤ 2 ^ 21) (by decide) (by decide) (zeroOperand 21))).map (instr width) =
      nativeOwnerPre (hi := hi) hw fit arena (vPreAt hw fit arena (zeroOperand bits)) := by
  unfold nativeOwnerPre
  rw [offVMPre_fixed fit, offSetupLookup_fixed fit]
  erw [compileVM_width width, virtualPreZero_width hw fit arena width]

theorem nativeOwnerLookup_width {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap)
    (width : 21 ≤ bits) :
    (nativeOwnerLookup (hi := Nat.zero_le _) (by decide : 5000 ≤ 2 ^ 21) (by decide) (by decide)).map (instr width) =
      nativeOwnerLookup (hi := hi) hw fit arena := by
  unfold nativeOwnerLookup
  rw [offVMLookup_fixed fit, offSetupRetain_fixed fit]
  erw [compileVM_width width, ownerVirtualBuild_width hw fit arena width]

theorem nativeOwnerRetain_width {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap)
    (width : 21 ≤ bits) :
    (nativeOwnerRetain (hi := Nat.zero_le _) (by decide : 5000 ≤ 2 ^ 21) (by decide) (by decide)).map (instr width) =
      nativeOwnerRetain (hi := hi) hw fit arena := by
  unfold nativeOwnerRetain
  rw [offVMRetain_fixed fit, offPrepDesc_fixed fit]
  erw [compileVM_width width, vRetainCode_width hw fit arena width]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem nativeOwnerCapacityPatch {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (width : 21 ≤ bits) :
    let pc := vStagePC hw fit arena
    let value := vCapacity (hw := hw) (wide := fit) (arena := arena)
    (nativeOwnerPre (hi := hi) hw fit arena (vPreCode hw fit arena)).toList =
      (((nativeOwnerPre (hi := hi) hw fit arena (vPreAt hw fit arena (zeroOperand bits))).toList.set
        (vmStride * (pc + 34)) (.imm 13 value))).set (vmStride * (pc + 146)) (.imm 13 value) := by
  dsimp only
  unfold nativeOwnerPre
  apply compileOwnerTwo
  · exact Nat.lt_trans (Nat.add_lt_add_left (by decide : 34 < 146) _)
      (vStagePC_fits hw fit arena (zeroOperand bits))
  · exact vStagePC_fits hw fit arena (zeroOperand bits)
  · omega
  · exact (virtualPreLiterals hw fit arena (zeroOperand bits)).1
  · exact (virtualPreLiterals hw fit arena (zeroOperand bits)).2
  · exact virtualPrePatched hw fit arena width


open Lean in
local macro "set_rule" side:ident : term => do
  let root := (Name.num `_private.V14OwnerOperands 0) ++ `PaperB.RamV14OwnerOperands
  `($(mkIdent (Name.str root ("listSet_" ++ side.getId.toString))))

private theorem patchSegment {α : Type} (a b c d : List α) (i j : Nat) (value : α)
    (ifit : i < b.length) (jfit : j < b.length)
    (edit : c = (b.set i value).set j value) :
    (a ++ c) ++ d = (((a ++ b) ++ d).set (a.length + i) value).set (a.length + j) value := by
  simp only [List.append_assoc]
  rw [(set_rule right) a (b ++ d) i value, (set_rule left) b d i value ifit,
    (set_rule right) a (b.set i value ++ d) j value,
    (set_rule left) (b.set i value) d j value (by simpa only [List.length_set] using jfit), edit]

/-- The full native owner image with its two graph-dependent words set to zero. -/
def ownerZero {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) :
    Program (layout16 bits inputCap workCap hi hw) :=
  (ownerBefore (hi := hi) (hw := hw) fit ++
    nativeOwnerPre (hi := hi) hw fit arena (vPreAt hw fit arena (zeroOperand bits))) ++
      ownerAfter (hi := hi) (hw := hw) fit
        (nativeOwnerLookup (hi := hi) hw fit arena) (nativeOwnerRetain (hi := hi) hw fit arena)

def ownerBaseImage : Array (Instr 21 16) :=
  ownerZero (hi := Nat.zero_le _) (by decide : 5000 ≤ 2 ^ 21) (by decide) (by decide)

private theorem mapTriple {α β : Type} (f : α → β)
    {a b c : Array α} {a' b' c' : Array β}
    (ha : a.map f = a') (hb : b.map f = b') (hc : c.map f = c') :
    ((a ++ b) ++ c).map f = (a' ++ b') ++ c' := by
  rw [Array.map_append, Array.map_append, ha, hb, hc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
theorem ownerZero_width {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (width : 21 ≤ bits) :
    ownerBaseImage.map (instr width) = ownerZero (hi := hi) hw fit arena := by
  exact mapTriple (instr width) (ownerBefore_width (hi := hi) (hw := hw) fit width)
    (nativeOwnerPre_width (hi := hi) hw fit arena width)
    (ownerAfter_width (hi := hi) (hw := hw) fit width _ _ _ _
      (nativeOwnerLookup_width (hi := hi) hw fit arena width)
      (nativeOwnerRetain_width (hi := hi) hw fit arena width))

def ownerCapacitySite (offset : Nat) : Nat :=
  offVMPre 21 (by decide) + vmStride * (vStagePC (by decide : 5000 ≤ 2 ^ 21) (by decide) (by decide) + offset)

private theorem nativePreFits {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (offset : Nat)
    (within : offset ≤ 146) :
    vmStride * (vStagePC hw fit arena + offset) <
      (nativeOwnerPre (hi := hi) hw fit arena (vPreAt hw fit arena (zeroOperand bits))).toList.length := by
  rw [Array.length_toList, nativeOwnerPre, compileVM_size]
  have upper := vStagePC_fits hw fit arena (zeroOperand bits)
  unfold vmStride
  omega

private theorem stitch {α : Type} (actual base a b c d : Array α) (p q i j : Nat) (value : α)
    (actualEq : actual = (a ++ c) ++ d) (baseEq : base = (a ++ b) ++ d)
    (pi : p = a.size + i) (qj : q = a.size + j)
    (ifit : i < b.toList.length) (jfit : j < b.toList.length)
    (edit : c.toList = (b.toList.set i value).set j value) :
    actual.toList = (base.toList.set p value).set q value := by
  rw [actualEq, baseEq, pi, qj]
  simp only [Array.toList_append]
  rw [← (Array.length_toList (xs := a))]
  exact patchSegment _ _ _ _ i j value ifit jfit edit

private theorem ownerSite_at {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (width : 21 ≤ bits)
    (offset : Nat) :
    ownerCapacitySite offset = (ownerBefore (hi := hi) (hw := hw) fit).size +
      vmStride * (vStagePC hw fit arena + offset) := by
  unfold ownerCapacitySite
  rw [ownerBefore_size (hi := hi) (hw := hw) fit, offVMPre_fixed fit]
  exact congrArg (fun vb => offVMPre 21 (by decide) + vmStride * (vb + offset))
    (vStagePC_fixed hw fit arena width)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem nativeOwnerZeroPatch {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (width : 21 ≤ bits) :
    let value := vCapacity (hw := hw) (wide := fit) (arena := arena)
    (realOwnerCode (hi := hi) hw fit arena).toList =
      (((ownerZero (hi := hi) hw fit arena).toList.set (ownerCapacitySite 34) (.imm 13 value))).set
        (ownerCapacitySite 146) (.imm 13 value) := by
  intro value
  apply stitch _ _ (ownerBefore (hi := hi) (hw := hw) fit)
    (nativeOwnerPre (hi := hi) hw fit arena (vPreAt hw fit arena (zeroOperand bits)))
    (nativeOwnerPre (hi := hi) hw fit arena (vPreCode hw fit arena))
    (ownerAfter (hi := hi) (hw := hw) fit
      (nativeOwnerLookup (hi := hi) hw fit arena) (nativeOwnerRetain (hi := hi) hw fit arena))
    _ _ (vmStride * (vStagePC hw fit arena + 34)) (vmStride * (vStagePC hw fit arena + 146)) (.imm 13 value)
  · exact realOwner_split (hi := hi) hw fit arena
  · rfl
  · exact ownerSite_at (hi := hi) hw fit arena width 34
  · exact ownerSite_at (hi := hi) hw fit arena width 146
  · exact nativePreFits (hi := hi) hw fit arena 34 (by decide)
  · exact nativePreFits (hi := hi) hw fit arena 146 (by decide)
  · exact nativeOwnerCapacityPatch (hi := hi) hw fit arena width

private theorem applyImage {α : Type} {actual base widened : Array α} {i j : Nat} {value : α}
    (same : base = widened) (change : actual.toList = ((widened.toList.set i value).set j value)) :
    actual.toList = ((base.toList.set i value).set j value) := by rw [same, ← change]

theorem nativeOwnerImage {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (width : 21 ≤ bits) :
    let value := vCapacity (hw := hw) (wide := fit) (arena := arena)
    (realOwnerCode (hi := hi) hw fit arena).toList =
      (((ownerBaseImage.map (instr width)).toList.set (ownerCapacitySite 34) (.imm 13 value))).set
        (ownerCapacitySite 146) (.imm 13 value) :=
  applyImage (ownerZero_width (hi := hi) hw fit arena width)
    (nativeOwnerZeroPatch (hi := hi) hw fit arena width)

end PaperB.RamV14OwnerShell

#print axioms PaperB.RamV14OwnerShell.nativeOwnerPre_width
#print axioms PaperB.RamV14OwnerShell.nativeOwnerLookup_width
#print axioms PaperB.RamV14OwnerShell.nativeOwnerRetain_width
#print axioms PaperB.RamV14OwnerShell.nativeOwnerCapacityPatch

#print axioms PaperB.RamV14OwnerShell.nativeOwnerImage

#print axioms PaperB.RamV14OwnerShell.ownerZero_width
