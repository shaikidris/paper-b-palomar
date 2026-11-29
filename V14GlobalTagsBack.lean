module

public import V14GlobalTagsFront
public import PaperB.RamOwnerFamilyLoop

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PaperB.RamV14GlobalTags

open Machine (Word)
open RamProgram RamProgram.FixedROM RamProgram.PackedROM
open RamV14WidthTransport RamV14ProgramTags RamV14TaggedStages RamV14TaggedRedirect
open RamV14GlobalPack RamV14GlobalRedirect RamV14GlobalBuild RamDagReach
open StaticLookup.RamOwnerUniformVM (uniformOwnerLookup)
open StaticLookup.RamOwnerFamilyLoop (ownerLoopContractUniform ownerCode vOwnerCap)
open RamV14OwnerOperands (vCapacity)
open RamFamilyForestLoop (modeFamilyForestLoopProgram)
open RamQuotientEmitter (quotientEmitProgram)
open RamPrefixAndForestLoop (adapter1Code adapter2Code)
open RamSealedPacker (shiftToZeroPhase)

def tagged4a : Array (Slot 21) :=
  taggedStride defaultTmp (adapter1Code (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 10 ≤ 2 ^ 21))

def tagged4b : Array (Slot 21) :=
  taggedStride defaultTmp (quotientEmitProgram (hi := Nat.zero_le _) (hw := Nat.zero_le (2 ^ 21)))

def tagged4c : Array (Slot 21) :=
  (adapter2Code (hi := Nat.zero_le _) (hw := Nat.zero_le (2 ^ 21))).map Slot.fixed

def tagged4 : Array (Slot 21) := tagLink (tagLink tagged4a tagged4b) tagged4c

def tagged5 : Array (Slot 21) :=
  (modeFamilyForestLoopProgram (hi := Nat.zero_le _) (hw := Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (by decide : 32 ≤ 2 ^ 21) (.cutoff (by decide))).map Slot.fixed

def tagged6a : Array (Slot 21) :=
  (packFixedHeaderCode (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 24 < 2 ^ 21)).map Slot.fixed

def tagged6c1 : Array (Slot 21) :=
  (shiftDirAndTotalCode (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 24 < 2 ^ 21)).map Slot.fixed

def tagged6c2 : Array (Slot 21) :=
  (shiftToZeroPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 32 ≤ 2 ^ 21)).code.map Slot.fixed

def tagged456a : Array (Slot 21) := tagLink (tagLink tagged4 tagged5) tagged6a

def taggedBack : Array (Slot 21) :=
  tagLink (tagLink (tagLink tagged456a taggedOwner) tagged6c1) tagged6c2

open Lean in
local macro "global_back" "(" b:term "," i:term "," w:term "," hi:term "," hw:term "," n:term "," m:term
    "," wide:term "," hbits:term "," pref:term ")" : term => do
  let name := (Name.num `_private.PaperB.RamV14GlobalBuild 0) ++ `PaperB.RamV14GlobalBuild.v14BackCode
  `(@$(mkIdent name) $b $i $w $hi $hw $n $m $wide $hbits $pref uniformOwnerLookup ownerLoopContractUniform)

open Lean Elab Tactic in
local elab "unfold_global" which:ident : tactic => do
  let root := (Name.num `_private.PaperB.RamV14GlobalBuild 0) ++ `PaperB.RamV14GlobalBuild
  evalTactic (← `(tactic| unfold $(mkIdent (Name.str root which.getId.toString))))

private theorem exec_tagged4a {bits inputCap prefCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : prefCap ≤ 2 ^ bits} (width : 21 ≤ bits) (args : Parameters bits) (fit : 10 ≤ 2 ^ bits) :
    tagged4a.map (Slot.exec width args) =
      stride3Code args.filteredArena defaultTmp (adapter1Code (hi := hi) (hw := hw) fit) := by
  unfold tagged4a
  rw [exec_taggedStride, adapter1Code_width (hi := hi) (hw := hw) fit width]

private theorem exec_tagged4b {bits inputCap prefCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : prefCap ≤ 2 ^ bits} (width : 21 ≤ bits) (args : Parameters bits) :
    tagged4b.map (Slot.exec width args) =
      stride3Code args.filteredArena defaultTmp (quotientEmitProgram (hi := hi) (hw := hw)) := by
  unfold tagged4b
  rw [exec_taggedStride, quotientEmitProgram_width (hi := hi) (hw := hw) width]

private theorem exec_tagged5 {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) (args : Parameters bits) (wide : 32 ≤ 2 ^ bits) :
    tagged5.map (Slot.exec width args) =
      modeFamilyForestLoopProgram (hi := hi) (hw := hw) hw hw wide
        (.cutoff (Nat.lt_of_lt_of_le (by decide) wide)) :=
  (exec_fixed width args _).trans (modeCutoffFamilyForestLoopProgram_width
    (hi := hi) (hw := hw) hw hw wide _ width)

private theorem exec_tagged6Owner {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (width : 21 ≤ bits) (args : Parameters bits) (wide : 24 < 2 ^ bits)
    (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap)
    (capacity : args.ownerCapacity = vCapacity (hw := hw) (wide := fit) (arena := arena)) :
    taggedOwner.map (Slot.exec width args) =
      ownerLoopContractUniform.ownerCode (hi := hi) (hw := hw) wide := by
  change _ = ownerCode (hi := hi) (hw := hw) wide
  unfold ownerCode
  rw [dite_eq_left ⟨fit, arena⟩]
  exact exec_taggedOwner (hi := hi) hw fit arena width args capacity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem exec_taggedBack {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : 21 ≤ bits) (args : Parameters bits) (n m : Nat)
    (wide : 32 ≤ 2 ^ bits) (fits : workCap < 2 ^ bits) (pref : prefixCapV14 n m ≤ workCap)
    (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap)
    (filterBase : args.filteredArena.val = filtBaseV14 n m)
    (capacity : args.ownerCapacity = vCapacity (hw := hw) (wide := fit) (arena := arena)) :
    taggedBack.map (Slot.exec width args) = global_back(bits,inputCap,workCap,hi,hw,n,m,wide,fits,pref) := by
  unfold taggedBack tagged456a tagged4
  unfold_global v14BackCode
  dsimp only
  have h10 : 10 ≤ 2 ^ bits := Nat.le_trans (by decide : 10 ≤ 32) wide
  have prefBits := Nat.le_of_lt (Nat.lt_of_le_of_lt pref fits)
  let val : Word bits := ⟨filtBaseV14 n m, by unfold filtBaseV14; rw [← prefixCapV14]; omega⟩
  have same : args.filteredArena = val := Fin.ext filterBase
  have a := exec_tagged4a (hi := hi) (hw := prefBits) width args h10
  have b := exec_tagged4b (hi := hi) (hw := prefBits) width args
  rw [same] at a b
  have c := (exec_fixed width args _).trans (adapter2Code_width (hi := hi) (hw := hw) width)
  have aPos : 0 < (stride3Code val defaultTmp (adapter1Code (hi := hi) (hw := prefBits) h10)).size := by
    rw [stride3Code_size]
    omega
  have pos {u v : Program (layout16 bits inputCap workCap hi hw)} (p : 0 < u.size) :
      0 < (joinHalt u v p).size := by rw [joinHalt_size]; omega
  have stage4ab := exec_tagLink (hi := hi) (hw := hw) width args a b aPos
  have stage4 := exec_tagLink (hi := hi) (hw := hw) width args stage4ab c (pos aPos)
  have stage45 := exec_tagLink (hi := hi) (hw := hw) width args stage4
    (exec_tagged5 (hi := hi) (hw := hw) width args wide) (pos (pos aPos))
  have h24 := Nat.lt_of_lt_of_le (by decide : 24 < 32) wide
  have stage456a := exec_tagLink (hi := hi) (hw := hw) width args stage45
    ((exec_fixed width args _).trans (packFixedHeaderCode_width (hi := hi) (hw := hw) h24 width))
    (pos (pos (pos aPos)))
  have stage456ab := exec_tagLink (hi := hi) (hw := hw) width args stage456a
    (exec_tagged6Owner (hi := hi) hw width args h24 fit arena capacity) (pos (pos (pos (pos aPos))))
  have stage456ac1 := exec_tagLink (hi := hi) (hw := hw) width args stage456ab
    ((exec_fixed width args _).trans (shiftDirAndTotalCode_width (hi := hi) (hw := hw) h24 width))
    (pos (pos (pos (pos (pos aPos)))))
  exact exec_tagLink (hi := hi) (hw := hw) width args stage456ac1
    ((exec_fixed width args _).trans (shiftToZeroPhase_width (hi := hi) (hw := hw) wide width))
    (pos (pos (pos (pos (pos (pos aPos))))))

end PaperB.RamV14GlobalTags

#print axioms PaperB.RamV14GlobalTags.exec_taggedBack
