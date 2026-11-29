module

public import V14GlobalTagsBack

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14GlobalTags

open RamProgram RamProgram.FixedROM RamProgram.PackedROM
open RamV14ProgramTags RamV14WidthTransport
open RamV14GlobalBuild RamV14GlobalPack OracleContract OracleContractV14
open StaticLookup.RamOwnerUniformVM (uniformOwnerLookup)
open StaticLookup.RamOwnerFamilyLoop (ownerLoopContractUniform)
open RamV14OwnerOperands (vCapacity)

theorem width_fits (n m : Nat) : 21 ≤ wordBits oracleWordSlackV14 n m := by
  have pos := one_le_L (n + m)
  unfold wordBits oracleWordSlackV14
  omega

def globalTagged : Array (Slot 21) := tagLink taggedFront taggedBack

open Lean Elab Tactic in
local elab "unfold_global_aux" : tactic => do
  let root := (Name.num `_private.PaperB.RamV14GlobalBuild 0) ++ `PaperB.RamV14GlobalBuild
  evalTactic (← `(tactic| unfold $(mkIdent (Name.str root "v14BuildCodeAux"))))

def referenceBuilder : BuildCodeV14 := v14BuildCode uniformOwnerLookup ownerLoopContractUniform

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem exec_globalTagged (n m : Nat)
    (args : Parameters (wordBits oracleWordSlackV14 n m))
    (filterBase : args.filteredArena.val = filtBaseV14 n m)
    (treePointer : args.treePointer.val = gtPtrSlotV14 n m)
    (capacity : args.ownerCapacity.val = masterWorkCapV14 n m / 64) :
    globalTagged.map (Slot.exec (width_fits n m) args) = referenceBuilder n m := by
  let width := width_fits n m
  let bits := wordBits oracleWordSlackV14 n m
  let hi := rawDagInputCap_fits_v14 n m
  let hw := masterWorkCapV14_fits n m
  let wide := masterV14_h32 n m
  let fits := masterWorkCapV14_lt n m
  have pref : prefixCapV14 n m ≤ masterWorkCapV14 n m := by
    unfold prefixCapV14 masterWorkCapV14
    omega
  have f5969 : 5969 < 2 ^ bits := by
    exact Nat.lt_of_lt_of_le (by decide : 5969 < 2 ^ 21) (Nat.pow_le_pow_right (by decide) width)
  have arena : 5000 ≤ masterWorkCapV14 n m := by unfold masterWorkCapV14; omega
  have cap : args.ownerCapacity = vCapacity (hw := hw) (wide := f5969) (arena := arena) := Fin.ext capacity
  have gti := gtSubInCapV14_fits n m
  have gtw := gtSubWorkCapV14_fits n m
  have slot : gtPtrSlotV14 n m < 2 ^ bits :=
    oracle_v14_slack_linear_fits n m 520 _ (by decide) (by unfold gtPtrSlotV14; omega)
  unfold globalTagged referenceBuilder v14BuildCode
  dsimp only
  unfold_global_aux
  apply exec_tagLink (hi := hi) (hw := hw) width args
  · exact exec_taggedFront (hi := hi) (hw := hw) width args n m wide fits pref gti gtw slot filterBase treePointer
  · exact exec_taggedBack (hi := hi) (hw := hw) width args n m wide fits pref f5969 arena filterBase cap

def builderROM : Array (TemplateRow 21) := assembleROM globalTagged

end PaperB.RamV14GlobalTags

#print axioms PaperB.RamV14GlobalTags.exec_globalTagged
