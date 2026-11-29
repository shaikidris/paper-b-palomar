module

public import V14GlobalBuilderImage
public import V14KahnSize
public import V14ForestSize
public import V14StaticSize

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14GlobalTags

open RamProgram RamProgram.FixedROM RamProgram.PackedROM
open RamV14ProgramTags RamV14WidthTransport RamV14TaggedStages RamV14TaggedRedirect
open RamV14GlobalBuild RamV14GlobalPack OracleContract OracleContractV14
open RamFamilyForestLoop (modeFamilyForestLoopProgram familyForestLoopCode_size)
open RamDagReach (dagReachKahnProgram dagReachKahnPhases)
open RamForestProgram.RawBuild (modeLargeBuildProgram)
open RamForestProgram.Sweep (SearchMode)
open StaticLookup.RamGlobalStaticTree (globalStaticTreePhase)
open StaticLookup.RamOwnerUniformVM (uniformOwnerLookup)
open StaticLookup.RamOwnerFamilyLoop (ownerLoopContractUniform)
open RamV14OwnerOperands (vCapacity)

private theorem link_length {bits : Nat} (a b : Array (Slot bits)) :
    (tagLink a b).size = a.size + b.size := by
  unfold tagLink tagJoinAt
  simp

set_option maxRecDepth 4096 in
private theorem owner_tags_size : taggedOwner.size = 671711 := by
  unfold taggedOwner
  simp only [Array.size_setIfInBounds, Array.size_map]
  have h := PaperB.RamV14OwnerShell.nativeOwnerImage (hi := Nat.zero_le _)
    (by decide : 5000 ≤ 2 ^ 21) (by decide) (by decide) (Nat.le_refl 21)
  have length := congrArg List.length h
  simp only [Array.length_toList, Array.size_map, List.length_set] at length
  rw [← length, StaticLookup.RamOwnerFamilyLoop.realOwnerCode_size_eq_offHalt]
  decide +kernel

private theorem join_at_length {bits : Nat} (a b : Array (Slot bits)) (pc : Nat) :
    (tagJoinAt a b pc).size = a.size + b.size := by
  unfold tagJoinAt
  simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
private theorem tagged1ab_size : tagged1ab.size = 151 := by
  unfold tagged1ab
  simp only [join_at_length, Array.size_map]
  first | (reduce_prog_size; decide +kernel) | decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
private theorem tagged2b_size : tagged2b.size = 63 := by
  unfold tagged2b
  rw [Array.size_map]
  first | (reduce_prog_size; decide +kernel) | decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
private theorem tagged3b_size : tagged3b.size = 23 := by
  unfold tagged3b
  simp only [Array.size_setIfInBounds, Array.size_map]
  first | (reduce_prog_size; decide +kernel) | decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
private theorem tagged4a_size : tagged4a.size = 25 := by
  unfold tagged4a
  simp only [taggedStride, RamV14RedirectTemplate.template_size, Array.size_map]
  first | (reduce_prog_size; decide +kernel) | decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
private theorem tagged4b_size : tagged4b.size = 679 := by
  unfold tagged4b
  simp only [taggedStride, RamV14RedirectTemplate.template_size, Array.size_map]
  first | (reduce_prog_size; decide +kernel) | decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
private theorem tagged4c_size : tagged4c.size = 2 := by
  unfold tagged4c
  rw [Array.size_map]
  first | (reduce_prog_size; decide +kernel) | decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
private theorem tagged6a_size : tagged6a.size = 228 := by
  unfold tagged6a
  rw [Array.size_map]
  first | (reduce_prog_size; decide +kernel) | decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
private theorem tagged6c1_size : tagged6c1.size = 25 := by
  unfold tagged6c1
  rw [Array.size_map]
  first | (reduce_prog_size; decide +kernel) | decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
private theorem tagged6c2_size : tagged6c2.size = 13 := by
  unfold tagged6c2
  rw [Array.size_map]
  first | (reduce_prog_size; decide +kernel) | decide +kernel

private theorem front_tags_size : taggedFront.size = 9088 := by
  unfold taggedFront tagged12ab
  simp only [link_length, tagged1ab_size, tagged2a_size, tagged2b_size, tagged3_size, tagged3b_size]

private theorem back_tags_size : taggedBack.size = 679031 := by
  unfold taggedBack tagged456a tagged4
  simp only [link_length, tagged4a_size, tagged4b_size, tagged4c_size, tagged5_size, tagged6a_size,
    owner_tags_size, tagged6c1_size, tagged6c2_size]

theorem globalTagged_size : globalTagged.size = 688119 := by
  unfold globalTagged
  rw [link_length, front_tags_size, back_tags_size]

theorem builderROM_fit : builderROM.size < 2 ^ 21 := by
  unfold builderROM assembleROM
  rw [Array.size_map, globalTagged_size]
  decide +kernel

theorem resolve_builderROM (n m : Nat)
    (args : Parameters (wordBits oracleWordSlackV14 n m))
    (filterBase : args.filteredArena.val = filtBaseV14 n m)
    (treePointer : args.treePointer.val = gtPtrSlotV14 n m)
    (capacity : args.ownerCapacity.val = masterWorkCapV14 n m / 64) :
    builderROM.map (TemplateRow.resolve (width_fits n m) args) = pack (referenceBuilder n m) := by
  unfold builderROM
  rw [resolve_ROM (width_fits n m) args (by decide : 16 ≤ 2 ^ 21) globalTagged
    (by rw [globalTagged_size]; decide), exec_globalTagged n m args filterBase treePointer capacity]

end PaperB.RamV14GlobalTags

#print axioms PaperB.RamV14GlobalTags.exec_globalTagged

#print axioms PaperB.RamV14GlobalTags.resolve_builderROM
