module

public import PaperB.RamOccurrenceWeights

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open PaperB PaperB.StaticLookup PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open PaperB.StaticLookup.RamLevelTableBuild (pipelinePhase)

namespace PaperB.StaticLookup.RamTreeBuildCapacity

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {bits x y : Nat}
variable {hx : x ≤ 2 ^ bits} {hy : y ≤ 2 ^ bits}
local notation "X" => layout bits 0 x (Nat.zero_le _) hx
local notation "Y" => layout bits 0 y (Nat.zero_le _) hy

private theorem sameHalt {p : Phase X} {q : Phase Y}
    (h : p.code = q.code) : p.haltPC = q.haltPC := by
  apply q.uniqueHalt
  rw [← h]
  exact p.haltAt

theorem pipeCons {p : Phase X} {q : Phase Y}
    {ps : List (Phase X)} {qs : List (Phase Y)}
    (h : p.code = q.code) (tail : (pipelinePhase ps).code = (pipelinePhase qs).code) :
    (pipelinePhase (p :: ps)).code = (pipelinePhase (q :: qs)).code := by
  simp only [pipelinePhase, Phase.link, join, h, tail, sameHalt h]

private theorem linkCode {p : Phase X} {q : Phase Y} {p' : Phase X} {q' : Phase Y}
    (h : p.code = q.code) (tail : p'.code = q'.code) :
    (p.link p').code = (q.link q').code := by
  simp only [Phase.link, join, h, tail, sameHalt h]

private theorem level_capacity (wide : 16 < 2^bits)
    (euler : (pipelinePhase (RamEulerTableBuild.buildPhases (hi := Nat.zero_le _) (hw := hx) wide)).code =
      (pipelinePhase (RamEulerTableBuild.buildPhases (hi := Nat.zero_le _) (hw := hy) wide)).code) :
    (RamLevelTableBuild.buildPhase (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamLevelTableBuild.buildPhase (hi := Nat.zero_le _) (hw := hy) wide).code := by
  unfold RamLevelTableBuild.buildPhase RamLevelTableBuild.phases
  refine linkCode euler ?_
  repeat' (refine pipeCons rfl ?_)
  rfl

private theorem jump_capacity (wide : 16 < 2^bits)
    (level : (RamLevelTableBuild.buildPhase (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamLevelTableBuild.buildPhase (hi := Nat.zero_le _) (hw := hy) wide).code) :
    (RamJumpTableBuild.buildPhase (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamJumpTableBuild.buildPhase (hi := Nat.zero_le _) (hw := hy) wide).code := by
  unfold RamJumpTableBuild.buildPhase RamJumpTableBuild.phases
  exact linkCode level (pipeCons rfl (pipeCons rfl (pipeCons rfl (pipeCons rfl rfl))))

private theorem euler_tables_capacity (wide : 16 < 2^bits) :
    (pipelinePhase (RamEulerTableBuild.buildPhases (hi := Nat.zero_le _) (hw := hx) wide)).code =
      (pipelinePhase (RamEulerTableBuild.buildPhases (hi := Nat.zero_le _) (hw := hy) wide)).code := by
  unfold RamEulerTableBuild.buildPhases RamEulerTableBuild.phases
  repeat' (refine pipeCons rfl ?_)
  rfl

private theorem finish_capacity (wide : 16 < 2^bits)
    (jump : (RamJumpTableBuild.buildPhase (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamJumpTableBuild.buildPhase (hi := Nat.zero_le _) (hw := hy) wide).code) :
    (RamStaticTreeFinish.buildPhase (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamStaticTreeFinish.buildPhase (hi := Nat.zero_le _) (hw := hy) wide).code := by
  unfold RamStaticTreeFinish.buildPhase RamStaticTreeFinish.phases
  refine linkCode jump (pipeCons rfl (pipeCons rfl (pipeCons rfl (pipeCons ?_ rfl))))
  rfl

private theorem packed_capacity (wide : 16 < 2^bits)
    (finish : (RamStaticTreeFinish.buildPhase (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamStaticTreeFinish.buildPhase (hi := Nat.zero_le _) (hw := hy) wide).code) :
    (RamStaticTreePacked.packedBuildPhase (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamStaticTreePacked.packedBuildPhase (hi := Nat.zero_le _) (hw := hy) wide).code := by
  unfold RamStaticTreePacked.packedBuildPhase
  exact linkCode rfl (linkCode rfl finish)

private theorem static_capacity (wide : 16 < 2^bits)
    (packed : (RamStaticTreePacked.packedBuildPhase (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamStaticTreePacked.packedBuildPhase (hi := Nat.zero_le _) (hw := hy) wide).code) :
    (RamTreeStaticBuild.build (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamTreeStaticBuild.build (hi := Nat.zero_le _) (hw := hy) wide).code := by
  unfold RamTreeStaticBuild.build
  exact pipeCons rfl (pipeCons packed rfl)

private theorem traversal_capacity :
    (RamTreeTraversal.build (hi := Nat.zero_le _) (hw := hx)).code =
      (RamTreeTraversal.build (hi := Nat.zero_le _) (hw := hy)).code := by
  unfold RamTreeTraversal.build
  refine pipeCons rfl (pipeCons rfl (pipeCons rfl (pipeCons ?_ rfl)))
  simp only [RamForestProgram.Finish.parentFinishPhase_code]
  exact RamForestProgram.Finish.parentFinishProgram_cap_indep (Nat.zero_le _) hx (Nat.zero_le _) hy

theorem euler_capacity (wide : 2 < 2^bits) :
    (RamTreeTraversal.Euler.build (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamTreeTraversal.Euler.build (hi := Nat.zero_le _) (hw := hy) wide).code := by
  unfold RamTreeTraversal.Euler.build
  refine pipeCons traversal_capacity (pipeCons rfl (pipeCons rfl rfl))

open PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge

theorem static_code_capacity (wide : 16 < 2^bits) :
    (RamTreeStaticBuild.build (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamTreeStaticBuild.build (hi := Nat.zero_le _) (hw := hy) wide).code :=
  static_capacity wide (packed_capacity wide (finish_capacity wide
    (jump_capacity wide (level_capacity wide (euler_tables_capacity wide)))))

private theorem weightedRecords_capacity (wide : 8 ≤ 2^bits) (reverse : Bool) :
    (TreeRecords.build (hi := Nat.zero_le _) (hw := hx) wide reverse).code =
      (TreeRecords.build (hi := Nat.zero_le _) (hw := hy) wide reverse).code := by
  unfold TreeRecords.build Build.build
  refine pipeCons ?_ (pipeCons rfl (pipeCons rfl rfl))
  exact pipeCons rfl (pipeCons rfl (pipeCons rfl rfl))

private theorem weighted_capacity (wide : 16 < 2^bits) (reverse : Bool) :
    (WeightedStatic.build (hi := Nat.zero_le _) (hw := hx) wide reverse).code =
      (WeightedStatic.build (hi := Nat.zero_le _) (hw := hy) wide reverse).code := by
  unfold WeightedStatic.build
  refine pipeCons ?_ (pipeCons (static_code_capacity wide) rfl)
  unfold TreeEuler.build
  exact pipeCons (weightedRecords_capacity _ reverse) (pipeCons (euler_capacity _) rfl)

theorem drop_capacity (wide : 16 < 2^bits) :
    (RamDropWeightInputs.build (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamDropWeightInputs.build (hi := Nat.zero_le _) (hw := hy) wide).code := by
  unfold RamDropWeightInputs.build
  exact pipeCons rfl (pipeCons rfl (pipeCons (weighted_capacity wide true) rfl))

theorem occurrence_capacity (wide : 16 < 2^bits) (upper : Bool) :
    (Occurrence.Weights.build (hi := Nat.zero_le _) (hw := hx) wide upper).code =
      (Occurrence.Weights.build (hi := Nat.zero_le _) (hw := hy) wide upper).code := by
  unfold Occurrence.Weights.build
  exact pipeCons rfl (pipeCons rfl (pipeCons (weighted_capacity wide (!upper)) rfl))

end PaperB.StaticLookup.RamTreeBuildCapacity
