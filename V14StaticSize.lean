module
public import V14GlobalTagsFront
import Lean
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
namespace PaperB.RamV14GlobalTags
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamV14TaggedRedirect
open RamDomAndStaticTree (linkNonEmpty domSkewAndStaticTreePhase)
open StaticLookup.RamGlobalStaticTree (globalStaticTreePhase recordPrepPhase sourceDirPhase)
open StaticLookup.RamEulerScatter (domThenEulerPhase domEulerSetup scatterPhase)
open StaticLookup.RamStaticTreePacked (packedBuildPhase)

private theorem linkedSize {bits : Nat} {L : Layout bits} (p q : Phase L) :
    (p.link q).code.size = p.code.size + q.code.size := by simp [Phase.link, join]

private theorem manySize {bits : Nat} {L : Layout bits} (p : Phase L) (ps : List (Phase L)) :
    (linkNonEmpty p ps).code.size = p.code.size + (ps.map fun q => q.code.size).sum := by
  induction ps generalizing p with
  | nil => simp [linkNonEmpty]
  | cons q qs ih => rw [linkNonEmpty, linkedSize, ih]; simp

private theorem sumThree {bits : Nat} {L : Layout bits} (p q r : Phase L) (a b c : Nat)
    (ha : p.code.size = a) (hb : q.code.size = b) (hc : r.code.size = c) :
    (p.link (q.link r)).code.size = a + (b + c) := by rw [linkedSize, linkedSize, ha, hb, hc]

private theorem sumFive {bits : Nat} {L : Layout bits} (p q r s t : Phase L) (a b c d e : Nat)
    (ha : p.code.size = a) (hb : q.code.size = b) (hc : r.code.size = c)
    (hd : s.code.size = d) (he : t.code.size = e) :
    (linkNonEmpty p [q, r, s, t]).code.size = a + (b + (c + (d + e))) := by
  rw [manySize]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ha, hb, hc, hd, he]

private theorem skewSize : (RamDomBuild.domSkewBuildPhase (Nat.zero_le _) (Nat.zero_le _)
    (by decide : 10 ≤ 2 ^ 21)).code.size = 340 := by
  reduce_prog_size
  rfl

open Lean in
local macro "dom_tail" : term => do
  let name := (Name.num `_private.PaperB.RamDomAndStaticTree 0) ++ `PaperB.RamDomAndStaticTree.domAndStaticTreeTail
  `(@$(mkIdent name) 21 0 0 (Nat.zero_le _) (Nat.zero_le _) (by decide))

private theorem domTailCount : ((dom_tail).map fun p => p.code.size).sum = 621 := by
  cbv

private theorem domSkewTreeSize :
    (domSkewAndStaticTreePhase (Nat.zero_le _) (Nat.zero_le _) (by decide : 10 ≤ 2 ^ 21)).code.size = 961 := by
  unfold domSkewAndStaticTreePhase
  rw [@manySize 21 (RamForestProgram.layout 21 0 0 (Nat.zero_le _) (Nat.zero_le _)), skewSize, domTailCount]

private theorem scatterSetupSize :
    (domEulerSetup (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 1 < 2 ^ 21)).code.size = 13 := by
  reduce_prog_size
  rfl

private theorem scatterLoopSize :
    (scatterPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 1 < 2 ^ 21)).code.size = 28 := by
  reduce_prog_size
  rfl

private theorem domSize : (domThenEulerPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 10 ≤ 2 ^ 21)).code.size = 1002 :=
  sumThree _ _ _ _ _ _ domSkewTreeSize scatterSetupSize scatterLoopSize

private theorem recordSize : (recordPrepPhase (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)).code.size = 9 := by
  reduce_prog_size
  rfl

private theorem buildSize : (StaticLookup.RamTreeRecords.Build.build
    (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 1 < 2 ^ 21)).code.size = 71 := by
  reduce_prog_size
  rfl

private theorem dirSize : (sourceDirPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21)).code.size = 30 := by
  reduce_prog_size
  rfl

open StaticLookup

private theorem dimsSize : (RamLevelTableBuild.pipelinePhase (RamTreeDimensions.phases
    (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 2 < 2 ^ 21))).code.size = 35 := by
  reduce_prog_size
  rfl

private theorem sizesSize : (RamLevelTableBuild.pipelinePhase (RamTreeTableSizes.phases (bits := 21)
    (hi := Nat.zero_le _) (hw := Nat.zero_le _))).code.size = 50 := by
  reduce_prog_size
  rfl

private theorem sumTwo {bits : Nat} {L : Layout bits} (p q : Phase L) (a b : Nat)
    (ha : p.code.size = a) (hb : q.code.size = b) :
    (p.link q).code.size = a + b := by rw [linkedSize, ha, hb]

private theorem join_count {bits : Nat} {L : Layout bits}
    (a b : Program L) (pc : Nat) (fit : pc < a.size) :
    (join a b pc fit).size = a.size + b.size := by simp [join]

private theorem pipeline_count {bits : Nat} {L : Layout bits} (ps : List (Phase L)) :
    (pipeline ps).size = (ps.map (fun p => p.code.size)).sum + 1 := by
  induction ps with
  | nil => rfl
  | cons head tail ih =>
    rw [pipeline, join_count, ih]
    simp [Nat.add_assoc]

set_option cbv.maxSteps 500000 in
private theorem eulerTableListSize : ((RamEulerTableBuild.buildPhases (hi := Nat.zero_le _) (hw := Nat.zero_le _)
    (by decide : 16 < 2 ^ 21)).map fun p => p.code.size).sum = 379 := by
  cbv

private theorem eulerTableSize : (RamLevelTableBuild.pipelinePhase (RamEulerTableBuild.buildPhases
    (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))).code.size = 380 :=
  (congrArg Array.size (RamLevelTableBuild.pipelinePhase_code _)).trans
    ((pipeline_count _).trans (congrArg (fun n => n + 1) eulerTableListSize))

private theorem levelTailSize : (RamLevelTableBuild.pipelinePhase (RamLevelTableBuild.phases
    (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))).code.size = 144 := by
  reduce_prog_size
  rfl

private theorem levelSize : (RamLevelTableBuild.buildPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _)
    (by decide : 16 < 2 ^ 21)).code.size = 524 :=
  sumTwo _ _ _ _ eulerTableSize levelTailSize

private theorem jumpTailSize : (RamLevelTableBuild.pipelinePhase (RamJumpTableBuild.phases
    (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))).code.size = 154 := by
  reduce_prog_size
  rfl

private theorem jumpSize : (RamJumpTableBuild.buildPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _)
    (by decide : 16 < 2 ^ 21)).code.size = 678 :=
  sumTwo _ _ _ _ levelSize jumpTailSize

private theorem finishSize : (RamLevelTableBuild.pipelinePhase (RamStaticTreeFinish.phases
    (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))).code.size = 176 := by
  reduce_prog_size
  rfl

private theorem fullBuildSize : (RamStaticTreeFinish.buildPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _)
    (by decide : 16 < 2 ^ 21)).code.size = 854 :=
  sumTwo _ _ _ _ jumpSize finishSize

private theorem packedSize : (packedBuildPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21)).code.size = 939 :=
  sumThree _ _ _ _ _ _ dimsSize sizesSize fullBuildSize

private theorem staticLength : (globalStaticTreePhase (hi := Nat.zero_le _) (hw := Nat.zero_le _)
    (by decide : 16 < 2 ^ 21)).code.size = 2051 :=
  sumFive _ _ _ _ _ _ _ _ _ _ domSize recordSize buildSize dirSize packedSize

private theorem tagged3_eq : tagged3 =
    taggedLift ⟨0, by decide⟩
      (globalStaticTreePhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21)).code := rfl

private theorem liftCount {bits : Nat} (pin : Word bits) (code : Array (Instr bits 15))
    (same : code.size = 2051) : (taggedLift pin code).size = 8205 := by
  simp only [taggedLift, RamV14RedirectTemplate.liftTemplate, Array.size_map, Array.size_ofFn, same]

private theorem tagged3Expanded_size :
    (taggedLift (⟨0, by decide⟩ : Word 21)
      (globalStaticTreePhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21)).code).size = 8205 :=
  liftCount _ _ staticLength

theorem tagged3_size : tagged3.size = 8205 :=
  (congrArg Array.size tagged3_eq).trans tagged3Expanded_size

end PaperB.RamV14GlobalTags

#print axioms PaperB.RamV14GlobalTags.tagged3_size
