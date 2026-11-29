module
public import V14GlobalTagsBack
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace PaperB.RamV14GlobalTags
open RamProgram RamProgram.FixedROM
open RamV14TaggedRedirect RamV14ProgramTags
open RamFamilyForestLoop (modeFamilyForestLoopProgram familyForestLoopCode_size)
open RamForestProgram.RawBuild (modeLargeBuildProgram)
open StaticLookup.RamGlobalStaticTree (globalStaticTreePhase recordPrepPhase sourceDirPhase)
open StaticLookup.RamEulerScatter (domThenEulerPhase)
open StaticLookup.RamTreeRecords.Build (build)
open StaticLookup.RamStaticTreePacked (packedBuildPhase)
open RamDomAndStaticTree (linkNonEmpty)
open RamV14GlobalPack
open Machine (Word)

private theorem linkedSize {bits : Nat} {L : Layout bits} (p q : Phase L) :
    (p.link q).code.size = p.code.size + q.code.size := by
  simp [Phase.link, join]

open RamForestProgram.Sweep (SearchMode modeSweepPhase)
open RamForestProgram.DictSort (dictSortPhase)
open RamForestProgram.RawBuild (stage1Phase kahnStagePhase stage1BPhase)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem scheduleKahnLength : (kahnStagePhase (hi := Nat.zero_le _) (hw := Nat.zero_le _)
    (by decide : 4 ≤ 2 ^ 21)).code.size = 201 := by
  reduce_prog_size
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem scheduleBLength : (stage1BPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _)
    (by decide : 4 ≤ 2 ^ 21)).code.size = 176 := by
  reduce_prog_size
  rfl

private theorem sumTwo {bits : Nat} {L : Layout bits} (p q : Phase L) (a b : Nat)
    (ha : p.code.size = a) (hb : q.code.size = b) :
    (p.link q).code.size = a + b := by rw [linkedSize, ha, hb]

private theorem stage1Length : (stage1Phase (hi := Nat.zero_le _) (hw := Nat.zero_le _)
    (by decide : 4 ≤ 2 ^ 21)).code.size = 377 :=
  sumTwo _ _ _ _ scheduleKahnLength scheduleBLength

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem dictLength : (dictSortPhase (Nat.zero_le _) (Nat.zero_le _) (by decide : 8 ≤ 2 ^ 21)).code.size = 186 := by
  reduce_prog_size
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem sweepLength : (modeSweepPhase (Nat.zero_le _) (Nat.zero_le _) (by decide : 8 ≤ 2 ^ 21) (.cutoff (by decide))).code.size = 793 := by
  reduce_prog_size
  rfl

private theorem sumThree {bits : Nat} {L : Layout bits} (p q r : Phase L) (a b c : Nat)
    (ha : p.code.size = a) (hb : q.code.size = b) (hc : r.code.size = c) :
    (p.link (q.link r)).code.size = a + (b + c) := by rw [linkedSize, linkedSize, ha, hb, hc]

private theorem forestFrontLength : (PaperB.RamForestProgram.RawBuild.modeLargeFrontPhase
    (Nat.zero_le _) (Nat.zero_le _) (by decide : 8 ≤ 2 ^ 21) (.cutoff (by decide))).code.size = 1356 :=
  sumThree _ _ _ _ _ _ stage1Length dictLength sweepLength

private theorem forestFinishLength :
    (PaperB.RamForestProgram.Finish.fullPackedFinishProgram (bits := 21)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _)).size = 132 := by
  reduce_prog_size
  rfl

private theorem join_count {bits : Nat} {L : Layout bits}
    (a b : Program L) (pc : Nat) (fit : pc < a.size) :
    (join a b pc fit).size = a.size + b.size := by simp [join]

private theorem forestWorkerLength : (modeLargeBuildProgram (Nat.zero_le _) (Nat.zero_le _)
    (by decide : 8 ≤ 2 ^ 21) (.cutoff (by decide))).size = 1488 := by
  unfold modeLargeBuildProgram
  dsimp only
  rw [@join_count 21 (RamForestProgram.layout 21 0 0 (Nat.zero_le _) (Nat.zero_le _)),
    forestFrontLength, forestFinishLength]

private theorem forestBuildCount {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (prog : Array (Instr bits 15)) (wide : 32 ≤ 2 ^ bits)
    (same : prog.size = 1488) :
    (RamFamilyForestLoop.familyForestLoopCode (hi := hi) (hw := hw) prog wide).size = 6348 :=
  (familyForestLoopCode_size (hi := hi) (hw := hw) prog wide).trans
    (congrArg (fun n => 396 + 4 * n) same)

private theorem forestLength :
    (modeFamilyForestLoopProgram (hi := Nat.zero_le _) (hw := Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (by decide : 32 ≤ 2 ^ 21) (.cutoff (by decide))).size = 6348 :=
  forestBuildCount (hi := Nat.zero_le _) (hw := Nat.zero_le _) _ (by decide) forestWorkerLength

private theorem tagged5_eq : tagged5 =
    (modeFamilyForestLoopProgram (hi := Nat.zero_le _) (hw := Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (by decide : 32 ≤ 2 ^ 21) (.cutoff (by decide))).map Slot.fixed := rfl

theorem tagged5_size : tagged5.size = 6348 :=
  (congrArg Array.size tagged5_eq).trans (Array.size_map.trans forestLength)

end PaperB.RamV14GlobalTags

#print axioms PaperB.RamV14GlobalTags.tagged5_size
