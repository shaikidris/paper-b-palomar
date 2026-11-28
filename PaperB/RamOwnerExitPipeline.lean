module

public import PaperB.RamOwnerExitSetup
public import PaperB.RamOwnerExitProducer
public import PaperB.RamOwnerReturn

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PaperB.StaticLookup.RamOwnerExitPipeline

open Machine (Word)
open RamProgram RamProgram.FixedROM RamProgram.ExitSummaryBuild
open RamDataSliceAdapter (BodyRelocated SliceConfig)
open RamForestProgram.RawBuild (CompletedSweep ForestColumns labelsBase ranksBase)
open RamForestProgram.Sweep (slNext)
open RamForestProgram.Finish (packedPayload)
open RamOwnerExitSetup (Registers stageFromRegisters run_stage_from_registers)
open RamOwnerExitProducer (Banks run_from_packed)
open RamOwnerReturn (Installed return_run)
open RamLadder (atCell)
open RamQuotientEmitter
open RamFamilyForestLoop (countingSortedArcs countingSortedArcs_length)
open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract (ActualSealedContract)
open RetainedProperLoss (packWordColumns)

variable {bits inputCap workCap : Nat} {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
private abbrev ownerLayout (hi : inputCap ≤ 2^bits) (hw : workCap ≤ 2^bits) : Layout bits :=
  ⟨16,inputCap,workCap,hi,hw⟩
local notation "M" => ownerLayout hi hw

private def twoWord (wide : 100 ≤ 2^bits) : Word bits :=
  ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 100) wide⟩

private def restoreArguments (wide : 100 ≤ 2^bits) (inputPin : Word bits) : List (Instr bits 16) :=
  [.imm 3 inputPin, .loadData 3 3, .imm 4 (twoWord wide), .add 3 3 4]

/-- Read the relocated input address, select its count word, and restore
the low forest count cell. -/
def restoreBlock (wide : 100 ≤ 2^bits) (inputPin : Word bits) : List (Instr bits 16) :=
  restoreArguments wide inputPin ++ [.loadData 5 3, .storeData 4 5]

private theorem word_at {mem : Array (Word bits)} {address value : Nat}
    (read : atCell mem address value) (fits : value < 2^bits) :
    mem[address]? = some ⟨value,fits⟩ := by
  obtain ⟨w,stored,same⟩ := Option.map_eq_some_iff.mp read
  exact stored.trans (congrArg some (Fin.ext same))

private theorem run_restoreArguments (wide : 100 ≤ 2^bits)
    {inputPin : Word bits} {inBase entry : Nat} {code : Program M}
    (input : Input M) {s : State M} (start : s.pc = entry)
    (placed : Placed code entry (restoreArguments wide inputPin))
    (room : entry+4 < code.size)
    (pin : atCell s.data inputPin.val inBase) (word : inBase+2 < 2^bits) :
    ∃ t, Steps code input 4 s t ∧ t.pc = entry+4 ∧ t.data = s.data ∧
      (reg t 3).val = inBase+2 ∧ (reg t 4).val = slNext := by
  have imm : code[s.pc]? = some (.imm 3 inputPin) := by
    rw [start]; exact placed 0 _ rfl
  obtain ⟨a,sa,pcA,atA,_,dataA⟩ :=
    RamDagReach.step_imm16 (input := input) imm (by omega)
  have fetchA : code[a.pc]? = some (.loadData 3 3) := by
    rw [pcA,start]; exact placed 1 _ rfl
  have fits : inBase < 2^bits := by omega
  have load : a.data[(reg a 3).val]? = some ⟨inBase,fits⟩ := by
    rw [dataA,atA]; exact word_at pin fits
  obtain ⟨b,sb,pcB,atB,_,dataB⟩ :=
    RamProgram.step_loadData_at (input := input) fetchA load (by omega)
  have fetchB : code[b.pc]? = some (.imm 4 (twoWord wide)) := by
    rw [pcB,pcA,start,Nat.add_assoc]; exact placed 2 _ rfl
  obtain ⟨c,sc,pcC,atC,keepC,dataC⟩ :=
    RamDagReach.step_imm16 (input := input) fetchB (by omega)
  have fetchC : code[c.pc]? = some (.add 3 3 4) := by
    rw [pcC,pcB,pcA,start,Nat.add_assoc,Nat.add_assoc]; exact placed 3 _ rfl
  obtain ⟨t,st,pcT,out,keepT,dataT⟩ :=
    RamProgram.step_add_at (input := input) fetchC (by omega)
  have holds : reg c 3 = ⟨inBase,fits⟩ := (keepC 3 (show (3 : Fin 16) ≠ 4 by decide)).trans atB
  refine ⟨t,.cons sa (.cons sb (.cons sc (.cons st (.zero _)))),by omega,
    dataT.trans (dataC.trans (dataB.trans dataA)),?_,?_⟩
  · rw [out,holds,atC,WordOps.add_no_wrap _ _ word]
    rfl
  · rw [keepT 4 (show (4 : Fin 16) ≠ 3 by decide),atC]
    rfl

/-- In a single placed RAM trace, generate and stage the exit input,
restore the count and run the relocated exit builder. The staged input
and restored forest are established by the earlier steps of this trace. -/
theorem run_exit_pipeline {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    {rank : Vertex (S.ramQuotient d) → Nat} {F : JumpForest} {origin : Array (Word bits)}
    (sweep : CompletedSweep (S.ramQuotient d) rank F origin)
    (columns : ForestColumns (S.ramQuotient d) rank F origin)
    (flat : (S.ramQuotient d).IsFlat)
    (rankArc : ∀ u v : Vertex (S.ramQuotient d), (S.ramQuotient d).HasQuotientArc u v → rank u < rank v)
    (width : 1+18*(S.ramQuotient d).vertexCount < 2^bits)
    (wide : 100 ≤ 2^bits) (word : workCap < 2^bits)
    (input : Input M) (start : State M) {code : Program M} {entry afterStage : Nat}
    {inCap exitCap : Nat} {inFit : inCap ≤ 2^bits} {exitFit : exitCap ≤ 2^bits}
    {base forestAddr table arcSrc arcHead arcTail offset : Nat} {inPin workPin : Word bits}
    (args : Registers start table base (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount
        sweep.reader.out.tables.next g.vertexCount forestAddr arcSrc arcHead arcTail)
    (atEntry : start.pc = entry)
    (inputRoom : base+inCap ≤ offset) (workspaceRoom : offset+exitCap ≤ workCap)
    (space : 4+(S.ramQuotient d).vertexCount+4*sweep.reader.out.tables.next+
      3*(S.ramQuotient d).arcCount ≤ inCap)
    (workFits : exitWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ≤ exitCap)
    (forestBefore : forestAddr+(packWordColumns sweep.reader width).wordCount ≤ table)
    (forestWords : ∀ j < (packWordColumns sweep.reader width).wordCount,
      start.data[forestAddr+j]? = (packedPayload (packWordColumns sweep.reader width))[j]?)
    (arcBefore : arcSrc+(S.ramQuotient d).arcCount ≤ table ∧
      arcHead+(S.ramQuotient d).arcCount ≤ table ∧ arcTail+(S.ramQuotient d).arcCount ≤ table)
    (arcWords : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1+(S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell start.data (arcSrc+k) a.srcLocal ∧
      atCell start.data (arcHead+k) a.headLocal ∧
      atCell start.data (arcTail+k) a.tailEntry)
    (forestEnd : labelsBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount+
      (S.ramQuotient d).vertexCount ≤ table)
    (source : ∀ j, ranksBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ≤ j →
      j < labelsBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount+
      (S.ramQuotient d).vertexCount → start.data[j]? = origin[j]?)
    (sameSize : start.data.size = origin.size)
    (tableBefore : table+16 ≤ base) (inputAbove : slNext < base)
    (pins : inPin.val < table ∧ workPin.val < table)
    (pinApart : inPin.val ≠ slNext ∧ workPin.val ≠ slNext)
    (inValue : atCell start.data inPin.val base) (workValue : atCell start.data workPin.val offset)
    (staging : Installed (L := M)
      (stageFromRegisters (hi := hi) (hw := hw) (Nat.lt_of_lt_of_le (by decide : 1 < 100) wide)).code
      code entry afterStage)
    (restore : Placed code afterStage (restoreBlock wide inPin))
    (exitPlaced : BodyRelocated rfl inPin workPin
      (exitSummaryBuildProgram (hi := inFit) (hw := exitFit) wide) code (afterStage+6))
    (room : afterStage+6+4*(exitSummaryBuildProgram (hi := inFit) (hw := exitFit) wide).size < code.size) :
    let H := S.ramQuotient d
    let size := H.vertexCount+4*sweep.reader.out.tables.next+3*H.arcCount
    ∃ (t : State M) (work : Nat),
      work ≤ 12000*(H.vertexCount+H.arcCount+1)*OracleContract.L H.vertexCount+6*size+149 ∧
      Steps code input work start t ∧
      t.pc = afterStage+6+4*(exitSummaryBuildProgram (hi := inFit) (hw := exitFit) wide).size ∧
      (∀ j, j ≠ slNext → (j < table ∨ offset+exitCap ≤ j) → t.data[j]? = start.data[j]?) ∧
      ∃ C : ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank sweep.large
        sweep.reader (RamStaticReaderBridge.denseRank S) rankArc flat bits g.vertexCount,
        Nonempty (Banks sweep C t.data offset) := by
  intro H size
  have inputFits : base+inCap ≤ workCap := by omega
  obtain ⟨u,_,staged,ran,_,_,slice,valid,frame⟩ :=
    run_stage_from_registers S d sweep.reader width _ word input start (inFit := inFit) (exitFit := exitFit)
      args inputFits space forestBefore forestWords arcBefore arcWords tableBefore
  let returned := {u with pc := afterStage}
  have stageTrace : Steps code input (6*size+143) start returned :=
    return_run staging atEntry ran
  have preserves (j : Nat) (low : j < table) : returned.data[j]? = start.data[j]? :=
    frame j (.inl low) (.inl (by omega))
  have savedInput : atCell returned.data inPin.val base :=
    (congrArg (Option.map Fin.val) (preserves _ pins.1)).trans inValue
  have savedWork : atCell returned.data workPin.val offset :=
    (congrArg (Option.map Fin.val) (preserves _ pins.2)).trans workValue
  have argumentCode : Placed code afterStage (restoreArguments wide inPin) :=
    RamProgram.ExitSummaryBuild.Placed_append_left restore
  have countBlock : Placed code (afterStage+4) [.loadData 5 3, .storeData 4 5] :=
    RamProgram.ExitSummaryBuild.Placed_append_right restore
  have baseWord : base+2 < 2^bits := by omega
  have argsRoom : afterStage+4 < code.size := by omega
  obtain ⟨ready,prepare,pc,arena,srcAt,dstAt⟩ :=
    run_restoreArguments wide input (s := returned) (entry := afterStage)
      rfl argumentCode argsRoom savedInput baseWord
  have baseFit : base < 2^bits := by omega
  have offsetFit : offset < 2^bits := by omega
  have tableOffset : table ≤ offset := by omega
  have tableRoom : table ≤ workCap := by omega
  have config : SliceConfig _ M inPin workPin base offset staged ready.data :=
    ⟨baseFit,offsetFit,Nat.lt_of_lt_of_le pins.1 tableRoom,Nat.lt_of_lt_of_le pins.2 tableRoom,
      inputFits,workspaceRoom,arena.symm ▸ word_at savedInput baseFit,arena.symm ▸ word_at savedWork offsetFit,
      .inl (Nat.lt_of_lt_of_le pins.1 tableOffset),.inl (Nat.lt_of_lt_of_le pins.2 tableOffset),
      .inl inputRoom,fun j hj => arena.symm ▸ slice j hj⟩
  have kept (j : Nat) (lo : ranksBase H.vertexCount H.arcCount ≤ j)
      (upper : j < labelsBase H.vertexCount H.arcCount+H.vertexCount) :
      ready.data[j]? = origin[j]? := by
    rw [arena,preserves j (Nat.lt_of_lt_of_le upper forestEnd)]
    exact source j lo upper
  have readySize : ready.data.size = origin.size := (ready.data_size.trans start.data_size.symm).trans sameSize
  have workAbove : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ offset :=
    Nat.le_trans forestEnd tableOffset
  have exitAt : BodyRelocated rfl inPin workPin
      (exitSummaryBuildProgram (hi := inFit) (hw := exitFit) wide) code (afterStage+4+2) := exitPlaced
  have exitRoom : afterStage+4+2+4*(exitSummaryBuildProgram (hi := inFit) (hw := exitFit) wide).size <
      code.size := room
  obtain ⟨t,work,workBound,exitSteps,exitPC,exitFrame,C,banks⟩ :=
    run_from_packed (hi := hi) (hw := hw) wide input ready sweep columns valid flat rankArc workFits
      3 4 5 (by decide) countBlock pc srcAt dstAt workAbove inputAbove pinApart.1 pinApart.2
      readySize kept config exitAt exitRoom
  have bodyTerms : 4+H.vertexCount+4*sweep.reader.out.tables.next+3*H.arcCount ≤ inCap := space
  have bodyFits : 4+size ≤ inCap := by
    change 4+(H.vertexCount+4*sweep.reader.out.tables.next+3*H.arcCount) ≤ inCap
    simpa only [Nat.add_assoc] using bodyTerms
  have stagedEnd : base+4+size ≤ offset := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left bodyFits base) inputRoom
  have measured : work ≤ 12000*(H.vertexCount+H.arcCount+1)*OracleContract.L H.vertexCount+2 := workBound
  refine ⟨t,(6*size+143)+4+work,by omega,(stageTrace.append prepare).append exitSteps,
    exitPC,?_,C,banks⟩
  intro j notCount outside
  rcases outside with low | high
  · exact (exitFrame j notCount (.inl (by omega))).trans
      ((congrArg (fun data => data[j]?) arena).trans (preserves j low))
  · exact (exitFrame j notCount (.inr high)).trans
      ((congrArg (fun data => data[j]?) arena).trans
        (frame j (.inr (by omega)) (.inr (by omega))))

end PaperB.StaticLookup.RamOwnerExitPipeline
