module

public import PaperB.RamOwnerExitPipeline

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

namespace PaperB.StaticLookup.RamOwnerExitSlice

open Machine (Word)
open RamProgram RamProgram.FixedROM RamProgram.ExitSummaryBuild
open RamDataSliceAdapter (BodyRelocated SliceConfig SliceSim liftRunWithPayload)
open RamForestProgram.RawBuild (CompletedSweep ForestColumns labelsBase ranksBase)
open RamForestProgram.Sweep (slNext)
open RamForestProgram.Finish (packedPayload)
open RamOwnerExitSetup (Registers stageFromRegisters)
open RamOwnerExitProducer (Banks)
open RamOwnerExitPipeline (restoreBlock run_exit_pipeline)
open RamOwnerReturn (Installed)
open RamLadder (atCell)
open RamQuotientEmitter
open RamFamilyForestLoop (countingSortedArcs countingSortedArcs_length)
open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract (ActualSealedContract)
open RetainedProperLoss (packWordColumns)

variable {bits inputCap workCap outerIn outerWork : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
variable {outerHi : outerIn ≤ 2^bits} {outerHw : outerWork ≤ 2^bits}
private abbrev ownerLayout (hi : inputCap ≤ 2^bits) (hw : workCap ≤ 2^bits) : Layout bits :=
  ⟨16,inputCap,workCap,hi,hw⟩
private abbrev graphLayout (hi : outerIn ≤ 2^bits) (hw : outerWork ≤ 2^bits) : Layout bits :=
  ⟨17,outerIn,outerWork,hi,hw⟩
local notation "M" => ownerLayout hi hw
local notation "Outer" => graphLayout outerHi outerHw

/-- Interpret the owner workspace and the first sixteen registers of
the graph machine at the exit entry. This view allocates no RAM words. -/
def entryView (s : State Outer) (workBase : Nat) (fit : workBase+workCap ≤ outerWork) : State M :=
  ⟨s.regs.extract 0 16,s.data.extract workBase (workBase+workCap),0,
    by rw [Array.size_extract,s.regs_size]; rfl,
    by rw [Array.size_extract,s.data_size,Nat.min_eq_left fit,Nat.add_sub_cancel_left]⟩

theorem entryView_sim (s : State Outer) {workBase entry : Nat}
    (fit : workBase+workCap ≤ outerWork) (atEntry : s.pc = entry) :
    SliceSim (regs := 16) rfl rfl workBase entry s.data (entryView (hi := hi) (hw := hw) s workBase fit) s := by
  refine ⟨by simpa only [entryView,Nat.mul_zero,Nat.add_zero] using atEntry,?_,?_,fun _ _ => rfl⟩
  · intro i
    change s.regs[i.val]? = (s.regs.extract 0 16)[i.val]?
    rw [Array.getElem?_extract,s.regs_size]
    simp only [Nat.min_eq_left (by decide : 16 ≤ 17),Nat.sub_zero,ite_eq_left i.isLt,Nat.zero_add]
  · intro j useful
    change s.data[workBase+j]? = (s.data.extract workBase (workBase+workCap))[j]?
    rw [Array.getElem?_extract,s.data_size,Nat.min_eq_left fit,Nat.add_sub_cancel_left,
      ite_eq_left useful]

/-- Execute the entire placed exit pipeline inside the graph machine's
active owner slice. The returned certificate describes the local words
left in that slice and frames the graph memory outside it. -/
theorem run_in_owner_slice {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    {rank : Vertex (S.ramQuotient d) → Nat} {F : JumpForest} {origin : Array (Word bits)}
    (sweep : CompletedSweep (S.ramQuotient d) rank F origin)
    (columns : ForestColumns (S.ramQuotient d) rank F origin)
    (flat : (S.ramQuotient d).IsFlat)
    (rankArc : ∀ u v : Vertex (S.ramQuotient d), (S.ramQuotient d).HasQuotientArc u v → rank u < rank v)
    (width : 1+18*(S.ramQuotient d).vertexCount < 2^bits)
    (wide : 100 ≤ 2^bits) (word : workCap < 2^bits)
    (input : Input M) (start : State M) {code : Program M} {afterStage : Nat}
    {inCap exitCap : Nat} {inFit : inCap ≤ 2^bits} {exitFit : exitCap ≤ 2^bits}
    {base forestAddr table arcSrc arcHead arcTail offset : Nat} {inPin workPin : Word bits}
    (args : Registers start table base (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount
        sweep.reader.out.tables.next g.vertexCount forestAddr arcSrc arcHead arcTail)
    (atEntry : start.pc = 0)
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
      code 0 afterStage)
    (restore : Placed code afterStage (restoreBlock wide inPin))
    (exitPlaced : BodyRelocated rfl inPin workPin
      (exitSummaryBuildProgram (hi := inFit) (hw := exitFit) wide) code (afterStage+6))
    (room : afterStage+6+4*(exitSummaryBuildProgram (hi := inFit) (hw := exitFit) wide).size < code.size)
    (halt : code[afterStage+6+4*(exitSummaryBuildProgram (hi := inFit) (hw := exitFit) wide).size]? = some .halt)
    (outerInput : Input Outer) (outerStart : State Outer) {loop : Program Outer}
    {inputPin arenaPin : Word bits} {inputBase workBase entry : Nat}
    (cfg : SliceConfig M Outer inputPin arenaPin inputBase workBase input outerStart.data)
    (sim : SliceSim (regs := 16) rfl rfl workBase entry outerStart.data start outerStart)
    (placed : BodyRelocated (regs := 16) rfl inputPin arenaPin code loop entry)
    (outsidePC : entry+4*code.size < loop.size) :
    let H := S.ramQuotient d
    let size := H.vertexCount+4*sweep.reader.out.tables.next+3*H.arcCount
    ∃ (t : State Outer) (data : Array (Word bits)) (work : Nat),
      work ≤ 4*(12000*(H.vertexCount+H.arcCount+1)*OracleContract.L H.vertexCount+6*size+150) ∧
      Steps loop outerInput work outerStart t ∧ t.pc = entry+4*code.size ∧
      (∀ j < workCap, t.data[workBase+j]? = data[j]?) ∧
      (∀ j, (j < workBase ∨ workBase+workCap ≤ j) → t.data[j]? = outerStart.data[j]?) ∧
      data.size = workCap ∧
      (∀ j, j ≠ slNext → (j < table ∨ offset+exitCap ≤ j) → data[j]? = start.data[j]?) ∧
      ∃ C : ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank sweep.large
        sweep.reader (RamStaticReaderBridge.denseRank S) rankArc flat bits g.vertexCount,
        Nonempty (Banks sweep C data offset) := by
  intro H size
  let bound := 12000*(H.vertexCount+H.arcCount+1)*OracleContract.L H.vertexCount+6*size+150
  let valid (data : Array (Word bits)) : Prop :=
    data.size = workCap ∧
      (∀ j, j ≠ slNext → (j < table ∨ offset+exitCap ≤ j) → data[j]? = start.data[j]?) ∧
      ∃ C : ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank sweep.large
        sweep.reader (RamStaticReaderBridge.denseRank S) rankArc flat bits g.vertexCount,
        Nonempty (Banks sweep C data offset)
  have zero : Phase.initial start = start := by
    cases start
    simp only [Phase.initial,State.mk.injEq]
    exact ⟨True.intro,True.intro,atEntry.symm⟩
  have native : ∃ (t : State M) (work : Nat),
      work ≤ bound ∧ run code input work (Phase.initial start) = some ⟨t,work⟩ ∧ valid t.data := by
    obtain ⟨t,work,cost,ran,pc,frame,C,banks⟩ :=
      run_exit_pipeline (hi := hi) (hw := hw) S d sweep columns flat rankArc width wide word input start
        args atEntry inputRoom workspaceRoom space workFits forestBefore forestWords arcBefore arcWords
        forestEnd source sameSize tableBefore inputAbove pins pinApart inValue workValue
        staging restore exitPlaced room
    have stop : code[t.pc]? = some .halt := pc.symm ▸ halt
    have exactCost := Nat.succ_le_succ cost
    rw [zero]
    exact ⟨t,work+1,exactCost,ran.halts (RamProgram.step_halt_at stop),t.data_size,frame,C,banks⟩
  exact liftRunWithPayload (regs := 16) (bound := bound) (valid := valid) rfl rfl
    outerInput native zero cfg sim placed outsidePC

end PaperB.StaticLookup.RamOwnerExitSlice
