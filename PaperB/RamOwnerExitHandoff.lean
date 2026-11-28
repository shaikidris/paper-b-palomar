module

public import PaperB.RamOwnerExitProducer
public import PaperB.RamOwnerIteration

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 420000

namespace PaperB.StaticLookup.RamOwnerExitHandoff

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords)
open RamLadder (atCell)
open RamOwnerCallEntry (Slots MetadataAt resumeBlock)
open RamOwnerReturn (Installed)
open RamOwnerIteration (beforeWorker beforeWorker_placed run_iteration)
open RamOwnerExitProducer (Banks)
open RamOwnerRetention (lookupSpans Descriptors RetainedView)
open LabelledQuotient
open ExitActualContract
open ForestHead (Vertex)
open ExitMap.Retention (rankBound_mono)
open RamForestProgram.RawBuild
open RamQuotientArena (fromFloor extraWords)

variable {bits inputCap cap outerIn outerCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : cap ≤ 2^bits}
variable {oi : outerIn ≤ 2^bits} {ow : outerCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap cap hi hw
private abbrev callerLayout (oi : outerIn ≤ 2^bits) (ow : outerCap ≤ 2^bits) : Layout bits :=
  ⟨17,outerIn,outerCap,oi,ow⟩
local notation "Outer" => callerLayout oi ow

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {rank : Vertex H → Nat} {forest : JumpForest}
variable {entryRank : Fin H.origVertexCount → Nat} {endpoints : Nat} {flat : H.IsFlat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {origin : Array (Word bits)} {sweep : CompletedSweep H rank forest origin}
variable {C : ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank
  sweep.large sweep.reader entryRank rankArc flat bits endpoints}
variable {data : Array (Word bits)} {offset : Nat}
variable (banks : Banks sweep C data offset)

local notation "N" => sweep.reader.out.tables.next
local notation "B" => C.built
local notation "F" => C.built.bundle.F
local notation "D" => Occurrence.ActualBuiltBank.numbering C.built
local notation "Records" => banks.records.base.val
local notation "Bases" => banks.bases.start

/-- The packed lengths sent to the suffix allocator and retained directory. -/
def payloadSize (graph : LabelledQuotient) (nodes : Nat) : Nat :=
  extraWords nodes+8*graph.vertexCount+5*nodes+19

/-- The allocator evaluates this linear expression using the live vertex
and forest-node counts. -/
theorem payloadSize_eq (graph : LabelledQuotient) (nodes : Nat) :
    payloadSize graph nodes = 16026*nodes+8*graph.vertexCount+5969 := by
  rw [payloadSize,extraWords,RamWeightedSlices.totalWords_eq,RamPairTreeBuild.arenaWords]
  omega

omit [DecidableEq H.CutPair] in
private theorem labels_above_metadata (large : 3 ≤ H.vertexCount) :
    33 ≤ labelsBase H.vertexCount H.arcCount+H.vertexCount := by
  unfold labelsBase backSndBase backFstBase jumpBase dictBase candSndBBase candFstBBase
    candSndABase candFstABase predBufBase rowEndBase rowStartBase ranksBase orderBase stampsBase
    indegBase csrArenaWords
  omega

/-- Numerical conditions read by the lookup worker, derived from the
live exit certificate and the end of the owner workspace allocation. -/
structure Geometry (floor : Nat) : Prop where
  columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor
  maps : Records+18*(F).size ≤ floor
  baseEnd : Bases+6*H.vertexCount ≤ floor
  floorAbove : 33 ≤ floor
  mapsAbove : 33 ≤ Records
  basesAbove : 33 ≤ Bases
  depthAbove : ∀ v, 33 ≤ (banks.records.depthAddr v).val

theorem geometry {floor : Nat} (afterForest : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ offset)
    (afterExit : offset+19*N+6*H.vertexCount ≤ floor) : Geometry banks floor := by
  have lower := Nat.le_trans (labels_above_metadata sweep.large) afterForest
  have hiFloor : offset ≤ floor := by omega
  have count : (F).size = N := (B).bundle.G.size_eq
  have maps : Records+18*(F).size ≤ floor := by rw [banks.recordsStart,count]; omega
  have bases : Bases+6*H.vertexCount ≤ floor := by rwa [banks.basesStart]
  refine ⟨Nat.le_trans afterForest hiFloor,maps,bases,Nat.le_trans lower hiFloor,?_,?_,?_⟩
  · rw [banks.recordsStart]
    exact Nat.le_trans lower (Nat.le_add_right _ _)
  · rw [banks.basesStart]
    exact Nat.le_trans lower (Nat.le_add_right _ _)
  · intro v
    rw [banks.depthStart]
    exact Nat.le_trans lower (Nat.le_add_right _ _)

private theorem capacity {floor cap : Nat}
    (room : floor+extraWords (F).size+16+payloadSize H (F).size ≤ cap) :
    floor+extraWords (F).size ≤ cap := by omega

private def layout {floor cap : Nat}
    (g : Geometry banks floor)
    (room : floor+extraWords (F).size+16+payloadSize H (F).size ≤ cap)
    (word : cap < 2^bits) :=
  fromFloor H F floor Bases Records sweep.large (D).positive banks.forestColumns.occupied
    g.columns g.maps (Nat.le_trans (by decide : 22 ≤ 33) g.basesAbove) g.baseEnd (capacity room) word

private def snapshot (s : State Outer) (data : Array (Word bits)) (size : data.size = cap) : State M :=
  ⟨Array.ofFn fun r : Fin 16 => reg s (RamDataSliceAdapter.liftReg r),data,0,Array.size_ofFn,size⟩

attribute [local irreducible] RamOwnerBuildRetain.program RamOwnerReturn.Installed

/-- Invoke the allocator, lookup constructor and retention worker on the
actual output words of the exit slice. The call uses the same certified
numbering, packed records and sealed bases, at their physical addresses. -/
theorem run_from_banks (slots : Slots bits outerCap)
    {floor cursor inBase dirBase owner entry continuation : Nat}
    (input : Input M) (raw : RawQuotientInput (RamQuotientSources.smallInput input) H)
    (dataSize : data.size = cap)
    (afterForest : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ offset)
    (afterExit : offset+19*N+6*H.vertexCount ≤ floor)
    (arena : floor+extraWords (F).size+16+payloadSize H (F).size ≤ cap)
    (word : cap < 2^bits) (endWord : endpoints < 2^bits) (wide : 5950 < 2^bits)
    (outerInput : Input Outer) (outerStart : State Outer) (loop : Program Outer)
    (atEntry : outerStart.pc = entry) (room : entry+35 < loop.size)
    (prelude : Placed loop entry (beforeWorker (ow := ow) slots
      (Nat.lt_trans (by decide : 1 < 5950) wide)))
    (installed : Installed (L := Outer)
      (RamOwnerBuildRetain.program (hi := hi) (hw := hw) (oi := oi) (ow := ow)
        slots.inputPin slots.workPin wide (argBase := slots.args) (slots.argFits ow))
        loop (entry+35) continuation)
    (resumePlaced : Placed loop continuation (resumeBlock (ow := ow) slots))
    (resumeRoom : continuation+4 < loop.size)
    (available : cap ≤ cursor) (cursorFits : cursor ≤ outerCap)
    (inputFits : inBase+inputCap ≤ outerCap)
    (apart : inBase+inputCap ≤ cursor-cap ∨ cursor ≤ inBase)
    (argsBelow : slots.args+11 ≤ dirBase+2*owner)
    (rowBelowInput : dirBase+2*owner+2 ≤ inBase)
    (rowBelowWork : dirBase+2*owner+2 ≤ cursor-cap)
    (inputSlice : ∀ j < inputCap, outerStart.data[inBase+j]? = input.words[j]?)
    (workSlice : ∀ j < cap, outerStart.data[cursor-cap+j]? = data[j]?)
    (stored : MetadataAt outerStart.data slots.args
      ⟨H.vertexCount,H.arcCount,(F).size,floor,Bases,Records,max N endpoints⟩)
    (cursorAt : (reg outerStart 0).val = cursor) (capacityAt : (reg outerStart 1).val = cap)
    (wordsAt : (reg outerStart 2).val = payloadSize H (F).size) (widthAt : (reg outerStart 3).val = 16)
    (ownerAt : (reg outerStart 9).val = owner) (dirAt : (reg outerStart 10).val = dirBase)
    (inputAt : (reg outerStart 13).val = inBase) :
    let X := layout banks (geometry banks afterForest afterExit) arena word
    let fitD : sliceWords (F).size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) word
    let fitO : sliceWords (4*(F).size+1) < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) word
    let payload := payloadSize H (F).size
    ∃ (t : State Outer) (built : State M) (work : Nat),
      payload ≤ 43950*H.vertexCount ∧
      work ≤ 4*(59+44401821*(H.vertexCount*OracleContract.L H.vertexCount)) + 17 + 4*(6*payload+178)+39 ∧
      Steps loop outerInput work outerStart t ∧ t.pc = continuation+4 ∧
      (reg t 7).val = cursor-payload-16 ∧ (reg t 9).val = owner ∧
      (∀ j, j ≠ slots.inputPin.val → j ≠ slots.workPin.val →
        (j < slots.args ∨ slots.args+11 ≤ j) →
        (j < dirBase+2*owner ∨ dirBase+2*owner+2 ≤ j) →
        (j < cursor-cap ∨ cursor ≤ j) → t.data[j]? = outerStart.data[j]?) ∧
      (∀ j, cursor ≤ j → t.data[j]? = outerStart.data[j]?) ∧
      atCell t.data (dirBase+2*owner) (cursor-payload-16) ∧
      atCell t.data (dirBase+2*owner+1) (cursor-payload) ∧
      RamQuotientResident.Prepared B X.C X.A X.L X.K
        (Nat.lt_trans (by decide : 16 < 5950) wide) fitD fitO (max N endpoints) Bases built ∧
      Descriptors t.data (cursor-payload-16) (lookupSpans X) ∧
      RetainedView built.data t.data (cursor-payload) (lookupSpans X) := by
  intro X fitD fitO payload
  let g := geometry banks afterForest afterExit
  let s := snapshot (oi := oi) (ow := ow) (hi := hi) (hw := hw) outerStart data dataSize
  have nodeWord : N < 2^bits := Nat.lt_of_le_of_lt
    (Nat.le_trans (by omega : N ≤ floor) (by omega : floor ≤ cap)) word
  let top : Word bits := ⟨max N endpoints,Nat.max_lt.mpr ⟨nodeWord,endWord⟩⟩
  obtain ⟨allocator,directory,setup⟩ :=
    beforeWorker_placed (oi := oi) (ow := ow) slots (Nat.lt_trans (by decide : 1 < 5950) wide) prelude
  exact run_iteration (hi := hi) (hw := hw) (oi := oi) (ow := ow) B slots
    (floor := floor) (bases := Bases) (cursor := cursor) (inBase := inBase)
    (dirBase := dirBase) (owner := owner) (entry := entry) (continuation := continuation)
    input raw s banks.forestColumns banks.numbered banks.records banks.decoded top banks.bounds
    ⟨C.wFit,fun v => ⟨rankBound_mono (Nat.le_max_right _ _) (C.baseBound v).1,
      rankBound_mono (Nat.le_max_right _ _) (C.baseBound v).2⟩,banks.bases,banks.sealed,rfl⟩
    g.columns g.maps (Nat.le_trans (by decide : 22 ≤ 33) g.basesAbove)
    g.baseEnd arena word wide g.floorAbove g.mapsAbove g.basesAbove g.depthAbove
    outerInput outerStart loop atEntry room allocator directory setup installed resumePlaced resumeRoom
    available cursorFits inputFits apart argsBelow rowBelowInput rowBelowWork inputSlice workSlice stored
    cursorAt capacityAt wordsAt widthAt ownerAt dirAt inputAt

/-- Resume the lookup caller after a placed exit slice. Its saved row
lives below the slice, and the reload leaves the produced banks intact. -/
theorem reload_after_exit (row : RamOwnerCallEntry.LookupResumeRow outerCap)
    {loop : Program Outer} (input : Input Outer) {start exit : State Outer}
    {work workBase entry : Nat} (width : Word bits)
    (trace : Steps loop input work start exit) (atExit : exit.pc = entry)
    (rowBelow : row.base+6 ≤ workBase)
    (frame : ∀ j < workBase, exit.data[j]? = start.data[j]?)
    (placed : Placed loop entry (RamOwnerCallEntry.lookupReload (ow := ow) row width))
    (room : entry+13 < loop.size)
    (saved : Fin 6 → Nat)
    (stored : ∀ i, atCell start.data (row.base+i.val) (saved i))
    {args : Nat} {m : RamOwnerCallEntry.Metadata}
    (argsBelow : args+11 ≤ workBase) (metadata : MetadataAt start.data args m) :
    ∃ t, Steps loop input (work+13) start t ∧ t.pc = entry+13 ∧ t.data = exit.data ∧
      MetadataAt t.data args m ∧ reg t (RamDataSliceAdapter.liftReg 3) = width ∧
      ∀ i, (reg t (RamDataSliceAdapter.liftReg (RamOwnerCallEntry.lookupResumeReg i))).val =
        saved i := by
  have intact (i : Fin 6) : atCell exit.data (row.base+i.val) (saved i) := by
    have below : row.base+i.val < workBase :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) rowBelow
    exact Occurrence.RamPairTape.cell_eq (frame _ below) (stored i)
  obtain ⟨t,reloaded,pc,data,widthAt,registers⟩ :=
    RamOwnerCallEntry.run_lookupReload row input width placed atExit room saved intact
  have keep (k : Nat) (small : k < 11) {v : Nat} (old : atCell start.data (args+k) v) :
      atCell t.data (args+k) v := by
    apply Occurrence.RamPairTape.cell_eq _ old
    rw [data]
    exact frame _ (by omega)
  exact ⟨t,trace.append reloaded,pc,data,⟨keep 1 (by decide) metadata.vertices,
    keep 3 (by decide) metadata.arcs,keep 4 (by decide) metadata.nodes,
    keep 5 (by decide) metadata.floor,keep 6 (by decide) metadata.bases,
    keep 7 (by decide) metadata.maps,keep 8 (by decide) metadata.top⟩,widthAt,registers⟩

end PaperB.StaticLookup.RamOwnerExitHandoff
