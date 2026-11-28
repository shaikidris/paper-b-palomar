module

public import PaperB.RamOwnerCallEntry

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PaperB.StaticLookup.RamOwnerIteration

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords)
open RamLadder (atCell)
open RamOwnerCallEntry (Slots MetadataAt setup resumeBlock)
open RamOwnerReturn (Installed suffixBlock directoryBlock)
open RamOwnerRetention (lookupSpans Descriptors RetainedView)
open LabelledQuotient
open ExitActualContract
open ForestHead (Vertex)
open ExitMap.Retention (Width RankBound)
open ExitMap.JumpMapRoute.StoredExit (Region DecodedOccupied)
open ExitMap.SealedPriorBase (BaseBound BaseView)
open RamForestProgram.RawBuild
open RamQuotientArena (fromFloor extraWords)

variable {bits inputCap cap outerIn outerCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : cap ≤ 2^bits}
variable {oi : outerIn ≤ 2^bits} {ow : outerCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap cap hi hw
private abbrev callerLayout (oi : outerIn ≤ 2^bits) (ow : outerCap ≤ 2^bits) : Layout bits :=
  ⟨17,outerIn,outerCap,oi,ow⟩
local notation "Outer" => callerLayout oi ow

/-- The fixed thirty-five instructions before the owner worker.
All addresses that depend on the owner are supplied in registers or
read from the caller row. -/
def beforeWorker (slots : Slots bits outerCap) (wide : 1 < 2^bits) : List (Instr bits 17) :=
  (suffixBlock ++ directoryBlock wide) ++ setup (ow := ow) slots

theorem beforeWorker_placed (slots : Slots bits outerCap) (wide : 1 < 2^bits)
    {loop : Program Outer} {entry : Nat}
    (all : Placed loop entry (beforeWorker (ow := ow) slots wide)) :
    Placed loop entry suffixBlock ∧
    Placed loop (entry+5) (directoryBlock wide) ∧
    Placed loop (entry+13) (setup (ow := ow) slots) := by
  have pair : Placed loop entry (suffixBlock ++ directoryBlock wide) :=
    RamProgram.ExitSummaryBuild.Placed_append_left all
  exact ⟨RamProgram.ExitSummaryBuild.Placed_append_left pair,
    RamProgram.ExitSummaryBuild.Placed_append_right pair,
    RamProgram.ExitSummaryBuild.Placed_append_right all⟩

private theorem budget {work limit : Nat} (bound : work ≤ limit+22) :
    5+8+work+4 ≤ limit+39 := by omega

private theorem metadata_preserved {a b : Array (Word bits)} {args : Nat}
    {m : RamOwnerCallEntry.Metadata} (old : MetadataAt a args m)
    (frame : ∀ j, args ≤ j → j < args+11 → b[j]? = a[j]?) :
    MetadataAt b args m := by
  have cell (k : Nat) (h : k < 11) {v : Nat} (stored : atCell a (args+k) v) :
      atCell b (args+k) v := Occurrence.RamPairTape.cell_eq (frame _ (by omega) (by omega)) stored
  exact ⟨cell 1 (by decide) old.vertices,cell 3 (by decide) old.arcs,cell 4 (by decide) old.nodes,
    cell 5 (by decide) old.floor,cell 6 (by decide) old.bases,cell 7 (by decide) old.maps,
    cell 8 (by decide) old.top⟩

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : PaperB.ForestDictionary.Rows H} {data : Array (Vertex H)}
variable {size_data : data.size = H.vertexCount} {rank : Vertex H → Nat}
variable {large : 3 ≤ H.vertexCount}
variable {r : PaperB.OrderedReaderResult p data size_data rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}
variable (B : ActualBuiltBank H p data size_data rank large r entryRank rankArc flat bits endpoints)

local notation "F" => B.bundle.F
local notation "D" => Occurrence.ActualBuiltBank.numbering B
local notation "O" => Occurrence.ActualBuiltBank.occurrenceForest B
private def payloadFor (graph : LabelledQuotient) (tree : JumpForest) : Nat :=
  extraWords tree.size+8*graph.vertexCount+5*tree.size+19

private theorem fitsBeforePayload {start words cap : Nat}
    (room : start+16+words ≤ cap) : start ≤ cap := by omega

private theorem destinationBound {dst x y z cap : Nat}
    (fit : dst+(x+y+z+19) = cap) : dst+x+y+z+19 ≤ cap := by omega

attribute [local irreducible] RamOwnerBuildRetain.program RamOwnerReturn.Installed

/-- One large-owner iteration allocates space, publishes its directory
row, calls the constructor and serializer, and restores the caller's
cursor and owner ID. Its preexisting graph, forest and exit banks are
the inputs of this iteration. -/
theorem run_iteration (slots : Slots bits outerCap)
    {floor bases cursor inBase dirBase owner entry continuation : Nat}
    (input : Input M) (raw : RawQuotientInput (RamQuotientSources.smallInput input) H)
    (s : State M) (forest : ForestColumns H rank (F) s.data)
    (number : RamCanonicalDrops.NumberedColumns (D) s.data)
    (R : Region bits s.data.size) (decoded : DecodedOccupied s.data R (F) B.ref B.wFit.tags B.live)
    (top : Word bits) (bounds : ∀ v : Occurrence.Site (F).size, RankBound top.val ((O).entering v).2)
    (baseRows : ∃ (width : Width bits top.val) (bound : BaseBound top.val B.bases.data)
      (view : BaseView B.bases.data.size s.data.size),
      ExitMap.SealedPriorBase.Placed width B.bases.data bound s.data view ∧ view.start = bases)
    (columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : R.base.val+18*(F).size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (arena : floor+extraWords (F).size+16+(payloadFor H (F)) ≤ cap)
    (word : cap < 2^bits) (wide : 5950 < 2^bits) (tableBelow : 33 ≤ floor)
    (mapsAbove : 33 ≤ R.base.val) (basesAbove : 33 ≤ bases)
    (depthAbove : ∀ v, 33 ≤ (R.depthAddr v).val)
    (outerInput : Input Outer) (outerStart : State Outer) (loop : Program Outer)
    (atEntry : outerStart.pc = entry) (room : entry+35 < loop.size)
    (allocatePlaced : Placed loop entry suffixBlock)
    (directoryPlaced : Placed loop (entry+5) (directoryBlock (Nat.lt_trans (by decide : 1 < 5950) wide)))
    (setupPlaced : Placed loop (entry+13) (setup (ow := ow) slots))
    (installed : Installed (L := Outer)
      (RamOwnerBuildRetain.program (hi := hi) (hw := hw) (oi := oi) (ow := ow)
      slots.inputPin slots.workPin wide (argBase := slots.args) (slots.argFits ow)) loop (entry+35) continuation)
    (resumePlaced : Placed loop continuation (resumeBlock (ow := ow) slots))
    (resumeRoom : continuation+4 < loop.size)
    (available : cap ≤ cursor) (cursorFits : cursor ≤ outerCap)
    (inputFits : inBase+inputCap ≤ outerCap)
    (apart : inBase+inputCap ≤ cursor-cap ∨ cursor ≤ inBase)
    (argsBelow : slots.args+11 ≤ dirBase+2*owner)
    (rowBelowInput : dirBase+2*owner+2 ≤ inBase)
    (rowBelowWork : dirBase+2*owner+2 ≤ cursor-cap)
    (inputSlice : ∀ j < inputCap, outerStart.data[inBase+j]? = input.words[j]?)
    (workSlice : ∀ j < cap, outerStart.data[cursor-cap+j]? = s.data[j]?)
    (stored : MetadataAt outerStart.data slots.args
      ⟨H.vertexCount,H.arcCount,(F).size,floor,bases,R.base.val,top.val⟩)
    (cursorAt : (reg outerStart 0).val = cursor) (capacityAt : (reg outerStart 1).val = cap)
    (wordsAt : (reg outerStart 2).val = (payloadFor H (F))) (widthAt : (reg outerStart 3).val = 16)
    (ownerAt : (reg outerStart 9).val = owner) (dirAt : (reg outerStart 10).val = dirBase)
    (inputAt : (reg outerStart 13).val = inBase) :
    let X := fromFloor H (F) floor bases R.base.val large (D).positive forest.occupied
      columns maps baseLo baseHi (fitsBeforePayload (words := payloadFor H (F)) arena) word
    let fitD : sliceWords (F).size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) word
    let fitO : sliceWords (4*(F).size+1) < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) word
    ∃ (t : State Outer) (built : State M) (work : Nat),
      (payloadFor H (F)) ≤ 43950*H.vertexCount ∧
      work ≤ 4*(59+44401821*(H.vertexCount*OracleContract.L H.vertexCount)) + 17 + 4*(6*(payloadFor H (F))+178)+39 ∧
      Steps loop outerInput work outerStart t ∧ t.pc = continuation+4 ∧
      (reg t 7).val = cursor-(payloadFor H (F))-16 ∧ (reg t 9).val = owner ∧
      (∀ j, j ≠ slots.inputPin.val → j ≠ slots.workPin.val →
        (j < slots.args ∨ slots.args+11 ≤ j) →
        (j < dirBase+2*owner ∨ dirBase+2*owner+2 ≤ j) →
        (j < cursor-cap ∨ cursor ≤ j) → t.data[j]? = outerStart.data[j]?) ∧
      (∀ j, cursor ≤ j → t.data[j]? = outerStart.data[j]?) ∧
      atCell t.data (dirBase+2*owner) (cursor-(payloadFor H (F))-16) ∧
      atCell t.data (dirBase+2*owner+1) (cursor-(payloadFor H (F))) ∧
      RamQuotientResident.Prepared B X.C X.A X.L X.K
        (Nat.lt_trans (by decide : 16 < 5950) wide) fitD fitO top.val bases built ∧
      Descriptors t.data (cursor-(payloadFor H (F))-16) (lookupSpans X) ∧
      RetainedView built.data t.data (cursor-(payloadFor H (F))) (lookupSpans X) := by
  intro X fitD fitO
  let workspace := cursor-cap
  let dst := cap-(payloadFor H (F))
  let table := dst-16
  let next := cursor-(payloadFor H (F))-16
  let row := dirBase+2*owner
  have fits : floor+extraWords (F).size+payloadFor H (F)+16 ≤ cap := by omega
  obtain ⟨endWorkspace,arenaTable,endTable,endDst,tableAbsolute⟩ :=
    RamOwnerReturn.suffix_geometry fits available
  have tableAtAbsolute : workspace+table = cursor-payloadFor H (F)-16 := tableAbsolute
  have dstAtAbsolute : workspace+dst = cursor-(payloadFor H (F)) := by dsimp only [workspace,dst]; omega
  have workspaceRoom : workspace+cap ≤ outerCap := Nat.le_trans (Nat.le_of_eq endWorkspace) cursorFits
  have rowRoom : row+2 ≤ outerCap :=
    Nat.le_trans rowBelowWork (Nat.le_trans (Nat.le_add_right _ _) workspaceRoom)
  have positive : 0 < payloadFor H (F) := by unfold payloadFor; omega
  have topTable : workspace+table < 2^bits := by rw [tableAtAbsolute]; omega
  have topDst : workspace+dst < 2^bits := by rw [dstAtAbsolute]; omega
  obtain ⟨a,allocate,pcA,memA,workAt,atDst,atTable,atNext,keepA⟩ :=
    RamOwnerReturn.run_suffixBlock outerInput allocatePlaced atEntry (by omega) fits available
      cursorAt capacityAt wordsAt widthAt
  have ownerA : (reg a 9).val = owner := (congrArg Fin.val (keepA 9 (.inr (by decide)))).trans ownerAt
  have dirA : (reg a 10).val = dirBase := (congrArg Fin.val (keepA 10 (.inr (by decide)))).trans dirAt
  have inputA : (reg a 13).val = inBase := (congrArg Fin.val (keepA 13 (.inr (by decide)))).trans inputAt
  obtain ⟨b,publish,pcB,entryTable,entryDst,frameB,keepB⟩ :=
    RamOwnerReturn.run_directoryBlock _ outerInput directoryPlaced pcA (by omega)
      rowRoom topTable topDst workAt atDst atTable ownerA dirA
  have saved (j : Nat) (before : j < row ∨ row+2 ≤ j) : b.data[j]? = outerStart.data[j]? := by
    rw [frameB j (by omega) (by omega),memA]
  have inputB : (reg b 13).val = inBase := by
    rw [keepB 13 (by change (13 : Fin 17) ≠ 8; decide) (by change (13 : Fin 17) ≠ 11; decide)
      (by change (13 : Fin 17) ≠ 12; decide),inputA]
  have workB : (reg b 4).val = workspace := by
    rw [keepB 4 (by change (4 : Fin 17) ≠ 8; decide) (by change (4 : Fin 17) ≠ 11; decide)
      (by change (4 : Fin 17) ≠ 12; decide),workAt]
  have tableB : (reg b 6).val = table := by
    rw [keepB 6 (by change (6 : Fin 17) ≠ 8; decide) (by change (6 : Fin 17) ≠ 11; decide)
      (by change (6 : Fin 17) ≠ 12; decide),atTable]
  have dstB : (reg b 5).val = dst := by
    rw [keepB 5 (by change (5 : Fin 17) ≠ 8; decide) (by change (5 : Fin 17) ≠ 11; decide)
      (by change (5 : Fin 17) ≠ 12; decide),atDst]
  have nextB : (reg b 7).val = next := by
    rw [keepB 7 (by change (7 : Fin 17) ≠ 8; decide) (by change (7 : Fin 17) ≠ 11; decide)
      (by change (7 : Fin 17) ≠ 12; decide),atNext]
  have ownerB : (reg b 9).val = owner := by
    rw [keepB 9 (by change (9 : Fin 17) ≠ 8; decide) (by change (9 : Fin 17) ≠ 11; decide)
      (by change (9 : Fin 17) ≠ 12; decide),ownerA]
  have storedB := metadata_preserved stored (fun j _ high => saved j (.inl (by omega)))
  have inputBWords (j : Nat) (inside : j < inputCap) :
      b.data[inBase+j]? = input.words[j]? :=
    (saved _ (.inr (by omega))).trans (inputSlice j inside)
  have localBWords (j : Nat) (inside : j < cap) :
      b.data[workspace+j]? = s.data[j]? :=
    (saved _ (.inr (by omega))).trans (workSlice j inside)
  have destination : dst+extraWords (F).size+8*H.vertexCount+5*(F).size+19 ≤ cap := by
    exact destinationBound (dst := dst) (x := extraWords (F).size)
      (y := 8*H.vertexCount) (z := 5*(F).size) endDst
  have disjoint : inBase+inputCap ≤ workspace ∨ workspace+cap ≤ inBase := by
    rw [endWorkspace]
    exact apart
  have implementation : Installed (L := Outer)
      (RamOwnerBuildRetain.program (hi := hi) (hw := hw) (oi := oi) (ow := ow)
        slots.inputPin slots.workPin wide (argBase := slots.args) (slots.argFits ow))
      loop (entry+13+22) continuation :=
    (Nat.add_assoc entry 13 22).symm ▸ installed
  obtain ⟨c,built,work,linear,bounded,callTrace,atResume,callFrame,savedCursor,savedOwner,ready,desc,view⟩ :=
    RamOwnerCallEntry.run_call (hi := hi) (hw := hw) (oi := oi) (ow := ow) B slots
      (floor := floor) (bases := bases) (table := table) (dst := dst)
      input raw s forest number R decoded top bounds baseRows columns maps baseLo baseHi
      arenaTable (Nat.le_of_eq endTable) destination word wide tableBelow mapsAbove basesAbove depthAbove
      outerInput b (inBase := inBase) (workBase := workspace) (cursor := next) (owner := owner)
      (loop := loop) (entry := entry+13) (continuation := continuation)
      setupPlaced (by omega) (by omega) inputFits workspaceRoom disjoint
      (by omega) (by omega) inputBWords localBWords storedB inputB workB tableB dstB nextB ownerB implementation
  obtain ⟨t,resumeTrace,finalPC,memT,cursorT,ownerT⟩ :=
    RamOwnerCallEntry.run_resume slots outerInput resumePlaced atResume resumeRoom savedCursor savedOwner
  rw [RamOwnerRetention.lookupSpans_words] at linear bounded
  have workBound : work ≤ 4*(59+44401821*(H.vertexCount*OracleContract.L H.vertexCount)) +
      17+4*(6*(payloadFor H (F))+178)+22 := bounded
  have steps := ((allocate.append publish).append callTrace).append resumeTrace
  have stable (j : Nat) (rowAfter : slots.args+11 ≤ j)
      (outside : j < workspace ∨ cursor ≤ j) : t.data[j]? = b.data[j]? := by
    have startAfter : slots.args ≤ j := Nat.le_trans (Nat.le_add_right _ _) rowAfter
    rw [memT]
    exact callFrame j
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans slots.pins slots.before) startAfter))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le slots.before startAfter))
      (.inr rowAfter) (by rw [endWorkspace]; exact outside)
  refine ⟨t,built,_,?_,budget workBound,steps,finalPC,cursorT,ownerT,?_,?_,?_,?_,ready,?_,?_⟩
  · exact linear
  · intro j inputPin workPin outsideArgs outsideRow outsideWork
    rw [memT]
    exact (callFrame j inputPin workPin outsideArgs (by rw [endWorkspace]; exact outsideWork)).trans
      (saved j outsideRow)
  · intro j beyond
    have rowBefore := Nat.le_trans rowBelowWork (Nat.le_trans (Nat.sub_le cursor cap) beyond)
    have argsBefore := Nat.le_trans argsBelow (Nat.le_trans (Nat.le_add_right row 2) rowBefore)
    exact (stable j argsBefore (.inr beyond)).trans (saved j (.inr rowBefore))
  · rw [← tableAtAbsolute]
    have rowRoom := Nat.lt_of_lt_of_le (Nat.lt_succ_self row)
      (Nat.le_trans (Nat.le_succ (row+1)) rowBelowWork)
    exact Occurrence.RamPairTape.cell_eq (stable row argsBelow (.inl rowRoom)) entryTable
  · rw [← dstAtAbsolute]
    have rowRoom := Nat.lt_of_lt_of_le (Nat.lt_succ_self (row+1)) rowBelowWork
    exact Occurrence.RamPairTape.cell_eq
      (stable (row+1) (Nat.le_trans argsBelow (Nat.le_succ row)) (.inl rowRoom)) entryDst
  · rw [← tableAtAbsolute,memT]
    exact desc
  · rw [← dstAtAbsolute,memT]
    exact view

end PaperB.StaticLookup.RamOwnerIteration
