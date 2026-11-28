module

public import PaperB.RamExitFamilyLift
public import PaperB.RamOwnerLookupHandoff

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace PaperB.StaticLookup.RamOwnerExitProducer

open Machine (Word)
open RamProgram RamProgram.FixedROM RamProgram.ExitSummaryBuild
open RamDataSliceAdapter (SliceConfig SliceSim BodyRelocated)
open RamForestProgram.RawBuild
open RamForestProgram.Sweep (slNext)
open RamWeightedSlices (outerLayout)
open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open ExitMap.Retention (RankBound rankBound_mono)
open ExitMap.JumpMapRoute.StoredExit (Region DecodedOccupied)
open ExitMap.SealedPriorBase (BaseView BaseBound)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {rank : Vertex H → Nat} {forest : JumpForest}
variable {entryRank : Fin H.origVertexCount → Nat} {endpoints : Nat} {flat : H.IsFlat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {origin : Array (Word bits)} (sweep : CompletedSweep H rank forest origin)

/-- The forest, numbered rows, exit maps and prior bases read by the lookup
constructor coexist at their actual addresses in one owner workspace. -/
structure Banks
    (C : ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank
      sweep.large sweep.reader entryRank rankArc flat bits endpoints)
    (data : Array (Word bits)) (offset : Nat) where
  forestColumns : ForestColumns H rank C.built.bundle.F data
  numbered : RamCanonicalDrops.NumberedColumns (Occurrence.ActualBuiltBank.numbering C.built) data
  records : Region bits data.size
  recordsStart : records.base.val = offset+sweep.reader.out.tables.next
  depthStart : ∀ v, (records.depthAddr v).val = offset+v.val
  decoded : DecodedOccupied data records C.built.bundle.F C.built.ref C.wFit.tags C.built.live
  bases : BaseView C.built.bases.data.size data.size
  basesStart : bases.start = offset+19*sweep.reader.out.tables.next
  sealed : ExitMap.SealedPriorBase.Placed C.wFit C.built.bases.data
    (fun v => ⟨rankBound_mono (Nat.le_max_right _ _) (C.baseBound v).1,
      rankBound_mono (Nat.le_max_right _ _) (C.baseBound v).2⟩) data bases
  bounds : ∀ v : Occurrence.Site C.built.bundle.F.size,
    RankBound (max sweep.reader.out.tables.next endpoints)
      ((Occurrence.ActualBuiltBank.occurrenceForest C.built).entering v).2

private theorem count_before_ranks (n m : Nat) : slNext < ranksBase n m := by
  unfold slNext ranksBase orderBase stampsBase indegBase csrArenaWords
  omega

/-- Execute the exit-summary ROM above the completed forest. The frame
preserves its rank column, pair numbering and occupied count, so the
lookup builder can use both banks directly without restoring or copying them. -/
theorem run_banks (wide : 100 ≤ 2^bits)
    {subInCap subWorkCap : Nat}
    {hsi : subInCap ≤ 2^bits} {hsw : subWorkCap ≤ 2^bits}
    {staged : Input (RamForestProgram.layout bits subInCap subWorkCap hsi hsw)}
    {subStart : State (RamForestProgram.layout bits subInCap subWorkCap hsi hsw)}
    (input : Input M) {code : Program M} (start : State M)
    (sweep : CompletedSweep H rank forest start.data) (columns : ForestColumns H rank forest start.data)
    (stagedInput : ExitBuildInput staged H sweep.reader entryRank endpoints)
    (flat : H.IsFlat) (rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v)
    (workFits : exitWorkCap H.vertexCount H.arcCount ≤ subWorkCap)
    {inPin workPin : Word bits} {inBase offset atPC : Nat}
    (above : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ offset)
    (cfg : SliceConfig _ M inPin workPin inBase offset staged start.data)
    (zero : Phase.initial subStart = subStart)
    (sim : SliceSim rfl rfl offset atPC start.data subStart start)
    (body : BodyRelocated rfl inPin workPin
      (exitSummaryBuildProgram (hi := hsi) (hw := hsw) wide) code atPC)
    (room : atPC+4*(exitSummaryBuildProgram (hi := hsi) (hw := hsw) wide).size < code.size) :
    ∃ (t : State M) (work : Nat),
      work ≤ 12000*(H.vertexCount+H.arcCount+1)*OracleContract.L H.vertexCount ∧
      Steps code input work start t ∧
      t.pc = atPC+4*(exitSummaryBuildProgram (hi := hsi) (hw := hsw) wide).size ∧
      (∀ j, j < offset ∨ offset+subWorkCap ≤ j → t.data[j]? = start.data[j]?) ∧
      ∃ C : ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank
        sweep.large sweep.reader entryRank rankArc flat bits endpoints,
        Nonempty (Banks sweep C t.data offset) := by
  obtain ⟨t,native,work,workBound,steps,pc,slice,frame,C,nativeFit,nativeWord,sealedFit,
    _,decoded,sealed,maps⟩ :=
    RamExitFamilyLoop.run_exitSub_lifted (hi := hi) (hw := hw) wide input flat
      sweep.increasing sweep.covers rankArc stagedInput workFits zero cfg sim body room
  obtain ⟨forestCols,numbered⟩ := RamQuotientArena.numbering_from_completed sweep C.built columns
  let N := sweep.reader.out.tables.next
  have size : t.data.size = start.data.size := t.data_size.trans start.data_size.symm
  have belowRanks := count_before_ranks H.vertexCount H.arcCount
  have rankEnd : ranksBase H.vertexCount H.arcCount ≤ labelsBase H.vertexCount H.arcCount := by
    unfold labelsBase backSndBase backFstBase jumpBase dictBase candSndBBase candFstBBase
      candSndABase candFstABase predBufBase rowEndBase rowStartBase
    omega
  have preserve (j : Nat) (h : j < labelsBase H.vertexCount H.arcCount+H.vertexCount) :
      t.data[j]? = start.data[j]? := frame j (.inl (Nat.lt_of_lt_of_le h above))
  have count := preserve slNext (by omega)
  have kept := forestCols.keep size count (fun j _ h => preserve j h)
  have numbered := numbered.keep forestCols.occupied preserve
  have countEq : C.built.bundle.F.size = N := C.built.bundle.G.size_eq
  have positive : 0 < N := countEq ▸ forestCols.rootExists
  have nodes : N ≤ H.vertexCount+1 := countEq ▸ forestCols.occupied
  have outputFit : 19*N+6*C.built.bases.data.size ≤ subWorkCap := by
    rw [C.built.bases.size_data]
    unfold exitWorkCap at workFits
    omega
  have fits : offset+19*N+6*C.built.bases.data.size ≤ t.data.size := by
    rw [t.data_size, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left outputFit offset) cfg.dataFit
  have mapsFit : offset+19*N ≤ t.data.size := by omega
  have word : t.data.size ≤ 2^bits := t.data_size.symm ▸ hw
  let records := RamExitBankView.region offset N positive mapsFit word
  let bases : BaseView C.built.bases.data.size t.data.size := ⟨offset+19*N,fits⟩
  refine ⟨t,work,workBound,steps,pc,frame,C,⟨kept,numbered,records,rfl,fun _ => rfl,
    ?_,bases,rfl,?_,?_⟩⟩
  · exact RamExitBankView.decoded_at_offset nativeFit nativeWord positive mapsFit word decoded
      (fun j hj => slice j (by omega))
  · exact RamExitBankView.bases_at_offset C.wFit ⟨19*N,sealedFit⟩ rfl sealed fits
      (fun j hj => slice j (Nat.lt_of_lt_of_le hj outputFit))
  · intro v
    exact rankBound_mono (Nat.le_max_right _ _)
      (RamQuotientArena.occurrence_bounds C.built maps v)


private def subEntry {subInCap subWorkCap : Nat}
    {hsi : subInCap ≤ 2^bits} {hsw : subWorkCap ≤ 2^bits}
    (s : State M) (offset : Nat) (fit : offset+subWorkCap ≤ workCap) :
    State (RamForestProgram.layout bits subInCap subWorkCap hsi hsw) :=
  ⟨s.regs.extract 0 15, s.data.extract offset (offset+subWorkCap), 0,
    by
      have size : s.regs.size = 16 := s.regs_size
      rw [Array.size_extract, size]
      rfl,
    by
      have size : s.data.size = workCap := s.data_size
      rw [Array.size_extract, size, Nat.min_eq_left fit, Nat.add_sub_cancel_left]⟩

private theorem subEntry_sim {subInCap subWorkCap : Nat}
    {hsi : subInCap ≤ 2^bits} {hsw : subWorkCap ≤ 2^bits}
    (s : State M) {offset pc : Nat} (fit : offset+subWorkCap ≤ workCap) (atPC : s.pc = pc) :
    SliceSim (regs := 15) rfl rfl offset pc s.data (subEntry (hsi := hsi) (hsw := hsw) s offset fit) s := by
  refine ⟨by simpa only [subEntry, Nat.mul_zero, Nat.add_zero] using atPC, ?_, ?_, fun _ _ => rfl⟩
  · intro i
    change s.regs[i.val]? = (s.regs.extract 0 15)[i.val]?
    rw [Array.getElem?_extract, s.regs_size]
    change _ = if i.val < 15 then s.regs[0+i.val]? else none
    rw [ite_eq_left i.isLt, Nat.zero_add]
  · intro j within
    change s.data[offset+j]? = (s.data.extract offset (offset+subWorkCap))[j]?
    have size : s.data.size = workCap := s.data_size
    rw [Array.getElem?_extract, size, Nat.min_eq_left fit, Nat.add_sub_cancel_left,
      ite_eq_left within]

private theorem back_columns_below_labels (n m : Nat) :
    ranksBase n m ≤ backFstBase n m := by
  unfold backFstBase jumpBase dictBase candSndBBase candFstBBase candSndABase candFstABase
    predBufBase rowEndBase rowStartBase
  omega

private def keepSweep (sweep : CompletedSweep H rank forest origin)
    (size : forest.size ≤ H.vertexCount+1) {data : Array (Word bits)}
    (frame : ∀ j, ranksBase H.vertexCount H.arcCount ≤ j →
      j < labelsBase H.vertexCount H.arcCount+H.vertexCount → data[j]? = origin[j]?) :
    CompletedSweep H rank forest data where
  rows := sweep.rows
  order := sweep.order
  orderSize := sweep.orderSize
  large := sweep.large
  reader := sweep.reader
  increasing := sweep.increasing
  covers := sweep.covers
  ground := sweep.ground
  back a := by
    have rankFloor := back_columns_below_labels H.vertexCount H.arcCount
    have value := a.isLt
    obtain ⟨left,right⟩ := sweep.back a
    unfold labelsBase backSndBase at frame
    exact ⟨by rw [frame _ (by omega) (by omega)]; exact left,
      by rw [frame _ (by unfold backSndBase; omega) (by unfold backSndBase; omega)]; exact right⟩

/-- Read the live count from the staged input header and run the exit ROM
on the same workspace. The original forest numbering, staged input and
pointer cells survive the two-instruction restore, and the following
slice execution uses that restored state. -/
theorem run_from_packed (wide : 100 ≤ 2^bits)
    {subInCap subWorkCap : Nat}
    {hsi : subInCap ≤ 2^bits} {hsw : subWorkCap ≤ 2^bits}
    {staged : Input (RamForestProgram.layout bits subInCap subWorkCap hsi hsw)}
    (input : Input M) {code : Program M} (start : State M)
    (sweep : CompletedSweep H rank forest origin) (columns : ForestColumns H rank forest origin)
    (stagedInput : ExitBuildInput staged H sweep.reader entryRank endpoints)
    (flat : H.IsFlat) (rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v)
    (workFits : exitWorkCap H.vertexCount H.arcCount ≤ subWorkCap)
    (src dst tmp : Fin 16) (distinct : dst ≠ tmp)
    {inPin workPin : Word bits} {inBase offset entry : Nat}
    (placed : Placed code entry [.loadData tmp src, .storeData dst tmp])
    (atEntry : start.pc = entry)
    (srcAt : (reg start src).val = inBase+2) (dstAt : (reg start dst).val = slNext)
    (above : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ offset)
    (inputAbove : slNext < inBase)
    (inputPin : inPin.val ≠ slNext) (workspacePin : workPin.val ≠ slNext)
    (sameSize : start.data.size = origin.size)
    (source : ∀ j, ranksBase H.vertexCount H.arcCount ≤ j →
      j < labelsBase H.vertexCount H.arcCount+H.vertexCount → start.data[j]? = origin[j]?)
    (cfg : SliceConfig _ M inPin workPin inBase offset staged start.data)
    (body : BodyRelocated rfl inPin workPin
      (exitSummaryBuildProgram (hi := hsi) (hw := hsw) wide) code (entry+2))
    (room : entry+2+4*(exitSummaryBuildProgram (hi := hsi) (hw := hsw) wide).size < code.size) :
    ∃ (t : State M) (work : Nat),
      work ≤ 12000*(H.vertexCount+H.arcCount+1)*OracleContract.L H.vertexCount+2 ∧
      Steps code input work start t ∧
      t.pc = entry+2+4*(exitSummaryBuildProgram (hi := hsi) (hw := hsw) wide).size ∧
      (∀ j, j ≠ slNext → (j < offset ∨ offset+subWorkCap ≤ j) →
        t.data[j]? = start.data[j]?) ∧
      ∃ C : ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank
        sweep.large sweep.reader entryRank rankArc flat bits endpoints,
        Nonempty (Banks sweep C t.data offset) := by
  have headerFit : 2 < subInCap := by have := stagedInput.cap_ge; omega
  have header : (start.data[inBase+2]?).map Fin.val = some sweep.reader.out.tables.next := by
    rw [cfg.inSlice_eq 2 headerFit]
    exact stagedInput.hdr_NH
  have restoreRoom : entry+2 < code.size := by omega
  obtain ⟨middle,restore,pc,frame,_,_,forestCols⟩ :=
    RamForestHandoff.restoreCount_steps (input := input) sweep columns src dst tmp distinct
      placed atEntry restoreRoom srcAt dstAt header sameSize source
  have rankFloor := count_before_ranks H.vertexCount H.arcCount
  have retained (j : Nat) (lo : ranksBase H.vertexCount H.arcCount ≤ j)
      (hi : j < labelsBase H.vertexCount H.arcCount+H.vertexCount) :
      middle.data[j]? = origin[j]? :=
    (frame j (Nat.ne_of_gt (Nat.lt_of_lt_of_le rankFloor lo))).trans (source j lo hi)
  let shifted := keepSweep (inputCap := inputCap) (workCap := workCap) sweep columns.occupied retained
  have config : SliceConfig _ M inPin workPin inBase offset staged middle.data :=
    { cfg with
      inPtr_at := (frame _ inputPin).trans cfg.inPtr_at
      dataPtr_at := (frame _ workspacePin).trans cfg.dataPtr_at
      inSlice_eq := fun j hj => (frame _ (by omega)).trans (cfg.inSlice_eq j hj) }
  let localStart := subEntry (hsi := hsi) (hsw := hsw) middle offset cfg.dataFit
  have simulated : SliceSim (regs := 15) rfl rfl offset (entry+2) middle.data localStart middle :=
    subEntry_sim (hsi := hsi) (hsw := hsw) middle cfg.dataFit pc
  obtain ⟨t,work,workBound,steps,exit,keeps,C,⟨banks⟩⟩ :=
    run_banks (inputCap := inputCap) (workCap := workCap) (hi := hi) (hw := hw)
      (subStart := localStart) wide input middle shifted forestCols stagedInput flat rankArc
      workFits above config rfl simulated body room
  exact ⟨t,2+work,by omega,restore.append steps,exit,
    fun j notCount outside => (keeps j outside).trans (frame j notCount),C,
    ⟨banks.forestColumns,banks.numbered,banks.records,banks.recordsStart,banks.depthStart,
      banks.decoded,banks.bases,banks.basesStart,banks.sealed,banks.bounds⟩⟩

end PaperB.StaticLookup.RamOwnerExitProducer
