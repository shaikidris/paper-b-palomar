module

public import PaperB.RamOwnerLookupFront
public import PaperB.RamExitBankView

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace PaperB.StaticLookup.RamOwnerLookupComplete

open RamQuotientArena (Layout fromFloor extraWords safe_before_directories spans_safe)
open RamQuotientResident (Packed packedSpans spans safeAddress Prepared)
open LabelledQuotient
open RamForestProgram.RawBuild
open RamWeightedSlices (sliceWords)
open Machine (Word)
open RamOwnerLookupPlacement (TableAt occurrence dropWindow lowerWindow upperWindow)

variable {bits cap : Nat}
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open ExitActualContract
open ExitMap.Retention (Width RankBound)
open ExitMap.SealedPriorBase (BaseBound BaseView)
open ExitMap.JumpMapRoute.StoredExit (Region DecodedOccupied)
open ForestHead (Vertex)

variable {inputCap : Nat} {hi : inputCap ≤ 2^bits} {hw : cap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap cap hi hw

/-- Link the runtime source phase to the resident tree constructors. -/
def build {A : RamQuotientWindows.Addresses bits} {D : RamQuotientDirectory.Pointers bits}
    (ports : RamQuotientHeader.Ports A D) (n : Nat) (wide : 2500 < 2^bits)
    (fitD : sliceWords n < 2^bits) (fitO : sliceWords (4*n+1) < 2^bits)
    (fitT : RamPairTreeBuild.arenaWords n ≤ 2^bits) : Program M :=
  let front := RamOwnerLookupFront.build (hi := hi) (hw := hw) wide
  join front.code (RamQuotientHeader.linkedBuild ports n wide fitD fitO fitT) front.haltPC front.haltFits

/-- All owner sizes run the same instructions. Instantiate the
constructor at a zero-sized witness to fix the code; the input
registers carry the real, positive quotient size at execution. -/
def uniformBuild {A : RamQuotientWindows.Addresses bits} {D : RamQuotientDirectory.Pointers bits}
    (ports : RamQuotientHeader.Ports A D) (wide : 2500 < 2^bits) : Program M :=
  build (hi := hi) (hw := hw) ports 0 wide (by unfold sliceWords; omega) (by exact wide)
    (by exact Nat.zero_le _)

theorem build_eq_uniform {A : RamQuotientWindows.Addresses bits} {D : RamQuotientDirectory.Pointers bits}
    (ports : RamQuotientHeader.Ports A D) (n : Nat) (wide : 2500 < 2^bits)
    (fitD : sliceWords n < 2^bits) (fitO : sliceWords (4*n+1) < 2^bits)
    (fitT : RamPairTreeBuild.arenaWords n ≤ 2^bits) :
    build (hi := hi) (hw := hw) ports n wide fitD fitO fitT = uniformBuild (hi := hi) (hw := hw) ports wide := by
  have windows := RamQuotientWindows.build_capacity (hi := hi) (hw := hw) (v := 0)
    (by omega : 21 < 2^bits) fitD fitO fitT
    (by unfold sliceWords; omega) wide (Nat.zero_le _) A
  simp only [uniformBuild, build, RamQuotientHeader.linkedBuild, RamQuotientDirectory.build,
    join, windows]

/-- The owner-local constructor uses only this fixed machine program. -/
def runtimeBuild (wide : 2500 < 2^bits) : Program M :=
  uniformBuild (hi := hi) (hw := hw) (RamQuotientArena.headerPorts (by omega)) wide

variable {H : LabelledQuotient} {floor bases : Nat}
variable [DecidableEq (CutPair H)]
variable {p : ForestDictionary.Rows H} {data : Array (Vertex H)} {size_data : data.size = H.vertexCount}
variable {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
variable {r : OrderedReaderResult p data size_data rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}
variable (B : ActualBuiltBank H p data size_data rank large r entryRank rankArc flat bits endpoints)

local notation "Tree" => B.bundle.F
local notation "Num" => Occurrence.ActualBuiltBank.numbering B
local notation "OccTree" => Occurrence.ActualBuiltBank.occurrenceForest B

/-- Build the resident lookup from an owner parameter table and the actual
output of the forest sweep, using the runtime source stage. -/
theorem run_fromRuntimeTable
    (input : Input M) (raw : RawQuotientInput (RamQuotientSources.smallInput input) H)
    (s : State M) (forest : ForestColumns H rank (Tree) s.data)
    (number : RamCanonicalDrops.NumberedColumns (Num) s.data)
    (R : Region bits s.data.size) (decoded : DecodedOccupied s.data R (Tree) B.ref B.wFit.tags B.live)
    (top : Word bits)
    (bounds : ∀ v : Occurrence.Site (Tree).size, RankBound top.val ((OccTree).entering v).2)
    (baseRows : ∃ (width : Width bits top.val) (bound : BaseBound top.val B.bases.data)
      (view : BaseView B.bases.data.size s.data.size),
      ExitMap.SealedPriorBase.Placed width B.bases.data bound s.data view ∧ view.start = bases)
    (columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : R.base.val+18*(Tree).size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (capacity : floor+extraWords (Tree).size ≤ cap) (word : cap < 2^bits)
    (wide : 2500 < 2^bits) (tableBelow : 33 ≤ floor)
    (table : TableAt s.data (Tree).size floor R.base.val bases top.val) :
    let X := fromFloor H (Tree) floor bases R.base.val large (Num).positive forest.occupied
      columns maps baseLo baseHi capacity word
    let fitD : sliceWords (Tree).size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) word
    let fitO : sliceWords (4*(Tree).size+1) < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) word
    let code := runtimeBuild (hi := hi) (hw := hw) wide
    ∃ t work states, work ≤ 44401821*(H.vertexCount*OracleContract.L H.vertexCount) ∧
      run code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = inputCap+cap+16 ∧
      extraWords (Tree).size ≤ 43911*H.vertexCount ∧
      Prepared B X.C X.A X.L X.K (Nat.lt_trans (by decide : 16 < 2500) wide) fitD fitO top.val bases t := by
  intro X fitD fitO code
  let fitT : RamPairTreeBuild.arenaWords (Tree).size ≤ 2^bits :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) X.C.ordinary.fits) hw

  rw [show code = build X.ports (Tree).size wide fitD fitO fitT by
    change uniformBuild (hi := hi) (hw := hw) X.ports wide = _
    exact (build_eq_uniform X.ports (Tree).size wide fitD fitO fitT).symm]
  have headerSafe (j : Nat) (h : 22 ≤ j) : j ∉ X.ports.addresses := by
    intro hz
    have small := (X.headersLow j hz).2
    omega
  have sourceMem (a : Nat × Nat) (h : a ∈ packedSpans B X.L X.K bases) :
      a ∈ [(X.L.recognition.ranks,H.vertexCount),(X.L.recognition.labels,H.vertexCount),
        (X.K.records,3*(Tree).size),(X.K.left,(Tree).size),(X.K.right,(Tree).size),(X.K.descriptor,4),(X.K.rows,5*(Tree).size),
        (bases,6*H.vertexCount),(X.S.occurrence,16*(Tree).size+4)] := by
    exact List.mem_append_left [(X.S.occurrence,16*(Tree).size+4)]
      (by simpa only [packedSpans,B.bases.size_data] using h)
  have countSafe : safeAddress B X.C X.A X.L.read.drops.directory X.L.read.reads.directory X.A.args.val :=
    safe_before_directories B X (by rw [X.countAt]; exact Nat.le_refl _) X.countSafe
  obtain ⟨start, frontWork, _, frontBound, frontRun, _, _, lab, keys, dir, drops,
    occ, args, values, frame⟩ :=
    RamOwnerLookupFront.run_build B wide input raw s forest number R decoded X.occurrence
      rfl rfl table tableBelow columns word X.C X.S ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  have baseReady : ∃ (width : Width bits top.val) (bound : BaseBound top.val B.bases.data)
      (view : BaseView B.bases.data.size start.data.size),
      ExitMap.SealedPriorBase.Placed width B.bases.data bound start.data view ∧
      view.start = bases ∧ view.start+6*B.bases.data.size ≤ X.L.read.reads.board.base.val := by
    obtain ⟨width,bound,old,oldAt,base⟩ := baseRows
    have sizes : start.data.size = s.data.size := start.data_size.trans s.data_size.symm
    let view : BaseView B.bases.data.size start.data.size :=
      ⟨old.start,by rw [sizes]; exact old.fits⟩
    refine ⟨width,bound,view,?_,base,by change old.start+6*B.bases.data.size ≤ _; rw [base,B.bases.size_data]; exact X.baseRoom⟩
    intro j
    have oldFit : old.start+j.val < s.data.size := by have := old.fits; have := j.isLt; omega
    have newFit : old.start+j.val < start.data.size := by rw [sizes]; exact oldFit
    have same : start.data[old.start+j.val]? = s.data[old.start+j.val]? := by
      rw [base]
      have within : j.val < 6*H.vertexCount :=
        Nat.lt_of_lt_of_le j.isLt (Nat.mul_le_mul_left 6 (Nat.le_of_eq B.bases.size_data))
      obtain ⟨left,right⟩ := X.baseKept j.val within
      rw [X.dropAt] at left
      exact frame _ left right
    rw [Array.getElem?_eq_getElem newFit,Array.getElem?_eq_getElem oldFit] at same
    exact (Option.some.inj same).trans (oldAt j)
  have packed : Packed B X.L X.K top.val bases start :=
    ⟨X.beforeRecog,X.beforeRead,X.ranks.symm ▸ X.labels.symm ▸ lab,keys,dir,drops,baseReady⟩
  have ready : RamQuotientHeader.Values
      ⟨X.K.left,X.L.read.drops.records,X.L.read.drops.directory,X.L.read.reads.directory,top.val,bases⟩
      X.K.right X.L.recognition.search.board.scratch.base start := by
    refine ⟨values.first,values.second,values.drop,values.occurrence,values.bases,?_⟩
    have scratchAt : X.L.recognition.search.board.scratch.base =
        RamOwnerLookupPlacement.scratch floor (Tree).size := by
      change floor+4+5*(Tree).size+4+16*(Tree).size+9+9+
        RamWeightedSlices.totalWords (Tree).size+RamPairTreeBuild.arenaWords (Tree).size+8 = _
      unfold RamOwnerLookupPlacement.scratch upperWindow lowerWindow dropWindow
        RamOwnerLookupPlacement.occurrenceDirectory RamOwnerLookupPlacement.dropDirectory occurrence
        RamWeightedSlices.totalWords
      omega
    rw [scratchAt]
    exact values.scratchPtr
  obtain ⟨_,tailWork,_,tailBound,tailRun,_,_,prepared⟩ :=
    RamQuotientHeader.run_linkedBuild B X.ports X.C X.L X.K X.layout X.S X.locations X.portLocations
      wide word fitD fitO input start bounds args ready X.headerRoom X.distinct packed
      (X.occurrenceAt.symm ▸ occ)
      (fun a member k _ => headerSafe _ (by have h := X.starts _ (sourceMem _ member); omega))
      (fun j _ => headerSafe _ (by
        have h := X.starts (X.S.occurrence,16*(Tree).size+4) (by simp)
        change 22 ≤ X.S.occurrence at h
        omega))
      X.rawSeparate X.dirLocation (fun a member j fit => spans_safe B X member fit) countSafe
  let tail := RamQuotientHeader.linkedBuild (hi := hi) (hw := hw) X.ports (Tree).size wide fitD fitO fitT
  have tailNonempty : 0 < tail.size := by
    unfold tail RamQuotientHeader.linkedBuild join
    rw [Array.size_append,Array.size_set,Array.size_map]
    have := (RamQuotientHeader.prepare (hi := hi) (hw := hw) X.ports wide).haltFits
    omega
  obtain ⟨t,states,_,last,ran,trace,peak⟩ :=
    run_linked_pair (RamOwnerLookupFront.build wide) tail tailNonempty frontRun tailRun
  have bounded : frontWork+tailWork ≤ 11100200*((Tree).size*OracleContract.L (Tree).size)+426*(Tree).size+169 := by omega
  have ⟨space,work⟩ := RamQuotientComplete.budget B X.C
  have fits : extraWords (Tree).size ≤ 43911*H.vertexCount := by
    unfold extraWords
    unfold RamQuotientComplete.addedWords RamQuotientWindows.Windows.words at space
    omega
  have peakEq : tracePeakWords input states = inputCap+cap+16 := by
    rw [peak]
    rfl
  have mass : 1 ≤ H.vertexCount * OracleContract.L H.vertexCount :=
    Nat.mul_pos (Fin.pos H.root) (OracleContract.one_le_L H.vertexCount)
  exact ⟨t,frontWork+tailWork,states,by omega,ran,trace,peakEq,fits,prepared.withRegisters B last⟩

/-- Prepare the runtime storage table and enter the fixed lookup program. -/
def buildFromRegisters (wide : 2500 < 2^bits) : Program M :=
  let placement := RamOwnerLookupPlacement.prepare (hi := hi) (hw := hw) wide
  join placement.code (runtimeBuild (hi := hi) (hw := hw) wide) placement.haltPC placement.haltFits

/-- The worker consumes its five dynamic operands directly from the entry
registers, including the placement table writes on its execution trace. -/
theorem run_fromRegisters
    (input : Input M) (raw : RawQuotientInput (RamQuotientSources.smallInput input) H)
    (s : State M) (forest : ForestColumns H rank (Tree) s.data)
    (number : RamCanonicalDrops.NumberedColumns (Num) s.data)
    (R : Region bits s.data.size) (decoded : DecodedOccupied s.data R (Tree) B.ref B.wFit.tags B.live)
    (top : Word bits)
    (bounds : ∀ v : Occurrence.Site (Tree).size, RankBound top.val ((OccTree).entering v).2)
    (baseRows : ∃ (width : Width bits top.val) (bound : BaseBound top.val B.bases.data)
      (view : BaseView B.bases.data.size s.data.size),
      ExitMap.SealedPriorBase.Placed width B.bases.data bound s.data view ∧ view.start = bases)
    (columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : R.base.val+18*(Tree).size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (capacity : floor+extraWords (Tree).size ≤ cap) (word : cap < 2^bits)
    (wide : 2500 < 2^bits) (tableBelow : 33 ≤ floor)
    (metadata : RamOwnerLookupPlacement.Registers s (Tree).size floor R.base.val bases top.val)
    (mapsAbove : 33 ≤ R.base.val) (basesAbove : 33 ≤ bases)
    (depthAbove : ∀ v, 33 ≤ (R.depthAddr v).val) :
    let X := fromFloor H (Tree) floor bases R.base.val large (Num).positive forest.occupied
      columns maps baseLo baseHi capacity word
    let fitD : sliceWords (Tree).size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) word
    let fitO : sliceWords (4*(Tree).size+1) < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) word
    let code := buildFromRegisters (hi := hi) (hw := hw) wide
    ∃ t work states, work ≤ 59 + 44401821*(H.vertexCount*OracleContract.L H.vertexCount) ∧
      run code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = inputCap+cap+16 ∧
      extraWords (Tree).size ≤ 43911*H.vertexCount ∧
      Prepared B X.C X.A X.L X.K (Nat.lt_trans (by decide : 16 < 2500) wide) fitD fitO top.val bases t := by
  intro X fitD fitO code
  have room : 33 ≤ cap := by omega
  obtain ⟨a, _, placed, _, _, table, frame⟩ :=
    RamOwnerLookupPlacement.run_prepare wide input s metadata room capacity word
  have sizeEq : a.data.size = s.data.size := a.data_size.trans s.data_size.symm
  have kept (j : Nat) (high : 33 ≤ j) : a.data[j]? = s.data[j]? :=
    frame j (.inr high)
  have rankFloor : 33 ≤ ranksBase H.vertexCount H.arcCount :=
    RamOwnerLookupPlacement.table_before_ranks large
  have lowCount : RamForestProgram.Sweep.slNext < RamOwnerLookupPlacement.firstCell := by decide
  have columnsA := forest.keep sizeEq (frame _ (.inl lowCount))
    (fun j lo _ => kept j (Nat.le_trans rankFloor lo))
  have ranksBefore : ranksBase H.vertexCount H.arcCount ≤ backFstBase H.vertexCount H.arcCount := by
    unfold backFstBase jumpBase dictBase candSndBBase candFstBBase candSndABase candFstABase
      predBufBase rowEndBase rowStartBase
    omega
  have numberedA : RamCanonicalDrops.NumberedColumns (Num) a.data := by
    constructor <;> intro j <;> unfold RamLadder.atCell
    · rw [kept _ (by omega)]
      exact number.left j
    · rw [kept _ (by unfold backSndBase; omega)]
      exact number.right j
    · rw [kept _ (by unfold labelsBase backSndBase; omega)]
      exact number.labels j
  let region := RamExitBankView.keepRegion sizeEq R
  have decodedA : DecodedOccupied a.data region (Tree) B.ref B.wFit.tags B.live :=
    RamExitBankView.decoded_keep sizeEq R decoded
      (fun j => kept _ (depthAbove j)) (fun j k => kept _ (by omega))
  have baseA : ∃ (width : Width bits top.val) (bound : BaseBound top.val B.bases.data)
      (view : BaseView B.bases.data.size a.data.size),
      ExitMap.SealedPriorBase.Placed width B.bases.data bound a.data view ∧ view.start = bases := by
    obtain ⟨width,bound,old,exactOld,base⟩ := baseRows
    let view : BaseView B.bases.data.size a.data.size := ⟨old.start, by rw [sizeEq]; exact old.fits⟩
    refine ⟨width,bound,view,?_,base⟩
    intro j
    have index : old.start+j.val < s.data.size := by have := old.fits; have := j.isLt; omega
    have indexA : old.start+j.val < a.data.size := by rwa [sizeEq]
    have equal := kept (old.start+j.val) (by omega)
    rw [Array.getElem?_eq_getElem indexA, Array.getElem?_eq_getElem index] at equal
    exact (Option.some.inj equal).trans (exactOld j)
  obtain ⟨_, work, _, bound, ran, _, _, added, prepared⟩ :=
    run_fromRuntimeTable B input raw a columnsA numberedA region decodedA top bounds baseA
      columns maps baseLo baseHi capacity word wide tableBelow table
  have positive : 0 < (runtimeBuild (hi := hi) (hw := hw) wide).size := by
    unfold runtimeBuild uniformBuild build join
    rw [Array.size_append, Array.size_set, Array.size_map]
    have halt := (RamOwnerLookupFront.build (hi := hi) (hw := hw) wide).haltFits
    omega
  obtain ⟨t, states, _, same, ranAll, trace, peak⟩ :=
    run_linked_pair (RamOwnerLookupPlacement.prepare wide) (runtimeBuild wide) positive placed ran
  refine ⟨t,59+work,states,by omega,ranAll,trace,?_,added,prepared.withRegisters B same⟩
  rw [peak]
  rfl

section OuterSlice

open RamDataSliceAdapter (SliceConfig SliceSim BodyRelocated liftRunWithPayload)

variable {outerIn outerCap : Nat}
variable {outerInFit : outerIn ≤ 2^bits} {outerFit : outerCap ≤ 2^bits}
private abbrev ownerLoopLayout : RamProgram.Layout bits :=
  ⟨17, outerIn, outerCap, outerInFit, outerFit⟩

local notation "Outer" => ownerLoopLayout (outerInFit := outerInFit) (outerFit := outerFit)

/-- Run the lookup worker at its assigned offset in the owner loop.
The actual resident lookup data and the frame outside the owner slice
are carried through the same execution. -/
theorem run_inOwnerSlice
    (input : Input M) (raw : RawQuotientInput (RamQuotientSources.smallInput input) H)
    (s : State M) (forest : ForestColumns H rank (Tree) s.data)
    (number : RamCanonicalDrops.NumberedColumns (Num) s.data)
    (R : Region bits s.data.size) (decoded : DecodedOccupied s.data R (Tree) B.ref B.wFit.tags B.live)
    (top : Word bits)
    (bounds : ∀ v : Occurrence.Site (Tree).size, RankBound top.val ((OccTree).entering v).2)
    (baseRows : ∃ (width : Width bits top.val) (bound : BaseBound top.val B.bases.data)
      (view : BaseView B.bases.data.size s.data.size),
      ExitMap.SealedPriorBase.Placed width B.bases.data bound s.data view ∧ view.start = bases)
    (columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : R.base.val+18*(Tree).size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (capacity : floor+extraWords (Tree).size ≤ cap) (word : cap < 2^bits)
    (wide : 2500 < 2^bits) (tableBelow : 33 ≤ floor)
    (metadata : RamOwnerLookupPlacement.Registers s (Tree).size floor R.base.val bases top.val)
    (mapsAbove : 33 ≤ R.base.val) (basesAbove : 33 ≤ bases)
    (depthAbove : ∀ v, 33 ≤ (R.depthAddr v).val)
    {outerCode : Program Outer} (outerInput : Input Outer) {outerStart : State Outer}
    {inPin workPin : Word bits} {inBase workBase entry : Nat}
    (slice : SliceConfig M Outer inPin workPin inBase workBase input outerStart.data)
    (entryState : SliceSim (regs := 16) rfl rfl workBase entry outerStart.data (Phase.initial s) outerStart)
    (body : BodyRelocated (regs := 16) rfl inPin workPin (buildFromRegisters (hi := hi) (hw := hw) wide) outerCode entry)
    (exitFit : entry+4*(buildFromRegisters (hi := hi) (hw := hw) wide).size < outerCode.size) :
    let X := fromFloor H (Tree) floor bases R.base.val large (Num).positive forest.occupied
      columns maps baseLo baseHi capacity word
    let fitD : sliceWords (Tree).size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) word
    let fitO : sliceWords (4*(Tree).size+1) < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) word
    ∃ t : State Outer, ∃ mem : Array (Word bits), ∃ work,
      work ≤ 4*(59+44401821*(H.vertexCount*OracleContract.L H.vertexCount)) ∧
      Steps outerCode outerInput work outerStart t ∧
      t.pc = entry+4*(buildFromRegisters (hi := hi) (hw := hw) wide).size ∧
      (∀ j < cap, t.data[workBase+j]? = mem[j]?) ∧
      (∀ j, j < workBase ∨ workBase+cap ≤ j → t.data[j]? = outerStart.data[j]?) ∧
      ∃ worker : State M, worker.data = mem ∧
        Prepared B X.C X.A X.L X.K (Nat.lt_trans (by decide : 16 < 2500) wide) fitD fitO top.val bases worker := by
  intro X fitD fitO
  obtain ⟨worker, work, _, bounded, ran, _, _, _, final⟩ :=
    run_fromRegisters B input raw s forest number R decoded top bounds baseRows
      columns maps baseLo baseHi capacity word wide tableBelow metadata mapsAbove basesAbove depthAbove
  let valid (words : Array (Word bits)) :=
    ∃ t : State M, t.data = words ∧
      Prepared B X.C X.A X.L X.K (Nat.lt_trans (by decide : 16 < 2500) wide) fitD fitO top.val bases t
  have workerResult : ∃ t : State M, ∃ steps,
      steps ≤ 59+44401821*(H.vertexCount*OracleContract.L H.vertexCount) ∧
      run (buildFromRegisters wide) input steps (Phase.initial (Phase.initial s)) = some ⟨t, steps⟩ ∧
      valid t.data :=
    ⟨worker, work, bounded, ran, ⟨worker, rfl, final⟩⟩
  exact liftRunWithPayload rfl rfl outerInput workerResult rfl slice entryState body exitFit

end OuterSlice

end PaperB.StaticLookup.RamOwnerLookupComplete
