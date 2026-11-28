module

public import PaperB.RamQuotientComplete

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamQuotientArena

open Machine (Word)
open LabelledQuotient
open RamForestProgram.RawBuild
open RamWeightedSlices (sliceWords totalWords)
open RamQuotientWindows (Windows Addresses Located)
open RamQuotientComplete (Placement)
open RamEndpointRows (Banks)
open RamQuotientSeed (Sources)

variable {bits cap : Nat}

/-- The new source rows, the two weighted call directories, the four
lookup windows and the query board are contiguous above the input.
The fixed headers reuse dead words below the original rank column. -/
def extraWords (n : Nat) : Nat :=
  21*n+50+totalWords n+RamPairTreeBuild.arenaWords n

structure Layout (H : LabelledQuotient) (F : JumpForest) (bits cap floor bases : Nat)
    (positive : 0 < F.size) where
  drop : Word bits
  dropAt : drop.val = floor
  countRoom : drop.val+4 ≤ 2^bits
  occurrence : Occurrence.Scan.Banks F.size cap
  dropEnd : drop.val+4+5*F.size ≤ occurrence.output
  C : Windows F.size cap
  A : Addresses bits
  D : RamQuotientDirectory.Pointers bits
  ports : RamQuotientHeader.Ports A D
  L : RamQuotientReader.Layout F bits cap
  K : Banks F.size cap
  S : Sources F.size C.weighted.base
  occurrenceAt : S.occurrence = occurrence.output
  ranks : L.recognition.ranks = ranksBase H.vertexCount H.arcCount
  labels : L.recognition.labels = labelsBase H.vertexCount H.arcCount
  dropKeys : L.read.dropKeys.val = K.descriptor
  descriptorRoom : L.recognition.descriptor.val+7 ≤ L.recognition.search.board.base.val
  layout : RamQuotientResident.Layout C A L K positive
  locations : Located C A S
  portLocations : RamQuotientHeader.LinkedPorts ports C L K S
  beforeRecog : RamPairRecognize.BeforeBoard (H := H) L.recognition K
  beforeRead : Occurrence.RamPair.Prefix L.read K
  baseRoom : bases+6*H.vertexCount ≤ L.read.reads.board.base.val
  baseKept : ∀ j < 6*H.vertexCount,
    (bases+j < drop.val ∨ drop.val+4+5*F.size ≤ bases+j) ∧
    (bases+j < occurrence.output ∨ occurrence.row F.size ≤ bases+j)
  headerRoom : ∀ j ∈ ports.addresses, j < cap
  distinct : ports.addresses.Nodup
  rawSeparate : ∀ j ∈ A.weighted.addresses, j < S.records ∨ S.records+3*F.size ≤ j
  dirLocation : RamQuotientDirectory.Located C A D L.read.drops.directory L.read.reads.directory
  starts : ∀ a ∈ [(L.recognition.ranks,H.vertexCount),(L.recognition.labels,H.vertexCount),
      (K.records,3*F.size),(K.left,F.size),(K.right,F.size),(K.descriptor,4),(K.rows,5*F.size),
      (bases,6*H.vertexCount),(S.occurrence,16*F.size+4)], 22 ≤ a.1
  allBefore : ∀ a ∈ [(L.recognition.ranks,H.vertexCount),(L.recognition.labels,H.vertexCount),
      (K.records,3*F.size),(K.left,F.size),(K.right,F.size),(K.descriptor,4),(K.rows,5*F.size),
      (bases,6*H.vertexCount),(S.occurrence,16*F.size+4)], a.1+a.2 ≤ L.read.drops.directory
  headersLow : ∀ j ∈ ports.addresses, 3 ≤ j ∧ j < 22
  countSafe : A.args.val < L.read.drops.directory
  windowsLow : ∀ j ∈ A.weighted.addresses++[A.tree.val], j < 8
  beforeDirs : L.read.drops.directory+9 ≤ L.read.reads.directory
  dirsEnd : L.read.reads.directory+9 = C.weighted.base
  directoriesHigh : 22 ≤ L.read.drops.directory
  queryHeader : L.recognition.descriptor.val = 13
  treePointer : L.recognition.search.ptr.val = 20
  readPointer : L.read.reads.scratchPtr.val = 21
  countAt : A.args.val = 8

def headerAddresses (wide : 21 < 2^bits) : Addresses bits :=
  let w (j : Nat) (fit : j ≤ 21) : Word bits := ⟨j,Nat.lt_of_le_of_lt fit wide⟩
  ⟨⟨w 3 (by decide),w 4 (by decide),w 5 (by decide),w 6 (by decide)⟩,
    w 7 (by decide),w 8 (by decide)⟩

def directoryPointers (wide : 21 < 2^bits) : RamQuotientDirectory.Pointers bits :=
  ⟨⟨11,by omega⟩,⟨12,by omega⟩⟩

/-- Constructor address constants shared by every quotient owner. -/
def headerPorts (wide : 21 < 2^bits) :
    RamQuotientHeader.Ports (headerAddresses wide) (directoryPointers wide) :=
  ⟨⟨13,by omega⟩,⟨20,by omega⟩,⟨21,wide⟩,by change 8+3 ≤ _; omega,by change 13+7 ≤ _; omega⟩

/-- A fixed layout reserves exactly the additional words charged by
Lemma 5.2 once the input columns and base intervals are present. -/
def fromFloor (H : LabelledQuotient) (F : JumpForest) (floor bases mapRecords : Nat)
    (large : 3 ≤ H.vertexCount) (pos : 0 < F.size) (size : F.size ≤ H.vertexCount+1)
    (columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : mapRecords+18*F.size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (capacity : floor+extraWords F.size ≤ cap) (word : cap < 2^bits) :
    Layout H F bits cap floor bases pos := by
  let n := F.size
  let occ := floor+4+5*n
  let occEnd := occ+4+16*n
  let dDir := occEnd
  let oDir := dDir+9
  let weighted := oDir+9
  let ordinary := weighted+totalWords n
  let scratch := ordinary+RamPairTreeBuild.arenaWords n
  have endFit : scratch+24 ≤ cap := by
    unfold scratch ordinary weighted oDir dDir occEnd occ
    change floor+extraWords n ≤ cap at capacity
    unfold extraWords at capacity
    omega
  have lowRanks : 22 ≤ ranksBase H.vertexCount H.arcCount := by
    unfold ranksBase orderBase stampsBase indegBase csrArenaWords
    omega
  have rankBefore : ranksBase H.vertexCount H.arcCount ≤ jumpBase H.vertexCount H.arcCount := by
    unfold jumpBase dictBase candSndBBase candFstBBase candSndABase candFstABase
      predBufBase rowEndBase rowStartBase
    omega
  let records := jumpBase H.vertexCount H.arcCount
  let left := backFstBase H.vertexCount H.arcCount
  let right := backSndBase H.vertexCount H.arcCount
  let labels := labelsBase H.vertexCount H.arcCount
  have blocks : records+3*n ≤ left ∧ left+n ≤ right ∧ right+n ≤ labels := by
    simp only [records,left,right,labels,backFstBase,backSndBase,labelsBase]
    omega
  have above : labels+H.vertexCount ≤ floor := columns
  have occOrder : floor ≤ occ ∧ occ ≤ dDir ∧ dDir+9 = oDir ∧ oDir+9 = weighted ∧
      weighted ≤ ordinary ∧ ordinary+RamPairTreeBuild.arenaWords n = scratch := by
    dsimp only [occ,dDir,occEnd,oDir,weighted,ordinary,scratch]
    omega
  have gap : 22 ≤ floor := by omega
  have wide : 22 < 2^bits := by omega
  let w (j : Nat) (h : j < 2^bits) : Word bits := ⟨j,h⟩
  let a := headerAddresses (by omega : 21 < 2^bits)
  let d := directoryPointers (by omega : 21 < 2^bits)
  let p := headerPorts (by omega : 21 < 2^bits)
  let K := RamCanonicalDropPack.banks H.vertexCount H.arcCount n floor cap size columns (by
    change occ ≤ cap; omega)
  let C : Windows n cap :=
    ⟨⟨weighted,by change ordinary ≤ cap; omega⟩,⟨ordinary,by omega⟩,rfl⟩
  let S : Sources n C.weighted.base :=
    ⟨records,K.rows,occ,by change records+3*n ≤ weighted; omega,
      by change occ ≤ weighted; omega,by change occ+(16*n+4) ≤ weighted; omega⟩
  let b : RamDropControl.Board bits cap := ⟨w scratch (by omega),by change scratch+12 ≤ cap; omega⟩
  have dEnd : C.weighted.drops.base+C.weighted.drops.words ≤ scratch := by
    have l := C.weighted.dropLower
    have u := C.weighted.lowerUpper
    have e := C.weighted.upperEnd
    change C.weighted.upper.base+C.weighted.upper.words = ordinary at e
    omega
  have lEnd : C.weighted.lower.base+C.weighted.lower.words ≤ scratch := by
    have l := C.weighted.lowerUpper
    have e := C.weighted.upperEnd
    change C.weighted.upper.base+C.weighted.upper.words = ordinary at e
    omega
  have uEnd : C.weighted.upper.base+C.weighted.upper.words ≤ scratch := by
    rw [C.weighted.upperEnd]
    change ordinary ≤ scratch
    omega
  let dr : RamDropControl.Layout bits cap F :=
    ⟨b,C.weighted.drops,rfl,records,dDir,a.weighted.drop,p.readScratch,
      .inl dEnd,.inl (by change records+3*n ≤ scratch; omega),
      .inl (by change dDir+9 ≤ scratch; omega),by omega,
      .inl (by change 4 < scratch; omega),.inl (by change 21 < scratch; omega)⟩
  let or : Occurrence.RamPair.Layout F bits cap :=
    { reads :=
        { board := b
          lower := C.weighted.lower
          upper := C.weighted.upper
          lowPin := a.weighted.lower
          highPin := a.weighted.upper
          scratchPtr := p.readScratch
          directory := oDir
          lowRoom := RamWeightedWindow.retained_fits _ (by omega)
          highRoom := RamWeightedWindow.retained_fits _ (by omega)
          lowSeparate := .inl lEnd
          highSeparate := .inl uEnd
          lowPointer := .inl (by change 5 < scratch; omega)
          highPointer := .inl (by change 6 < scratch; omega)
          scratchPointer := .inl (by change 21 < scratch; omega)
          dirSeparate := .inl (by change oDir+9 ≤ scratch; omega)
          dirFits := by omega }
      drops := dr
      sameBoard := rfl
      tape := ⟨by change scratch+23 ≤ cap; omega⟩
      dropKeys := w floor (by omega) }
  let treeBanks := RamPairTreeBuild.banks n pos
  have treeWords : RamPairBuiltTables.words (F := F) treeBanks ≤ RamPairTreeBuild.arenaWords n :=
    Nat.le_trans (RamStaticTreeBanks.retained_le_arena _) (RamPairTreeBuild.arena_fits pos)
  have treeFit : ordinary+RamPairBuiltTables.words (F := F) treeBanks ≤ b.base.val := by
    change ordinary+RamPairBuiltTables.words (F := F) treeBanks ≤ scratch
    omega
  have treeBefore : a.tree.val < b.base.val := by change 7 < scratch; omega
  have ptrBefore : p.treeScratch.val < b.base.val := by change 20 < scratch; omega
  let ll : RamQuotientReader.Layout F bits cap :=
    ⟨⟨RamPairBuiltTables.readLayout treeBanks b ordinary records a.tree p.treeScratch treeFit treeBefore ptrBefore,
        ⟨by change scratch+23 ≤ cap; omega⟩,ranksBase H.vertexCount H.arcCount,labels,p.query⟩,
      or,rfl,⟨endFit⟩⟩
  let occBank : Occurrence.Scan.Banks F.size cap :=
    ⟨mapRecords,occ,by omega,by change dDir ≤ cap; omega⟩
  have wi : a.weighted.addresses = [3,4,5,6] := rfl
  have portsA : p.addresses = [10,8,9,11,12,13,14,15,16,17,18,19,20,21] := rfl
  refine ⟨w floor (by omega),rfl,by change floor+4 ≤ _; omega,occBank,Nat.le_refl _,C,a,d,p,ll,K,S,
    rfl,rfl,rfl,rfl,by change 20 ≤ scratch; omega,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨treeFit,treeBefore,ptrBefore,rfl⟩⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,Nat.le_refl _,rfl,by change 22 ≤ dDir; omega,rfl,rfl,rfl,rfl⟩
  · refine ⟨by rw [wi]; decide,?_,?_,?_,?_,?_,?_⟩
    · intro j h; rw [wi] at h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      change j < weighted
      omega
    · change 7 < records; omega
    · rw [wi]; change 7 ∉ [3,4,5,6]; decide
    · change 3 < records; omega
    · change 11 ≤ weighted; omega
    · intro i hi; rw [wi]; change 8+i ∉ [3,4,5,6]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  · refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩
    · intro j h
      change j ∈ [8,11,12] at h
      rw [wi]
      change j ∉ [3,4,5,6] ∧ j ≠ 7 ∧ j < weighted
      simp only [List.mem_cons,List.not_mem_nil,or_false] at *
      omega
    · intro j h
      rw [wi] at h
      change j ∈ [3,4,5,6,7] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      change (j < dDir ∨ dDir+9 ≤ j) ∧ (j < oDir ∨ oDir+9 ≤ j)
      omega
  · refine ⟨treeFit,?_,treeBefore,ptrBefore,?_,?_,?_,?_,?_⟩
    · change records+3*n ≤ scratch; omega
    · change ranksBase H.vertexCount H.arcCount+H.vertexCount ≤ scratch; omega
    · change labels+H.vertexCount ≤ scratch; omega
    · change left+n ≤ scratch; omega
    · change right+n ≤ scratch; omega
    · change 15 ≤ scratch; omega
  · refine ⟨lEnd,uEnd,?_,?_,?_,?_,dEnd,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change 5 < scratch; omega
    · change 6 < scratch; omega
    · change 21 < scratch; omega
    · change oDir+9 ≤ scratch; omega
    · change records+3*n ≤ scratch; omega
    · change dDir+9 ≤ scratch; omega
    · change 4 < scratch; omega
    · change 21 < scratch; omega
    · change floor+4 ≤ scratch; omega
    · change records+3*n ≤ scratch; omega
    · change left+n ≤ scratch; omega
    · change right+n ≤ scratch; omega
    · change floor+4+5*n ≤ scratch; omega
  · change bases+6*H.vertexCount ≤ scratch; omega
  · intro j hj; change (bases+j < floor ∨ _) ∧ (bases+j < occ ∨ _); omega
  · intro j here; rw [portsA] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    omega
  · rw [portsA]; decide
  · intro j h; rw [wi] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact .inl (by change j < records; omega)
  · change RamQuotientDirectory.Located C a d dDir oDir
    refine ⟨Nat.le_refl _,Nat.le_refl _,?_,?_,?_,?_,?_,.inl ?_,.inl ?_,.inl ?_⟩
    · change 8 < cap; omega
    · change 4 < cap; omega
    · change 5 < cap; omega
    · change 11 < cap; omega
    · change 12 < cap; omega
    · change 8 < dDir; omega
    · change 5 < dDir; omega
    · change 12 < dDir; omega
  · intro q h
    change q ∈ [(ranksBase H.vertexCount H.arcCount,H.vertexCount),(labels,H.vertexCount),
      (records,3*n),(left,n),(right,n),(floor,4),(floor+4,5*n),(bases,6*H.vertexCount),(occ,16*n+4)] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro q h
    change q ∈ [(ranksBase H.vertexCount H.arcCount,H.vertexCount),(labels,H.vertexCount),
      (records,3*n),(left,n),(right,n),(floor,4),(floor+4,5*n),(bases,6*H.vertexCount),(occ,16*n+4)] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    change q.1+q.2 ≤ dDir
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro j here; rw [portsA] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    omega
  · change 8 < dDir; omega
  · intro j h
    rw [wi] at h
    change j ∈ [3,4,5,6,7] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega


variable {H : LabelledQuotient} {F : JumpForest} {floor bases : Nat} {positive : 0 < F.size}

def Layout.place (X : Layout H F bits cap floor bases positive) (top : Word bits)
    (word : cap < 2^bits) : RamQuotientComplete.Placement bits :=
  let within (j : Nat) (h : j ≤ cap) : Word bits := ⟨j,Nat.lt_of_le_of_lt h word⟩
  let bottom := X.C.weighted
  ⟨within X.occurrence.output (by have := X.occurrence.fits; omega),
    within bottom.drops.base (by have := bottom.drops.fits; omega),
    within bottom.lower.base (by have := bottom.lower.fits; omega),
    within bottom.upper.base (by have := bottom.upper.fits; omega),
    top,
    within X.L.read.drops.directory (by have := X.L.read.drops.dirFit; omega),
    within X.L.read.reads.directory (by have := X.L.read.reads.dirFits; omega),
    within bases (by have := X.baseRoom; have := X.L.read.reads.board.fits; omega),
    within X.L.recognition.search.board.scratch.base
      (by have := X.L.recognition.search.board.scratch.fits; omega)⟩

open RamQuotientResident (packedSpans spans safeAddress Prepared)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open ExitActualContract
open ExitMap.Retention (Width RankBound)
open ExitMap.SealedPriorBase (BaseBound BaseView)
open ExitMap.JumpMapRoute.StoredExit (Region DecodedOccupied)
open ForestHead (Vertex)

/-- The one-word ID checks required by both readers follow directly
from the arena bounds. -/
theorem Layout.query_fits (X : Layout H F bits cap floor bases positive)
    (word : cap < 2^bits) :
    H.vertexCount < 2^bits ∧ 4*F.size+1 ≤ 2^bits := by
  have labels := X.beforeRecog.ranks
  have board := X.L.recognition.search.board.fits
  have size := X.C.weighted.lower.fits
  change X.C.weighted.lower.base+sliceWords (4*F.size+1) ≤ cap at size
  unfold sliceWords at size
  omega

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

theorem safe_before_directories (X : Layout H (Tree) bits cap floor bases (Num).positive)
    {j : Nat} (lo : 8 ≤ j) (hi : j < X.L.read.drops.directory) :
    safeAddress B X.C X.A X.L.read.drops.directory X.L.read.reads.directory j := by
  have dist := X.beforeDirs
  have upto := X.dirsEnd
  refine ⟨?_,?_,by omega,.inl hi,.inl (by omega)⟩
  · intro h
    have low := X.windowsLow _ (List.mem_append_left _ h)
    omega
  · intro h
    have low := X.windowsLow X.A.tree.val (List.mem_append_right _ (List.mem_singleton_self _))
    omega

theorem spans_safe (X : Layout H (Tree) bits cap floor bases (Num).positive)
    {a : Nat × Nat} (inside : a ∈ spans B X.L X.K bases) {j : Nat} (fit : j < a.2) :
    safeAddress B X.C X.A X.L.read.drops.directory X.L.read.reads.directory (a.1+j) := by
  rcases List.mem_append.mp inside with native | header
  · have native' : a ∈ [(X.L.recognition.ranks,H.vertexCount),(X.L.recognition.labels,H.vertexCount),
      (X.K.records,3*(Tree).size),(X.K.left,(Tree).size),(X.K.right,(Tree).size),(X.K.descriptor,4),(X.K.rows,5*(Tree).size),
      (bases,6*H.vertexCount),(X.S.occurrence,16*(Tree).size+4)] := by
      exact List.mem_append_left [(X.S.occurrence,16*(Tree).size+4)]
        (by simpa only [packedSpans,B.bases.size_data] using native)
    have floor := X.starts _ native'
    have ceiling := X.allBefore _ native'
    exact safe_before_directories B X (by omega) (by omega)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at header
    rcases header with rfl | rfl | rfl
    · apply safe_before_directories B X <;> simp only [X.queryHeader] <;> have := X.directoriesHigh <;> omega
    · apply safe_before_directories B X <;> simp only [X.treePointer] <;> have := X.directoriesHigh <;> omega
    · apply safe_before_directories B X <;> simp only [X.readPointer] <;> have := X.directoriesHigh <;> omega

variable {inputCap : Nat} {hi : inputCap ≤ 2^bits} {hw : cap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap cap hi hw

/-- Linear-size concrete implementation of the completed-bank stage.
The bounds on the original banks are input premises and all new storage
is reserved as one contiguous extension. -/
theorem run_fromFloor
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
    (capacity : cap = floor+extraWords (Tree).size) (word : cap < 2^bits)
    (wide : 2500 < 2^bits) :
    let X := fromFloor H (Tree) floor bases R.base.val large (Num).positive forest.occupied
      columns maps baseLo baseHi (Nat.le_of_eq capacity.symm) word
    let place := X.place top word
    let fitD : sliceWords (Tree).size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) word
    let fitO : sliceWords (4*(Tree).size+1) < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) word
    let fitT : RamPairTreeBuild.arenaWords (Tree).size ≤ 2^bits :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) X.C.ordinary.fits) hw
    let code := RamQuotientComplete.complete X.ports place R.base X.drop X.countRoom
      (Tree).size wide fitD fitO fitT
    ∃ t work states, work ≤ 44401804*(H.vertexCount*OracleContract.L H.vertexCount) ∧
      run code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = inputCap+floor+extraWords (Tree).size+16 ∧
      extraWords (Tree).size ≤ 43911*H.vertexCount ∧
      Prepared B X.C X.A X.L X.K (Nat.lt_trans (by decide : 16 < 2500) wide) fitD fitO top.val bases t := by
  intro X place fitD fitO fitT code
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
  have basesAt : ∃ (width : Width bits top.val) (bound : BaseBound top.val B.bases.data)
      (view : BaseView B.bases.data.size s.data.size),
      ExitMap.SealedPriorBase.Placed width B.bases.data bound s.data view ∧ view.start = bases ∧
        view.start+6*B.bases.data.size ≤ X.L.read.reads.board.base.val := by
    obtain ⟨width,bound,view,atBase,start⟩ := baseRows
    exact ⟨width,bound,view,atBase,start,by rw [start,B.bases.size_data]; exact X.baseRoom⟩
  have keyBank : X.K = RamCanonicalDropPack.banks H.vertexCount H.arcCount
      (Tree).size X.drop.val cap forest.occupied (by rw [X.dropAt]; exact columns)
      (Nat.le_trans X.dropEnd (by have := X.occurrence.fits; omega)) := rfl
  have countSafe : safeAddress B X.C X.A X.L.read.drops.directory X.L.read.reads.directory X.A.args.val :=
    safe_before_directories B X (by rw [X.countAt]; exact Nat.le_refl _) X.countSafe
  obtain ⟨t,steps,states,bounded,ran,trace,peak,built⟩ :=
    RamQuotientComplete.run_complete B X.ports place R.base X.drop X.countRoom input raw s forest number R decoded
      X.occurrence rfl ⟨rfl,rfl⟩ (by rw [X.dropAt]; exact columns) X.dropEnd X.C X.L X.K keyBank X.layout
      X.S X.locations X.portLocations X.occurrenceAt X.ranks X.labels ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
      X.beforeRecog X.beforeRead wide word fitD fitO bounds basesAt
      (fun j hj => X.baseKept j (by rwa [B.bases.size_data] at hj))
      X.headerRoom X.distinct
      (fun a member k _ => headerSafe _ (by have h := X.starts _ (sourceMem _ member); omega))
      (fun j _ => headerSafe _ (by
        have h := X.starts (X.S.occurrence,16*(Tree).size+4) (by simp)
        change 22 ≤ X.S.occurrence at h
        omega))
      X.rawSeparate X.dirLocation (fun a member j fit => spans_safe B X member fit) countSafe
  have ⟨space,work⟩ := RamQuotientComplete.budget B X.C
  have fits : extraWords (Tree).size ≤ 43911*H.vertexCount := by
    unfold extraWords
    unfold RamQuotientComplete.addedWords RamQuotientWindows.Windows.words at space
    omega
  have peakEq : tracePeakWords input states = inputCap+floor+extraWords (Tree).size+16 := by
    rw [peak]
    change inputCap+cap+16 = _
    rw [capacity]
    omega
  exact ⟨t,steps,states,Nat.le_trans bounded work,ran,trace,peakEq,fits,built⟩

/-- The completed sweep already supplies the pair numbering required
by the exit bank. This witness adds no RAM work. -/
theorem numbering_from_completed {F : JumpForest} {mem : Array (Word bits)}
    (finished : CompletedSweep H rank F mem)
    (E : ActualBuiltBank H finished.rows finished.order finished.orderSize rank
      finished.large finished.reader entryRank rankArc flat bits endpoints)
    (columns : ForestColumns H rank F mem) :
    ForestColumns H rank E.bundle.F mem ∧
      RamCanonicalDrops.NumberedColumns (Occurrence.ActualBuiltBank.numbering E) mem := by
  obtain ⟨img,bij,root,packed,howLabel⟩ := columns.represents
  let d : RamCanonicalDrops.Numbering H rank F columns.records.valid :=
    ⟨img,bij.1,bij.2,columns.rootExists,root,fun a => (packed a).1,fun a => (packed a).2.1⟩
  have words : RamCanonicalDrops.NumberedColumns d mem := by
    constructor
    · intro a
      unfold RamCanonicalDrops.Numbering.left
      rw [d.key_val]; exact (packed a).2.2.1
    · intro a
      unfold RamCanonicalDrops.Numbering.right
      rw [d.key_val]; exact (packed a).2.2.2
    · intro y
      obtain ⟨i,found,label⟩ := howLabel y
      change d.image i = (buildProperLossForest H rank).label y at label
      rwa [← label,d.packed_image]
  obtain ⟨same,agrees⟩ := RamForestDropColumns.matchDenseRows finished E.bundle d words
  let C := Occurrence.ActualBuiltBank.numbering E
  let translate : Fin F.size → Fin E.bundle.F.size := Fin.cast (congrArg JumpForest.size same)
  let recover : Fin E.bundle.F.size → Fin F.size := Fin.cast (congrArg JumpForest.size same.symm)
  have transport (v : Fin E.bundle.F.size) : translate (recover v) = v := Fin.ext rfl
  have sameKey (v : Fin E.bundle.F.size) : d.key (recover v).val = C.key v.val := by
    have eq := agrees (recover v)
    change d.image (recover v) = C.image (translate (recover v)) at eq
    rw [transport] at eq
    rw [d.key_val,C.key_val,eq]
  refine ⟨same ▸ columns,⟨?_,?_,?_⟩⟩
  · intro v
    have h := words.left (recover v)
    unfold RamCanonicalDrops.Numbering.left at h ⊢
    rw [sameKey v] at h
    exact h
  · intro v
    have h := words.right (recover v)
    unfold RamCanonicalDrops.Numbering.right at h ⊢
    rw [sameKey v] at h
    exact h
  · intro y
    obtain ⟨i,found,label⟩ := howLabel y
    have eq := (agrees i).symm.trans label
    change C.image (translate i) = _ at eq
    have target : C.packed ((buildProperLossForest H rank).label y) = translate i := by
      rw [← eq,C.packed_image]
    rw [target]
    exact found

/-- Both query types require two distinct nonroot vertices. -/
theorem small_has_no_cut (H : LabelledQuotient) (small : H.vertexCount < 3)
    (cut : CutPair H) : False := by
  have r := H.root.isLt
  have u := cut.fst.isLt
  have v := cut.snd.isLt
  have un : cut.fst.val ≠ H.root.val := fun h => cut.fst_ne_root (Fin.ext h)
  have vn : cut.snd.val ≠ H.root.val := fun h => cut.snd_ne_root (Fin.ext h)
  have uv : cut.fst.val ≠ cut.snd.val := fun h => cut.ne (Fin.ext h)
  omega

open ExitMap (Two)
open ExitMap.Retention (MapBound rankBound_mono)

/-- Each occurrence-edge interval is either empty or a coordinate of
the compiled parent map. The exit builder's rank bound applies to both. -/
theorem occurrence_bounds {top : Nat}
    (maps : ∀ u < (Tree).size, MapBound top (B.ref u).parentMap) :
    ∀ v : Occurrence.Site (Tree).size, RankBound top ((OccTree).entering v).2 := by
  have coordinate (u : Fin (Tree).size) (j : Fin 2) :
      RankBound top (Two.get ((OccTree).maps u) j).base := by
    have h := maps u.val u.isLt
    change RankBound top (Two.get
      (ExitMap.JumpMapRoute.StoredExit.recordAt B.bank.mem
        (actualBankRegion r.out.tables.next B.hLayout B.bank) B.wFit.tags u.val).parentMap j).base
    rw [B.decoded.record_exact u.val (B.all_live u.val u.isLt)]
    by_cases zero : j = 0
    · subst j; exact h.1
    · have one : j = 1 := by
        apply Fin.ext
        have nonzero : j.val ≠ 0 := fun e => zero (Fin.ext e)
        have := j.isLt
        omega
      subst j
      exact h.2
  intro v
  cases v with
  | root => trivial
  | endpoint u j =>
    cases hp : (OccTree).parent u with
    | none => simp [Occurrence.Forest.entering,hp,RankBound]
    | some a =>
      cases hs : (OccTree).sourceSlot u j with
      | none => simp [Occurrence.Forest.entering,hp,hs,RankBound]
      | some k => simpa only [Occurrence.Forest.entering,hp,hs] using coordinate u k
  | drop u j =>
    cases hp : (OccTree).parent u with
    | none => simp [Occurrence.Forest.entering,hp,RankBound]
    | some a =>
      cases hs : (Two.get ((OccTree).maps u) j).slot with
      | none => simpa only [Occurrence.Forest.entering,hp,hs] using coordinate u j
      | some k => simp [Occurrence.Forest.entering,hp,hs,RankBound]

/-- The native exit builder discharges the interval premises of the
static quotient builder at the same word width and rank ceiling. -/
theorem built_occurrence_bounds
    (inc : ∀ i j : Fin H.vertexCount, i.val < j.val →
      rank (_root_.EX24.PreparedSweep.orderedVertexAt data size_data i) <
        rank (_root_.EX24.PreparedSweep.orderedVertexAt data size_data j))
    (covers : ∀ v : Vertex H, ∃ i : Fin H.vertexCount,
      _root_.EX24.PreparedSweep.orderedVertexAt data size_data i = v)
    (hRank : ∀ v, entryRank v < endpoints)
    (width : Width bits (max r.out.tables.next endpoints))
    (fit : r.out.tables.next+18*r.out.tables.next ≤ 2^bits) :
    let C := buildActualSealedContract H flat inc covers rankArc r entryRank hRank width fit
    ∀ v : Occurrence.Site C.built.bundle.F.size, RankBound (max r.out.tables.next endpoints)
      ((Occurrence.ActualBuiltBank.occurrenceForest C.built).entering v).2 := by
  intro C v
  apply rankBound_mono (Nat.le_max_right _ _)
  exact occurrence_bounds C.built
    (fun u hu => (buildActualDirectBank_mapBounds H flat inc covers rankArc r entryRank hRank width fit u hu).1) v

end PaperB.StaticLookup.RamQuotientArena
