module

public import PaperB.RamPairQuerySetup
public import PaperB.RamQuotientDirectory

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamQuotientResident

open Machine (Word)
open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open ExitMap.Retention (Width)
open ExitMap.SealedPriorBase (BaseBound BaseView Placed)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords WeightedAt)
open RamWeightedWindow (CallDirectory)
open RamQuotientWindows (Windows Addresses)
open RamQuotientSeed (PointerValues)
open RamEndpointRows (Banks)
open RamCanonicalDrops (PackedDrops Numbering)
open RamDropSlots (KeyColumns)
open RamDecodeDrops (Directory)
open RamLadder (atCell)
open RamPairTreeBuild (banks arena_fits parent_earlier)
open RamTreeSourceDirectory (source)
open RamStaticTreeBanks (placement)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- The query's windows and pointers are those installed by the
constructor in the shared quotient arena. -/
structure Layout {F : JumpForest} (C : Windows F.size workCap) (A : Addresses bits)
    (L : RamQuotientReader.Layout F bits workCap) (K : Banks F.size workCap) (pos : 0 < F.size) : Prop where
  dropWindow : L.read.drops.window = C.weighted.drops
  dropPin : L.read.drops.pin = A.weighted.drop
  lowerWindow : L.read.reads.lower = C.weighted.lower
  lowerPin : L.read.reads.lowPin = A.weighted.lower
  upperWindow : L.read.reads.upper = C.weighted.upper
  upperPin : L.read.reads.highPin = A.weighted.upper
  dropRecords : L.read.drops.records = K.records
  dropScratch : L.read.drops.ptr = L.read.reads.scratchPtr
  ordinary : ∃ (before : C.ordinary.base + RamPairBuiltTables.words (F := F) (banks F.size pos) ≤
      L.recognition.search.board.base.val)
      (pinBefore : A.tree.val < L.recognition.search.board.base.val)
      (ptrBefore : L.recognition.search.ptr.val < L.recognition.search.board.base.val),
    L.recognition.search = RamPairBuiltTables.readLayout (banks F.size pos) L.recognition.search.board
      C.ordinary.base K.records A.tree L.recognition.search.ptr before pinBefore ptrBefore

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

/-- Packed native data used by the query, independently of the four
additional static lookup windows. -/
structure Packed (L : RamQuotientReader.Layout (F) bits workCap) (K : Banks (F).size workCap)
    (top bases : Nat) (s : State M) : Prop where
  recognizePrefix : RamPairRecognize.BeforeBoard (H := H) L.recognition K
  intervalPrefix : Occurrence.RamPair.Prefix L.read K
  labels : RamPairLabels.Columns (D) L.recognition.ranks L.recognition.labels s.data
  keys : KeyColumns (D) K s.data
  keyDirectory : Directory K s.data
  drops : PackedDrops (D) K s.data
  baseRows : ∃ (width : Width bits top) (bound : BaseBound top B.bases.data)
    (view : BaseView B.bases.data.size s.data.size),
      Placed width B.bases.data bound s.data view ∧ view.start = bases ∧
      view.start+6*B.bases.data.size ≤ L.read.reads.board.base.val
/-- The installed headers bind the packed data to the query arguments. -/
structure Native (L : RamQuotientReader.Layout (F) bits workCap) (K : Banks (F).size workCap)
    (top bases : Nat) (s : State M) : Prop extends Packed B L K top bases s where
  leftKeys : atCell s.data L.recognition.descriptor.val K.left
  rightKeys : atCell s.data (L.recognition.descriptor.val+1) K.right
  treeScratch : atCell s.data L.recognition.search.ptr.val L.recognition.search.board.scratch.base
  readScratch : atCell s.data L.read.reads.scratchPtr.val L.read.reads.board.scratch.base

theorem assemble (C : Windows (F).size workCap) (A : Addresses bits)
    (L : RamQuotientReader.Layout (F) bits workCap) (K : Banks (F).size workCap)
    (located : Layout C A L K (D).positive) (wide : 16 < 2^bits) (word : workCap < 2^bits)
    (fitD : sliceWords (F).size < 2^bits) (fitO : sliceWords (4*(F).size+1) < 2^bits)
    (s : State M) {top bases : Nat} (native : Native B L K top bases s)
    (pointers : PointerValues A.weighted C.weighted s.data)
    (tree : atCell s.data A.tree.val C.ordinary.base)
    (dropArgs : CallDirectory (F).size L.read.drops.directory s.data)
    (occArgs : CallDirectory (4*(F).size+1) L.read.reads.directory s.data)
    (drops : WeightedAt wide fitD (RamDropWeightInputs.validTree B.decoded.valid (D).positive) true (F).size
      (RamDropWeightInputs.dropWeightAt (D)) (C.weighted.drops.view s.data))
    (lower : WeightedAt wide fitO (Occurrence.Weights.validTree (O)) true top
      (Occurrence.Weights.weight false top (O)) (C.weighted.lower.view s.data))
    (upper : WeightedAt wide fitO (Occurrence.Weights.validTree (O)) false top
      (Occurrence.Weights.weight true top (O)) (C.weighted.upper.view s.data))
    (ordinary : RamTreeStaticBuild.Resident (banks (F).size (D).positive)
      (arena_fits (D).positive)
      (Nat.lt_of_le_of_lt (Nat.le_trans (arena_fits (D).positive)
        (Nat.le_trans (Nat.le_add_left _ _) C.ordinary.fits)) word)
      (RamDropWeightInputs.validTree B.decoded.valid (D).positive)
      (parent_earlier B.decoded.valid (D).positive)
      (queryCap := L.recognition.search.board.scratch.slot.words)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) L.recognition.search.board.scratch.slot.fits) hw)
      (C.ordinary.slot.view s.data)) :
    (∃ R : RamPairRecognize.Ready (D) L.recognition K s, RamPairQuerySetup.TreeShape B L R) ∧
      (∀ y : Vertex H, Occurrence.RamPair.Resident B L.read K wide fitD fitO top (bases+6*y.val) y s) := by
  constructor
  · obtain ⟨before,pinBefore,ptrBefore,which⟩ := located.ordinary
    obtain ⟨q,length,first,visits,header,depth,min,ctrl⟩ :=
      RamPairTreeWindow.reader_ready (D).positive C.ordinary A.treePtrs word
        L.recognition.search.board K.records L.recognition.search.ptr before pinBefore ptrBefore
        s ordinary native.keys.records (by
          have bounds := native.recognizePrefix.records
          rw [which] at bounds
          exact bounds) tree native.treeScratch
    let R : RamPairRecognize.Ready (D) L.recognition K s :=
      ⟨native.recognizePrefix,which.symm ▸ q,native.labels,native.keys.left,native.keys.right,
        native.leftKeys,native.rightKeys⟩
    refine ⟨R,?_⟩
    have same (X Y : RamPairCandidate.Layout bits workCap) (e : X = Y)
        (q : RamPairCandidate.Resident Y B.decoded.valid (D).positive s) :
        ((e.symm ▸ q : RamPairCandidate.Resident X B.decoded.valid (D).positive s).tables.length,
        (e.symm ▸ q : RamPairCandidate.Resident X B.decoded.valid (D).positive s).tables.firstBase,
        (e.symm ▸ q : RamPairCandidate.Resident X B.decoded.valid (D).positive s).tables.visitBase,
        (e.symm ▸ q : RamPairCandidate.Resident X B.decoded.valid (D).positive s).tables.header,
        (e.symm ▸ q : RamPairCandidate.Resident X B.decoded.valid (D).positive s).tables.banks.euler.metadata.source,
        (e.symm ▸ q : RamPairCandidate.Resident X B.decoded.valid (D).positive s).tables.banks.micro.base,
        (e.symm ▸ q : RamPairCandidate.Resident X B.decoded.valid (D).positive s).tables.banks.euler.control) =
        (q.tables.length,q.tables.firstBase,q.tables.visitBase,q.tables.header,
          q.tables.banks.euler.metadata.source,q.tables.banks.micro.base,q.tables.banks.euler.control) := by
      cases e
      rfl
    have eq := same _ _ which q
    change (R.search.tables.length,R.search.tables.firstBase,R.search.tables.visitBase,
      R.search.tables.header,R.search.tables.banks.euler.metadata.source,
      R.search.tables.banks.micro.base,R.search.tables.banks.euler.control) = _ at eq
    exact ⟨(congrArg Prod.fst eq).trans length,
      (congrArg (fun x => x.2.1) eq).trans first,
      (congrArg (fun x => x.2.2.1) eq).trans visits,
      (congrArg (fun x => x.2.2.2.1) eq).trans header,
      (congrArg (fun x => x.2.2.2.2.1) eq).trans depth,
      (congrArg (fun x => x.2.2.2.2.2.1) eq).trans min,
      (congrArg (fun x => x.2.2.2.2.2.2) eq).trans ctrl⟩
  · intro y
    have sourceD : RamDropControl.Ready L.read.drops B.decoded.valid (D).positive wide fitD (F).size
        (RamDropWeightInputs.dropWeightAt (D)) s.data := by
      refine ⟨?_,dropArgs,?_,?_,?_⟩
      · rw [located.dropRecords]
        exact native.keys.records
      · rw [located.dropWindow,located.dropPin]
        exact pointers.drop
      · rw [located.dropScratch,L.read.sameBoard]
        exact native.readScratch
      · rwa [located.dropWindow]
    have sourceO : Occurrence.RamRead.Ready L.read.reads (O) wide fitO top s := by
      refine ⟨?_,?_,?_,?_,native.readScratch,occArgs⟩
      · rwa [located.lowerWindow]
      · rwa [located.upperWindow]
      · rw [located.lowerPin,located.lowerWindow]
        exact pointers.lower
      · rw [located.upperPin,located.upperWindow]
        exact pointers.upper
    obtain ⟨width,bound,view,rows,base,stop⟩ := native.baseRows
    exact ⟨native.intervalPrefix,sourceO,sourceD,native.keyDirectory,native.keys,native.drops,
      ⟨width,bound,view,rows,by rw [base],stop⟩⟩

open RamForestProgram.DepthSeek (Records)
open Occurrence.RamPairTape (cell_eq)
open OracleContract (L)
open ExitMap.Retention (RankBound)
open RamQuotientSeed (Sources Registers NativeRows)
open RamQuotientDirectory (Header)
open RamQuotientHitArgs (Meta)

def packedSpans (L : RamQuotientReader.Layout (F) bits workCap) (K : Banks (F).size workCap)
    (bases : Nat) : List (Nat × Nat) :=
  [(L.recognition.ranks,H.vertexCount),(L.recognition.labels,H.vertexCount),
    (K.records,3*(F).size),(K.left,(F).size),(K.right,(F).size),(K.descriptor,4),(K.rows,5*(F).size),
    (bases,6*B.bases.data.size)]

def spans (L : RamQuotientReader.Layout (F) bits workCap) (K : Banks (F).size workCap)
    (bases : Nat) : List (Nat × Nat) :=
  packedSpans B L K bases ++
    [(L.recognition.descriptor.val,7),(L.recognition.search.ptr.val,1),(L.read.reads.scratchPtr.val,1)]

/-- Keep the original packed fields when the extra indexes are
installed in disjoint ranges. -/
theorem Packed.keep {L : RamQuotientReader.Layout (F) bits workCap} {K : Banks (F).size workCap}
    {top bases : Nat} {s t : State M} (native : Packed B L K top bases s)
    (frame : ∀ (a : Nat × Nat), a ∈ packedSpans B L K bases → ∀ j < a.2, t.data[a.1+j]? = s.data[a.1+j]?) :
    Packed B L K top bases t := by
  have size := t.data_size.trans s.data_size.symm
  have changeCell (a : Nat × Nat) (member : a ∈ packedSpans B L K bases) {j v : Nat} (fit : j < a.2)
      (storedAt : atCell s.data (a.1+j) v) : atCell t.data (a.1+j) v :=
    cell_eq (frame a member j fit) storedAt
  have sameRecords (j : Nat) (fit : j < 3*(F).size) :
      t.data[K.records+j]? = s.data[K.records+j]? :=
    frame (K.records,3*(F).size) (by simp [packedSpans]) j fit
  have records : Records K.records (F) t.data := by
    refine ⟨native.keys.records.valid,by rw [size]; exact native.keys.records.fit,?_,?_,?_⟩
    · intro j h
      rw [sameRecords _ (by omega)]
      exact native.keys.records.parent j h
    · intro j h
      rw [Nat.add_assoc,sameRecords _ (by omega),← Nat.add_assoc]
      exact native.keys.records.depth j h
    · intro j h
      rw [Nat.add_assoc,sameRecords _ (by omega),← Nat.add_assoc]
      exact native.keys.records.jump j h
  have keys : KeyColumns (D) K t.data :=
    ⟨records,
      fun v => changeCell (K.left,(F).size) (by simp [packedSpans]) v.isLt (native.keys.left v),
      fun v => changeCell (K.right,(F).size) (by simp [packedSpans]) v.isLt (native.keys.right v)⟩
  have dir : Directory K t.data :=
    ⟨changeCell (K.descriptor,4) (by simp [packedSpans]) (by decide : 0 < 4) native.keyDirectory.records,
      changeCell (K.descriptor,4) (by simp [packedSpans]) (by decide : 1 < 4) native.keyDirectory.left,
      changeCell (K.descriptor,4) (by simp [packedSpans]) (by decide : 2 < 4) native.keyDirectory.right,
      changeCell (K.descriptor,4) (by simp [packedSpans]) (by decide : 3 < 4) native.keyDirectory.rows⟩
  have drops : PackedDrops (D) K t.data := by
    constructor
    intro v
    let i := ((D).packed v).val
    have fit := ((D).packed v).isLt
    have stored := native.drops.row v
    have move {j value : Nat} (fit : j < 5*(F).size) (storedAt : atCell s.data (K.rows+j) value) :=
      changeCell (K.rows,5*(F).size) (by simp [packedSpans]) fit storedAt
    refine ⟨move (by omega) stored.birthLeft,?_,?_,?_,?_⟩
    · rw [Nat.add_assoc]
      exact move (by omega) (by rw [← Nat.add_assoc]; exact stored.birthRight)
    · rw [Nat.add_assoc]
      exact move (by omega) (by rw [← Nat.add_assoc]; exact stored.dropLeft)
    · rw [Nat.add_assoc]
      exact move (by omega) (by rw [← Nat.add_assoc]; exact stored.dropRight)
    · rw [Nat.add_assoc]
      exact move (by omega) (by rw [← Nat.add_assoc]; exact stored.weight)
  have labels := native.labels.keep size
    (fun j h => frame (_,_) (by simp [packedSpans]) j h) (fun j h => frame (_,_) (by simp [packedSpans]) j h)
  refine ⟨native.recognizePrefix,native.intervalPrefix,labels,keys,dir,drops,?_⟩
  obtain ⟨width,bound,view,placed,shape,stop⟩ := native.baseRows
  let newView : BaseView B.bases.data.size t.data.size :=
    ⟨view.start,Nat.le_trans view.fits (Nat.le_of_eq size.symm)⟩
  refine ⟨width,bound,newView,?_,shape,stop⟩
  intro j
  have same := frame (bases,6*B.bases.data.size) (by simp [packedSpans]) j.val j.isLt
  change t.data[bases+j.val]? = s.data[bases+j.val]? at same
  rw [← shape] at same
  have oldFit : view.start+j.val < s.data.size := by have := view.fits; have := j.isLt; omega
  have newFit := Nat.lt_of_lt_of_le oldFit (Nat.le_of_eq size.symm)
  rw [Array.getElem?_eq_getElem newFit,Array.getElem?_eq_getElem oldFit] at same
  exact (Option.some.inj same).trans (placed j)

theorem Native.keep {L : RamQuotientReader.Layout (F) bits workCap} {K : Banks (F).size workCap}
    {top bases : Nat} {s t : State M} (native : Native B L K top bases s)
    (frame : ∀ (a : Nat × Nat), a ∈ spans B L K bases → ∀ j < a.2, t.data[a.1+j]? = s.data[a.1+j]?) :
    Native B L K top bases t := by
  have packed := native.toPacked.keep B (fun a h => frame a (List.mem_append_left _ h))
  have changeCell (a : Nat × Nat) (member : a ∈ spans B L K bases) {j v : Nat} (fit : j < a.2)
      (storedAt : atCell s.data (a.1+j) v) : atCell t.data (a.1+j) v :=
    cell_eq (frame a member j fit) storedAt
  exact ⟨packed,
    changeCell (L.recognition.descriptor.val,7) (by simp [spans]) (by decide : 0 < 7) native.leftKeys,
    changeCell (L.recognition.descriptor.val,7) (by simp [spans]) (by decide : 1 < 7) native.rightKeys,
    changeCell (L.recognition.search.ptr.val,1) (by simp [spans]) (by decide : 0 < 1) native.treeScratch,
    changeCell (L.read.reads.scratchPtr.val,1) (by simp [spans]) (by decide : 0 < 1) native.readScratch⟩

def safeAddress (C : Windows (F).size workCap) (A : Addresses bits) (dropDir occDir j : Nat) : Prop :=
  j ∉ A.weighted.addresses ∧ j ≠ A.tree.val ∧ j < C.weighted.base ∧
    (j < dropDir ∨ dropDir+9 ≤ j) ∧ (j < occDir ∨ occDir+9 ≤ j)

structure Prepared (C : Windows (F).size workCap) (A : Addresses bits)
    (L : RamQuotientReader.Layout (F) bits workCap) (K : Banks (F).size workCap)
    (wide : 16 < 2^bits) (fitD : sliceWords (F).size < 2^bits)
    (fitO : sliceWords (4*(F).size+1) < 2^bits) (top bases : Nat) (s : State M) : Prop where
  recognize : ∃ R : RamPairRecognize.Ready (D) L.recognition K s, RamPairQuerySetup.TreeShape B L R
  paired : ∀ y : Vertex H, Occurrence.RamPair.Resident B L.read K wide fitD fitO top (bases+6*y.val) y s
  count : atCell s.data A.args.val (F).size
  tree : atCell s.data A.tree.val C.ordinary.base
  offsets : RamPairQuerySetup.Offsets (F).size (D).positive C.ordinary.base s.data
  queryHeader : RamQuotientHitArgs.Header s.data L.recognition.descriptor.val
    ⟨K.left,L.read.drops.records,L.read.drops.directory,L.read.reads.directory,top,bases⟩

/-- The completed build itself supplies the ordinary and weighted
query certificates, while retaining all original packed fields. -/
theorem run_build (C : Windows (F).size workCap) (A : Addresses bits)
    (dirs : RamQuotientDirectory.Pointers bits)
    (L : RamQuotientReader.Layout (F) bits workCap) (K : Banks (F).size workCap)
    (located : Layout C A L K (D).positive)
    (S : Sources (F).size C.weighted.base) (loc : RamQuotientWindows.Located C A S)
    (wide : 28 < 2^bits) (word : workCap < 2^bits)
    (fitD : sliceWords (F).size < 2^bits) (fitO : sliceWords (4*(F).size+1) < 2^bits)
    (input : Input M) (s : State M) {top bases : Nat}
    (bounds : ∀ v : Occurrence.Site (F).size, RankBound top ((O).entering v).2)
    (regs : Registers C.weighted S top s)
    (native : NativeRows (D) (O) S s.data)
    (saved : RamQuotientWindows.Saved A (F).size S.records C.ordinary.base s.data)
    (rawSeparate : ∀ j ∈ A.weighted.addresses, j < S.records ∨ S.records+3*(F).size ≤ j)
    (dirLoc : RamQuotientDirectory.Located C A dirs L.read.drops.directory L.read.reads.directory)
    (header : RamQuotientDirectory.Header C A dirs L.read.drops.directory L.read.reads.directory s.data)
    (original : Native B L K top bases s)
    (queryHeader : RamQuotientHitArgs.Header s.data L.recognition.descriptor.val
      ⟨K.left,L.read.drops.records,L.read.drops.directory,L.read.reads.directory,top,bases⟩)
    (safe : ∀ (a : Nat × Nat), a ∈ spans B L K bases → ∀ j < a.2,
      safeAddress B C A L.read.drops.directory L.read.reads.directory (a.1+j))
    (countSafe : safeAddress B C A L.read.drops.directory L.read.reads.directory A.args.val) :
    let small : 16 < 2^bits := Nat.lt_trans (by decide : 16 < 28) wide
    let fitT : RamPairTreeBuild.arenaWords (F).size ≤ 2^bits :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) C.ordinary.fits) hw
    ∃ t work states, work ≤ 11100200*((F).size*OracleContract.L (F).size) ∧
      run (RamQuotientDirectory.build (F).size wide fitD fitO fitT A dirs) input work (Phase.initial s) =
        some ⟨t,work⟩ ∧
      SuccessfulTrace (RamQuotientDirectory.build (F).size wide fitD fitO fitT A dirs)
        input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ Prepared B C A L K small fitD fitO top bases t := by
  intro small fitT
  let scratch := L.recognition.search.board.scratch.slot
  let scratchFit : scratch.words ≤ 2^bits :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) scratch.fits) hw
  obtain ⟨t,work,states,cost,ran,trace,peak,pointers,tree,dropArgs,occArgs,drops,lower,upper,ordinary,frame⟩ :=
    RamQuotientDirectory.run_build C A dirs S loc (D) rankArc flat (O) top bounds wide word fitD fitO
      input s regs native saved rawSeparate dirLoc header scratchFit
  have keep (j : Nat) (h : safeAddress B C A L.read.drops.directory L.read.reads.directory j) :
      t.data[j]? = s.data[j]? :=
    frame j h.1 h.2.1 (.inl h.2.2.1) h.2.2.2.1 h.2.2.2.2
  have stable (a : Nat × Nat) (inSpan : a ∈ spans B L K bases) (j : Nat) (fit : j < a.2) :
      t.data[a.1+j]? = s.data[a.1+j]? := keep _ (safe a inSpan j fit)
  have retained := original.keep B stable
  obtain ⟨recognized,paired⟩ :=
    assemble B C A L K located small word fitD fitO t retained
      pointers tree dropArgs occArgs drops lower upper ordinary
  have offsets := RamPairQuerySetup.offsets_at (F).size (D).positive C.ordinary.slot t.data_size
    (by
      change 12*(F).size+20 ≤ RamPairTreeBuild.arenaWords (F).size
      have pos := (D).positive
      unfold RamPairTreeBuild.arenaWords
      omega) ordinary.1
  exact ⟨t,work,states,cost,ran,trace,peak,
    ⟨recognized,paired,cell_eq (keep _ countSafe) saved.count,tree,offsets,
      queryHeader.keep (fun j fit => stable (_,_) (by simp [spans]) j fit)⟩⟩

/-- Load a new query into the registers while keeping the constructed
index. The certificates depend only on the packed memory. -/
theorem Prepared.withRegisters {C : Windows (F).size workCap} {A : Addresses bits}
    {L : RamQuotientReader.Layout (F) bits workCap} {K : Banks (F).size workCap}
    {wide : 16 < 2^bits} {fitD : sliceWords (F).size < 2^bits}
    {fitO : sliceWords (4*(F).size+1) < 2^bits} {top bases : Nat}
    {s t : State M} (ready : Prepared B C A L K wide fitD fitO top bases s)
    (mem : t.data = s.data) : Prepared B C A L K wide fitD fitO top bases t := by
  cases s
  cases t
  cases mem
  refine ⟨?_,?_,ready.count,ready.tree,ready.offsets,ready.queryHeader⟩
  · obtain ⟨old,shape⟩ := ready.recognize
    let table := old.search
    refine ⟨⟨old.before,⟨table.tables,table.rows,table.recordSafe,table.readPtr,table.scratchPtr⟩,
      old.labels,old.keyLeft,old.keyRight,old.descLeft,old.descRight⟩,
      shape.length,shape.first,shape.visits,shape.header,shape.depths,shape.minimum,shape.control⟩
  · intro y
    let old := ready.paired y
    let read := old.read
    exact ⟨old.layout,⟨read.lower,read.upper,read.lowAt,read.highAt,read.scratchAt,read.directory⟩,
      old.drop,old.directory,old.keys,old.rows,old.bases⟩

open RamQuotientSeed (image)

private theorem cell_room {s : State M} {i v : Nat} (stored : atCell s.data i v) :
    i < workCap := by
  by_cases fits : i < workCap
  · exact fits
  · unfold atCell at stored
    have words : s.data.size = workCap := s.data_size
    rw [Array.getElem?_eq_none (by rw [words]; omega)] at stored
    simp at stored

/-- Query the certificate returned by the native constructor. Only the
quotient query IDs and the addresses of its existing columns are
passed in registers. The tree arguments come from the sealed data. -/
theorem Prepared.run_lookup {C : Windows (F).size workCap} {A : Addresses bits}
    {L : RamQuotientReader.Layout (F) bits workCap} {K : Banks (F).size workCap}
    (wide : 28 < 2^bits) (word : workCap < 2^bits) (fitD : sliceWords (F).size < 2^bits)
    (fitO : sliceWords (4*(F).size+1) < 2^bits) (input : Input M)
    {s : State M} {top bases : Nat}
    (ready : Prepared B C A L K (Nat.lt_trans (by decide : 16 < 28) wide) fitD fitO top bases s)
    (cut : CutPair H) (ordered : cut.fst < cut.snd) (y : Vertex H)
    (bounds : ∀ z, RankBound top ((O).entering z).2)
    (descriptorFit : L.recognition.descriptor.val+7 ≤ L.recognition.search.board.base.val)
    (dropKeyAt : L.read.dropKeys.val = K.descriptor)
    (keyFit : H.vertexCount < 2^bits) (sitesFit : 4*(F).size+1 ≤ 2^bits)
    (rankBase : (image s).reg 4 = L.recognition.ranks) (labelBase : (image s).reg 5 = L.recognition.labels)
    (left : (image s).reg 6 = cut.fst.val) (right : (image s).reg 7 = cut.snd.val)
    (rawRecords : (image s).reg 8 = L.recognition.search.records) (target : (image s).reg 11 = y.val) :
    let code := (RamPairQuerySetup.lookup L ⟨A.args,A.tree⟩ (D).positive wide word).code
    ∃ t work states, work ≤ 6489 ∧
      run code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ L.scratch.Frame s.data t.data ∧
      RamQuotientReader.Answer B cut y top t := by
  intro code
  let Q : RamPairQuerySetup.Pointers bits := ⟨A.args,A.tree⟩
  obtain ⟨recognize,shape⟩ := ready.recognize
  have paired := ready.paired y
  have bound := C.ordinary.fits
  have pos := (D).positive
  have room : C.ordinary.base+(12*(F).size+20) ≤ workCap := by
    unfold RamPairTreeBuild.arenaWords at bound
    omega
  have values : 14*(F).size+26 < 2^bits := by
    unfold RamPairTreeBuild.arenaWords at bound
    omega
  have baseWord : bases+6*y.val < workCap := by
    obtain ⟨_,_,view,_,address,_⟩ := paired.bases
    have room : view.start+6*B.bases.data.size ≤ workCap := Nat.le_trans view.fits (Nat.le_of_eq s.data_size)
    have index := y.isLt
    have size := B.bases.size_data
    omega
  exact RamPairQuerySetup.run_lookup B L K Q wide word fitD fitO input s cut ordered y bounds
    ⟨cell_room ready.count,cell_room ready.tree⟩ room values ready.count ready.tree ready.offsets
    recognize shape paired _ ready.queryHeader descriptorFit rfl rfl rfl rfl rfl rfl baseWord dropKeyAt
    keyFit sitesFit rankBase labelBase left right rawRecords target
open _root_.EX24.PreStep (boundedJumpParent)
open RamDataSliceAdapter (liftReg)

theorem Prepared.run_drops {C : Windows (F).size workCap} {A : Addresses bits}
    {L : RamQuotientReader.Layout (F) bits workCap} {K : Banks (F).size workCap}
    (wide : 16 < 2^bits) (word : workCap < 2^bits) (fitD : sliceWords (F).size < 2^bits)
    (fitO : sliceWords (4*(F).size+1) < 2^bits) (input : Input M)
    {s : State M} {top bases : Nat}
    (ready : Prepared B C A L K wide fitD fitO top bases s)
    {cut : CutPair H} (a c : Fin (F).size)
    (key : (buildProperLossForest H rank).nodeKey? ((D).image a) = some cut)
    (path : IsForestAncestor (boundedJumpParent B.decoded.valid) a c)
    (dropKeyAt : L.read.dropKeys.val = K.descriptor)
    (keyFit : H.vertexCount < 2^bits) (sitesFit : 4*(F).size+1 ≤ 2^bits)
    (ra : (reg s (liftReg 10)).val = a.val) (rc : (reg s (liftReg 11)).val = c.val)
    (rd : (reg s (liftReg 9)).val = L.read.drops.directory)
    (rr : (reg s (liftReg 7)).val = L.read.drops.records) :
    let code := (RamDecodeDrops.decode (hi := hi) (hw := hw) L.read.drops L.read.dropKeys (D).positive wide word).code
    ∃ t work states, work ≤ 2329 ∧
      run code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ L.read.drops.board.Frame s.data t.data ∧
      RamDecodeDrops.Result (D) cut.fst a c ((image t).reg 8) ∧
      RamDecodeDrops.Result (D) cut.snd a c ((image t).reg 9) := by
  intro code
  have resident := ready.paired ⟨0,by omega⟩
  exact RamDecodeDrops.run_decode (D) rankArc flat L.read.drops wide word fitD input s resident.drop
    K L.read.dropKeys dropKeyAt keyFit sitesFit resident.layout.decoderSafe resident.directory
    resident.keys resident.rows a c key path ra rc rd rr

theorem quotient_budget (C : Windows (F).size workCap) :
    C.words ≤ 43800*H.vertexCount ∧
      11100200*((F).size*OracleContract.L (F).size) ≤
        44400800*(H.vertexCount*OracleContract.L H.vertexCount) := by
  have nPos : 0 < H.vertexCount := by omega
  have count : (F).size ≤ H.vertexCount+1 := by
    rw [B.bundle.G.size_eq]
    exact bundle_next_le (r := r)
  have atMost : (F).size ≤ 2*H.vertexCount := by omega
  have words := C.words_le (D).positive
  refine ⟨by omega,?_⟩
  let n := H.vertexCount
  have steps : (F).size+1 ≤ 2*(n+1) := by omega
  have log : OracleContract.L (F).size ≤ OracleContract.L n+1 := by
    have pow := Nat.log2_self_le (show (F).size+1 ≠ 0 by omega)
    have compare := (Nat.le_log2 (show 2*(n+1) ≠ 0 by omega)).mpr (Nat.le_trans pow steps)
    rw [Nat.log2_two_mul (by omega : n+1 ≠ 0)] at compare
    change ((F).size+1).log2+1 ≤ (n+1).log2+1+1
    omega
  have log2 : OracleContract.L (F).size ≤ 2*OracleContract.L n := by
    have one := OracleContract.one_le_L n
    omega
  have product : (F).size*OracleContract.L (F).size ≤ 4*(n*OracleContract.L n) := by
    calc
      _ ≤ (2*n)*(2*OracleContract.L n) := Nat.mul_le_mul atMost log2
      _ = _ := by ac_rfl
  have Hbound := Nat.mul_le_mul_left 11100200 product
  have factor : 11100200*(4*(n*OracleContract.L n)) = 44400800*(n*OracleContract.L n) := by
    rw [← Nat.mul_assoc]
  exact factor ▸ Hbound

end PaperB.StaticLookup.RamQuotientResident
