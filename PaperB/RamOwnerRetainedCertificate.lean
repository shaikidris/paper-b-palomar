module

public import PaperB.RamOwnerQueryTrace

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace PaperB.StaticLookup.RamOwnerRetention

open Machine (Word)
open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords Slot)
open RamQuotientWindows (Windows Addresses)
open RamQuotientResident (Prepared Packed Native packedSpans spans)
open RamEndpointRows (Banks)
open RamReadWindow (localInput localLayout)
open RamLadder (atCell)
open Occurrence.RamPairTape (cell_eq)
open RamQuotientSeed (image)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : PaperB.ForestDictionary.Rows H} {vertices : Array (Vertex H)}
variable {size_data : vertices.size = H.vertexCount} {rank : Vertex H → Nat}
variable {large : 3 ≤ H.vertexCount}
variable {r : PaperB.OrderedReaderResult p vertices size_data rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}
variable (B : ActualBuiltBank H p vertices size_data rank large r entryRank rankArc flat bits endpoints)
local notation "F" => B.bundle.F
local notation "D" => Occurrence.ActualBuiltBank.numbering B
local notation "O" => Occurrence.ActualBuiltBank.occurrenceForest B

private def slotSpan (S : Slot workCap) : Nat × Nat := (S.base,S.words)

/-- Static words used by the resident lookup. Prefix gaps may be filled
with zero, and the writable board has no initial value requirement. -/
def certificateSpans (C : Windows (F).size workCap) (A : Addresses bits)
    (L : RamQuotientReader.Layout (F) bits workCap) (K : Banks (F).size workCap)
    (bases : Nat) : List (Nat × Nat) :=
  spans B L K bases ++
    [slotSpan L.recognition.search.window, slotSpan L.read.drops.window,
      slotSpan L.read.reads.lower, slotSpan L.read.reads.upper, slotSpan C.ordinary.slot,
      (A.args.val,1), (A.tree.val,1), (L.recognition.search.pin.val,1),
      (L.read.drops.pin.val,1), (L.read.drops.ptr.val,1),
      (L.read.reads.lowPin.val,1), (L.read.reads.highPin.val,1),
      (L.read.drops.directory,9), (L.read.reads.directory,9)]

private theorem placedCoordinates {L : RamPairCandidate.Layout bits workCap}
    {x y : Input (localLayout L.window L.board.scratch.slot hw)}
    (old : RamPairCandidate.Tables L B.decoded.valid (D).positive x)
    (h : x = y) :
    let new := (h ▸ old : RamPairCandidate.Tables L B.decoded.valid (D).positive y)
    (new.length,new.firstBase,new.visitBase,new.header,
      new.banks.euler.metadata.source,new.banks.micro.base,new.banks.euler.control) =
    (old.length,old.firstBase,old.visitBase,old.header,
      old.banks.euler.metadata.source,old.banks.micro.base,old.banks.euler.control) := by
  subst y
  rfl

/-- Transport all lookup premises using only agreement on the listed
ranges. No data from the constructor's other work columns is required. -/
theorem prepared_of_agreement {C : Windows (F).size workCap} {A : Addresses bits}
    {L : RamQuotientReader.Layout (F) bits workCap} {K : Banks (F).size workCap}
    (located : RamQuotientResident.Layout C A L K (D).positive)
    {wide : 16 < 2^bits} {fitD : sliceWords (F).size < 2^bits}
    {fitO : sliceWords (4*(F).size+1) < 2^bits} {s t : State M} {top bases : Nat}
    (ready : Prepared B C A L K wide fitD fitO top bases s)
    (frame : ∀ a ∈ certificateSpans B C A L K bases, ∀ j < a.2,
      t.data[a.1+j]? = s.data[a.1+j]?) :
    Prepared B C A L K wide fitD fitO top bases t := by
  obtain ⟨rec,shape⟩ := ready.recognize
  let root := ready.paired H.root
  obtain ⟨width,bound,view,placed,atRoot,baseBefore⟩ := root.bases
  have viewBase : view.start = bases := by omega
  have packed : Packed B L K top bases s :=
    ⟨rec.before,root.layout,rec.labels,root.keys,root.directory,root.rows,
      width,bound,view,placed,viewBase,baseBefore⟩
  have native : Native B L K top bases s :=
    ⟨packed,rec.descLeft,rec.descRight,rec.search.scratchPtr,root.read.scratchAt⟩
  have moved := native.keep B (fun a h => frame a (List.mem_append_left _ h))
  have cell (a : Nat × Nat) (h : a ∈ certificateSpans B C A L K bases)
      {j v : Nat} (fit : j < a.2) (old : atCell s.data (a.1+j) v) :
      atCell t.data (a.1+j) v :=
    cell_eq (frame a h j fit) old
  have single (a : Nat) (h : (a,1) ∈ certificateSpans B C A L K bases)
      {v : Nat} (old : atCell s.data a v) : atCell t.data a v :=
    cell_eq (frame (a,1) h 0 (by change 0 < 1; decide)) old
  have slice (S : Slot workCap) (h : slotSpan S ∈ certificateSpans B C A L K bases) :
      S.view t.data = S.view s.data :=
    S.viewFrame t.data_size s.data_size (frame (slotSpan S) h)
  have eqInput : localInput L.recognition.search.window L.recognition.search.board.scratch.slot s =
      localInput L.recognition.search.window L.recognition.search.board.scratch.slot t := by
    have eq := slice L.recognition.search.window (by simp [certificateSpans])
    unfold localInput
    congr 1
    exact eq.symm
  have searchRows : RamForestProgram.DepthSeek.Records L.recognition.search.records (F) t.data := by
    obtain ⟨_,_,_,l⟩ := located.ordinary
    have addr : L.recognition.search.records = K.records := congrArg RamPairCandidate.Layout.records l
    rw [addr]
    exact moved.keys.records
  let new : RamPairRecognize.Ready (D) L.recognition K t :=
    ⟨rec.before,⟨eqInput ▸ rec.search.tables, searchRows, rec.search.recordSafe,
      single _ (by simp [certificateSpans]) rec.search.readPtr,moved.treeScratch⟩,
      moved.labels,moved.keys.left,moved.keys.right,moved.leftKeys,moved.rightKeys⟩
  refine ⟨⟨new,?_⟩,?_,single _ (by simp [certificateSpans]) ready.count,
    single _ (by simp [certificateSpans]) ready.tree,?_,
    ready.queryHeader.keep (fun j fit => frame (_,7) (by simp [certificateSpans,spans]) j fit)⟩
  · have eq := placedCoordinates B rec.search.tables eqInput
    exact ⟨(congrArg Prod.fst eq).trans shape.length,
      (congrArg (fun x => x.2.1) eq).trans shape.first,
      (congrArg (fun x => x.2.2.1) eq).trans shape.visits,
      (congrArg (fun x => x.2.2.2.1) eq).trans shape.header,
      (congrArg (fun x => x.2.2.2.2.1) eq).trans shape.depths,
      (congrArg (fun x => x.2.2.2.2.2.1) eq).trans shape.minimum,
      (congrArg (fun x => x.2.2.2.2.2.2) eq).trans shape.control⟩
  · intro y
    have read : Occurrence.RamRead.Ready L.read.reads (O) wide fitO top t := by
      refine ⟨?_,?_,single _ (by simp [certificateSpans]) root.read.lowAt,
        single _ (by simp [certificateSpans]) root.read.highAt,moved.readScratch,?_⟩
      · rw [slice _ (by simp [certificateSpans])]; exact root.read.lower
      · rw [slice _ (by simp [certificateSpans])]; exact root.read.upper
      · intro i
        exact cell (L.read.reads.directory,9) (by simp [certificateSpans])
          i.isLt (root.read.directory i)
    have drop : RamDropControl.Ready L.read.drops B.decoded.valid (D).positive wide fitD (F).size
        (RamDropWeightInputs.dropWeightAt (D)) t.data := by
      refine ⟨located.dropRecords.symm ▸ moved.keys.records, ?_,
        single _ (by simp [certificateSpans]) root.drop.inputPtr,
        single _ (by simp [certificateSpans]) root.drop.dataPtr,?_⟩
      · intro i
        exact cell (L.read.drops.directory,9) (by simp [certificateSpans])
          i.isLt (root.drop.args i)
      · rw [slice _ (by simp [certificateSpans])]; exact root.drop.index
    obtain ⟨w,b,v,placed,atBase,stop⟩ := moved.baseRows
    exact ⟨root.layout,read,drop,moved.keyDirectory,moved.keys,moved.drops,
      ⟨w,b,v,placed,by rw [atBase],stop⟩⟩
  · have fits : 12*(F).size+20 ≤ C.ordinary.slot.words := by
      change 12*(F).size+20 ≤ RamPairTreeBuild.arenaWords (F).size
      unfold RamPairTreeBuild.arenaWords
      have := (D).positive
      omega
    let a := slotSpan C.ordinary.slot
    have member : a ∈ certificateSpans B C A L K bases := by simp [a,certificateSpans]
    exact ⟨cell a member (by change 12*(F).size+12 < C.ordinary.slot.words; omega) ready.offsets.macroBase,
      cell a member (by change 12*(F).size+13 < C.ordinary.slot.words; omega) ready.offsets.minimum,
      cell a member (by change 12*(F).size+19 < C.ordinary.slot.words; omega) ready.offsets.header⟩

private def Covers (rows : List Span) (j : Nat) : Prop :=
  ∃ row ∈ rows, row.start ≤ j ∧ j < row.start+row.words

/-- The canonical eight retained ranges cover every lookup premise.
The descriptor, drop rows, weighted slices and tree window all lie
inside the final range. -/
theorem fromFloor_covers_certificate {floor bases mapsAt : Nat}
    (occupied : (F).size ≤ H.vertexCount+1)
    (columns : RamForestProgram.RawBuild.labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : mapsAt+18*(F).size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (capacity : floor+RamQuotientArena.extraWords (F).size ≤ workCap)
    (word : workCap < 2^bits) :
    let X := RamQuotientArena.fromFloor H (F) floor bases mapsAt large (D).positive
      occupied columns maps baseLo baseHi capacity word
    ∀ a ∈ certificateSpans B X.C X.A X.L X.K bases, ∀ j < a.2,
      Covers (lookupSpans X) (a.1+j) := by
  intro X a member j inside
  let n := (F).size
  let stop := floor+RamQuotientArena.extraWords n
  have covered (row : Span) (h : row ∈ lookupSpans X)
      (lo : row.start ≤ a.1+j) (hi : a.1+j < row.start+row.words) :
      Covers (lookupSpans X) (a.1+j) := ⟨row,h,lo,hi⟩
  have low (lo : 3 ≤ a.1+j) (hi : a.1+j < 22) :
      Covers (lookupSpans X) (a.1+j) :=
    covered ⟨3,19⟩ (by simp [lookupSpans]) lo hi
  have high (lo : floor ≤ a.1) (hi : a.1+a.2 ≤ stop) :
      Covers (lookupSpans X) (a.1+j) :=
    covered ⟨floor,RamQuotientArena.extraWords n⟩ (by simp [lookupSpans,n])
      (by change floor ≤ a.1+j; omega) (by change a.1+j < stop; omega)
  have direct (member : Span.mk a.1 a.2 ∈ lookupSpans X) :
      Covers (lookupSpans X) (a.1+j) :=
    covered ⟨a.1,a.2⟩ member (Nat.le_add_right _ _) (Nat.add_lt_add_left inside _)
  have dropDir : X.L.read.drops.directory = floor+21*n+8 := by
    change floor+4+5*n+4+16*n = floor+21*n+8
    omega
  have occDir : X.L.read.reads.directory = floor+21*n+17 := by
    change floor+4+5*n+4+16*n+9 = floor+21*n+17
    omega
  have weightedBase : X.C.weighted.base = floor+21*n+26 := by
    change floor+4+5*n+4+16*n+9+9 = floor+21*n+26
    omega
  have ordinaryBase : X.C.ordinary.base = X.C.weighted.base+RamWeightedSlices.totalWords n := rfl
  have board : X.L.read.reads.board.base.val = X.C.ordinary.base+RamPairTreeBuild.arenaWords n := rfl
  have boardEnd : X.L.read.reads.board.base.val+24 = stop := by
    rw [board,ordinaryBase,weightedBase]
    unfold stop RamQuotientArena.extraWords
    omega
  have searchBoard : X.L.recognition.search.board = X.L.read.reads.board := rfl
  have searchBase : X.L.recognition.search.window.base = X.C.ordinary.base := rfl
  have ordinaryEnd : X.C.ordinary.slot.base+X.C.ordinary.slot.words = X.L.read.reads.board.base.val := rfl
  have dropBase : X.L.read.drops.window.base = X.C.weighted.base := rfl
  have lowerBase : X.L.read.reads.lower.base = X.C.weighted.base+sliceWords n := rfl
  have upperBase : X.L.read.reads.upper.base = X.C.weighted.base+sliceWords n+sliceWords (4*n+1) := rfl
  have desc : X.K.descriptor = floor := rfl
  have rows : X.K.rows = floor+4 := rfl
  have readPin : X.L.recognition.search.pin.val = 7 := rfl
  have tree : X.A.tree.val = 7 := rfl
  have dropPin : X.L.read.drops.pin.val = 4 := rfl
  have dropPtr : X.L.read.drops.ptr.val = 21 := rfl
  have lowPin : X.L.read.reads.lowPin.val = 5 := rfl
  have highPin : X.L.read.reads.highPin.val = 6 := rfl
  have size := B.bases.size_data
  have room : floor+21*n+50 ≤ stop := by unfold stop RamQuotientArena.extraWords; omega
  simp only [certificateSpans, spans, packedSpans, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with ((h | h | h | h | h | h | h | h) | (h | h | h)) |
    (h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> subst a
  · exact direct (by simp [lookupSpans])
  · exact direct (by simp [lookupSpans])
  · exact direct (by simp [lookupSpans])
  · exact direct (by simp [lookupSpans])
  · exact direct (by simp [lookupSpans])
  · apply high
    · change floor ≤ X.K.descriptor
      omega
    · change X.K.descriptor+4 ≤ stop
      omega
  · apply high
    · change floor ≤ X.K.rows
      omega
    · change X.K.rows+5*n ≤ stop
      omega
  · exact covered ⟨bases,6*H.vertexCount⟩ (by simp [lookupSpans]) (Nat.le_add_right _ _)
      (by change bases+j < bases+6*H.vertexCount; change j < 6*B.bases.data.size at inside; omega)
  · have atHeader := X.queryHeader
    change j < 7 at inside
    apply low <;> omega
  · have atHeader := X.treePointer
    change j < 1 at inside
    apply low <;> omega
  · have atHeader := X.readPointer
    change j < 1 at inside
    apply low <;> omega
  · apply high
    · change floor ≤ X.L.recognition.search.window.base
      rw [searchBase,ordinaryBase,weightedBase]
      omega
    · have bound := X.beforeRecog.window
      rw [searchBoard] at bound
      change X.L.recognition.search.window.base+X.L.recognition.search.window.words ≤ stop
      omega
  · apply high
    · change floor ≤ X.L.read.drops.window.base
      rw [dropBase,weightedBase]
      omega
    · have bound := X.beforeRead.dropWin
      change X.L.read.drops.window.base+X.L.read.drops.window.words ≤ stop
      omega
  · apply high
    · change floor ≤ X.L.read.reads.lower.base
      rw [lowerBase,weightedBase]
      omega
    · have bound := X.beforeRead.lower
      change X.L.read.reads.lower.base+X.L.read.reads.lower.words ≤ stop
      omega
  · apply high
    · change floor ≤ X.L.read.reads.upper.base
      rw [upperBase,weightedBase]
      omega
    · have bound := X.beforeRead.upper
      change X.L.read.reads.upper.base+X.L.read.reads.upper.words ≤ stop
      omega
  · apply high
    · change floor ≤ X.C.ordinary.base
      rw [ordinaryBase,weightedBase]
      omega
    · change X.C.ordinary.slot.base+X.C.ordinary.slot.words ≤ stop
      omega
  · have atHeader := X.countAt
    change j < 1 at inside
    apply low <;> omega
  · change j < 1 at inside
    apply low <;> omega
  · change j < 1 at inside
    apply low <;> omega
  · change j < 1 at inside
    apply low <;> omega
  · change j < 1 at inside
    apply low <;> omega
  · change j < 1 at inside
    apply low <;> omega
  · change j < 1 at inside
    apply low <;> omega
  · apply high
    · change floor ≤ X.L.read.drops.directory
      omega
    · change X.L.read.drops.directory+9 ≤ stop
      omega
  · apply high
    · change floor ≤ X.L.read.reads.directory
      omega
    · change X.L.read.reads.directory+9 ≤ stop
      omega

/-- Agreement with the zero-filled logical memory is derived directly
from the relocated representation's read relation. -/
private theorem completion_retains (physical source : Array (Word bits)) (rows : List Span)
    (base : Nat) (view : RetainedView source physical base rows)
    {j : Nat} (inside : j < source.size) (covered : Covers rows j) :
    (initialQueryMemory physical rows base source.size)[j]? = source[j]? := by
  obtain ⟨address,found⟩ := retainedAddress_of_covered (base := base) covered
  have read := view j address found
  rw [Array.getElem?_eq_getElem inside] at read
  have inModel : j < (initialQueryMemory physical rows base source.size).size := by
    simpa [initialQueryMemory] using inside
  rw [Array.getElem?_eq_getElem inModel]
  simp [initialQueryMemory,initialQueryWord,found,read]

/-- A relocated retained bank reconstructs the entire local lookup
certificate, including the zero-filled scratch view. -/
theorem prepared_of_retained {floor bases mapsAt : Nat}
    (occupied : (F).size ≤ H.vertexCount+1)
    (columns : RamForestProgram.RawBuild.labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : mapsAt+18*(F).size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (capacity : floor+RamQuotientArena.extraWords (F).size ≤ workCap)
    (word : workCap < 2^bits) :
    let X := RamQuotientArena.fromFloor H (F) floor bases mapsAt large (D).positive
      occupied columns maps baseLo baseHi capacity word
    ∀ {wide : 16 < 2^bits} {fitD : sliceWords (F).size < 2^bits}
      {fitO : sliceWords (4*(F).size+1) < 2^bits} {s t : State M} {top base : Nat}
      {data : Array (Word bits)},
      Prepared B X.C X.A X.L X.K wide fitD fitO top bases s →
      RetainedView s.data data base (lookupSpans X) →
      t.data = initialQueryMemory data (lookupSpans X) base workCap →
      Prepared B X.C X.A X.L X.K wide fitD fitO top bases t := by
  intro X wide fitD fitO s t top base data ready pack memory
  apply prepared_of_agreement B X.layout ready
  intro a member j fit
  have covered := fromFloor_covers_certificate B occupied columns maps baseLo baseHi capacity word a member j fit
  have witness := covered
  obtain ⟨row,hr,_,endBefore⟩ := witness
  have dirs : X.L.read.drops.directory ≤ workCap := by
    have bound := X.L.read.drops.dirFit
    omega
  have room := lookupSpans_before X dirs capacity row hr
  have sourceSize : s.data.size = workCap := s.data_size
  have recover := completion_retains data s.data (lookupSpans X) base pack (j := a.1+j)
    (by omega) covered
  rw [sourceSize] at recover
  exact memory.symm ▸ recover

open QueryCompile
open ExitMap.Retention (RankBound)

section PhysicalQuery

variable {physicalCap : Nat} {hp : physicalCap ≤ 2^bits}
local notation "Physical" => queryLayout bits inputCap physicalCap hi hp

/-- The logical start is a proof view of the physical query state. The
compiled query allocates only its fixed log in the actual arena. -/
private def logicalStart (Q : QueryArena physicalCap) (physical : State Physical) : State M where
  regs := Array.ofFn (fun i : Fin 16 => reg physical (queryReg i))
  data := initialQueryMemory physical.data Q.rows Q.packedV workCap
  pc := 0
  regs_size := Array.size_ofFn
  data_size := Array.size_ofFn

private theorem logicalStart_regs (Q : QueryArena physicalCap) (physical : State Physical)
    (i : Fin 16) :
    reg (logicalStart (hw := hw) Q physical) i = reg physical (queryReg i) := by
  change (Array.ofFn (fun r : Fin 16 => reg physical (queryReg r)))[i.val] = _
  simp

private theorem logicalStart_image (Q : QueryArena physicalCap) (physical : State Physical)
    (i : Fin 15) :
    (image (logicalStart (hw := hw) Q physical)).reg i =
      (reg physical (queryReg ⟨i.val,Nat.lt_trans i.isLt (by decide : 15 < 16)⟩)).val := by
  exact congrArg Fin.val (logicalStart_regs Q physical ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩)

/-- Query a serialized owner at its shared-arena address. The retained
view suffices for the lookup proof and the answer is in physical registers. -/
theorem run_retained_lookup {floor bases mapsAt : Nat}
    (occupied : (F).size ≤ H.vertexCount+1)
    (columns : RamForestProgram.RawBuild.labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : mapsAt+18*(F).size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (capacity : floor+RamQuotientArena.extraWords (F).size ≤ workCap)
    (logicalWord : workCap < 2^bits) (word : physicalCap < 2^bits)
    (wide : 28 < 2^bits)
    (fitD : sliceWords (F).size < 2^bits) (fitO : sliceWords (4*(F).size+1) < 2^bits)
    (input : Input Physical) (Q : QueryArena physicalCap) (physical : State Physical)
    (cut : CutPair H) (ordered : cut.fst < cut.snd) (y : Vertex H)
    {top : Nat} (bounds : ∀ z, RankBound top ((O).entering z).2)
    {s : State M}
    (budget : Q.limit = 6489) (pc : physical.pc = 0)
    (table : (reg physical logTable).val = Q.logStart+2*Q.limit)
    (limit : (reg physical logEnd).val = Q.logStart+2*Q.limit)
    (values : (reg physical logValues).val = Q.logStart+3*Q.limit)
    (descriptor : (reg physical packedTable).val = Q.packedD)
    (packed : (reg physical packedValues).val = Q.packedV)
    (desc : Descriptors physical.data Q.packedD Q.rows) :
    let X := RamQuotientArena.fromFloor H (F) floor bases mapsAt large (D).positive
      occupied columns maps baseLo baseHi capacity logicalWord
    let small := Nat.lt_trans (by decide : 16 < 28) wide
    Prepared B X.C X.A X.L X.K small fitD fitO top bases s →
    Q.rows = lookupSpans X → RetainedView s.data physical.data Q.packedV Q.rows →
    (reg physical (queryReg 4)).val = X.L.recognition.ranks →
    (reg physical (queryReg 5)).val = X.L.recognition.labels →
    (reg physical (queryReg 6)).val = cut.fst.val → (reg physical (queryReg 7)).val = cut.snd.val →
    (reg physical (queryReg 8)).val = X.L.recognition.search.records →
    (reg physical (queryReg 11)).val = y.val →
      let source := (RamPairQuerySetup.lookup (hi := hi) (hw := hw) X.L
        ⟨X.A.args,X.A.tree⟩ (D).positive wide logicalWord).code
      let program := compile (hi := hi) (hw := hp) small source
      ∃ (result : State Physical) (logical : State M) (log : List (QueryPatch bits))
        (work : Nat) (states : List (State Physical)),
        work ≤ 6489*(10*6489+112) ∧ log.length ≤ 6489 ∧
        run program input work physical = some ⟨result,work⟩ ∧
        SuccessfulTrace program input physical states ⟨result,work⟩ ∧
        tracePeakWords input states = footprint Physical ∧
        (∀ i : Fin 16, reg result (queryReg i) = reg logical i) ∧
        RamQuotientReader.Answer B cut y top logical ∧
        (∀ j, j < Q.logStart ∨ Q.logStart+3*Q.limit ≤ j → result.data[j]? = physical.data[j]?) := by
  intro X small ready rows view rankBase labelBase left right rawRecords target source program
  let start := logicalStart (hw := hw) Q physical
  have completed : Prepared B X.C X.A X.L X.K small fitD fitO top bases start :=
    prepared_of_retained B occupied columns maps baseLo baseHi capacity logicalWord ready
      (rows ▸ view) (by change initialQueryMemory physical.data Q.rows Q.packedV workCap = _; rw [rows])
  have sim : QuerySim Q small (Phase.initial start) physical [] :=
    initialQuerySim Q small (Phase.initial start) physical rfl pc
      (fun i => (logicalStart_regs Q physical i).symm)
      table limit values descriptor packed desc rfl
  obtain ⟨keyFit,sitesFit⟩ := X.query_fits logicalWord
  let logicalInput : Input M := ⟨input.words,input.size_eq⟩
  exact run_compiled_lookup B Q wide logicalWord fitD fitO logicalInput completed cut ordered y bounds
    X.descriptorRoom X.dropKeys keyFit sitesFit
    ((logicalStart_image Q physical 4).trans rankBase) ((logicalStart_image Q physical 5).trans labelBase)
    ((logicalStart_image Q physical 6).trans left) ((logicalStart_image Q physical 7).trans right)
    ((logicalStart_image Q physical 8).trans rawRecords) ((logicalStart_image Q physical 11).trans target)
    input rfl sim budget word

open _root_.EX24.PreStep (boundedJumpParent)
open RamDataSliceAdapter (liftReg)

/-- The second lookup of Lemma 5.2 uses the same bank and scratch
reservation. It returns the first drop edge for each endpoint. -/
theorem run_retained_drops {floor bases mapsAt : Nat}
    (occupied : (F).size ≤ H.vertexCount+1)
    (columns : RamForestProgram.RawBuild.labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : mapsAt+18*(F).size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (capacity : floor+RamQuotientArena.extraWords (F).size ≤ workCap)
    (logicalWord : workCap < 2^bits) (word : physicalCap < 2^bits)
    (wide : 16 < 2^bits)
    (fitD : sliceWords (F).size < 2^bits) (fitO : sliceWords (4*(F).size+1) < 2^bits)
    (input : Input Physical) (Q : QueryArena physicalCap) (physical : State Physical)
    {cut : CutPair H} (a c : Fin (F).size)
    (key : (buildProperLossForest H rank).nodeKey? ((D).image a) = some cut)
    (path : IsForestAncestor (boundedJumpParent B.decoded.valid) a c)
    {s : State M} {top : Nat}
    (budget : Q.limit = 6489) (pc : physical.pc = 0)
    (table : (reg physical logTable).val = Q.logStart+2*Q.limit)
    (limit : (reg physical logEnd).val = Q.logStart+2*Q.limit)
    (values : (reg physical logValues).val = Q.logStart+3*Q.limit)
    (descriptor : (reg physical packedTable).val = Q.packedD)
    (packed : (reg physical packedValues).val = Q.packedV)
    (desc : Descriptors physical.data Q.packedD Q.rows) :
    let X := RamQuotientArena.fromFloor H (F) floor bases mapsAt large (D).positive
      occupied columns maps baseLo baseHi capacity logicalWord
    Prepared B X.C X.A X.L X.K wide fitD fitO top bases s →
    Q.rows = lookupSpans X → RetainedView s.data physical.data Q.packedV Q.rows →
    (reg physical (queryReg (liftReg 10))).val = a.val →
    (reg physical (queryReg (liftReg 11))).val = c.val →
    (reg physical (queryReg (liftReg 9))).val = X.L.read.drops.directory →
    (reg physical (queryReg (liftReg 7))).val = X.L.read.drops.records →
    let source := (RamDecodeDrops.decode (hi := hi) (hw := hw) X.L.read.drops
      X.L.read.dropKeys (D).positive wide logicalWord).code
    let program := compile (hi := hi) (hw := hp) wide source
    ∃ (result : State Physical) (log : List (QueryPatch bits)) (work : Nat) (states : List (State Physical)),
      work ≤ 6489*(10*6489+112) ∧ log.length ≤ 6489 ∧
      run program input work physical = some ⟨result,work⟩ ∧
      SuccessfulTrace program input physical states ⟨result,work⟩ ∧
      tracePeakWords input states = footprint Physical ∧
      RamDecodeDrops.Result (D) cut.fst a c ((reg result (queryReg (liftReg 8))).val) ∧
      RamDecodeDrops.Result (D) cut.snd a c ((reg result (queryReg (liftReg 9))).val) ∧
      (∀ j, j < Q.logStart ∨ Q.logStart+3*Q.limit ≤ j → result.data[j]? = physical.data[j]?) := by
  intro X ready rows view ra rc rd rr source program
  let start := logicalStart (hw := hw) Q physical
  have completed : Prepared B X.C X.A X.L X.K wide fitD fitO top bases start :=
    prepared_of_retained B occupied columns maps baseLo baseHi capacity logicalWord ready
      (rows ▸ view) (by change initialQueryMemory physical.data Q.rows Q.packedV workCap = _; rw [rows])
  have sim : QuerySim Q wide (Phase.initial start) physical [] :=
    initialQuerySim Q wide (Phase.initial start) physical rfl pc
      (fun i => (logicalStart_regs Q physical i).symm)
      table limit values descriptor packed desc rfl
  obtain ⟨keyFit,sitesFit⟩ := X.query_fits logicalWord
  let logicalInput : Input M := ⟨input.words,input.size_eq⟩
  have read (i : Fin 16) := congrArg Fin.val (logicalStart_regs (hw := hw) Q physical i)
  obtain ⟨logical,oldWork,_,bound,ran,_,_,_,answerLeft,answerRight⟩ :=
    completed.run_drops B wide logicalWord fitD fitO logicalInput a c key path X.dropKeys keyFit sitesFit
      ((read _).trans ra) ((read _).trans rc) ((read _).trans rd) ((read _).trans rr)
  have safe : oldWork ≤ Q.limit := by omega
  obtain ⟨result,log,work,states,time,space,runPhysical,trace,peak,same,frame⟩ :=
    run_compiled_query Q wide source logicalInput input rfl ran sim safe word
  have resultAt (i : Fin 15) :
      (reg result (queryReg (liftReg i))).val = (image logical).reg i :=
    congrArg Fin.val (same.registers (liftReg i))
  exact ⟨result,log,work,states,budget ▸ time,budget ▸ space,runPhysical,trace,peak,
    resultAt 8 ▸ answerLeft,resultAt 9 ▸ answerRight,frame⟩

end PhysicalQuery

end PaperB.StaticLookup.RamOwnerRetention
