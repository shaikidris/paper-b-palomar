module

public import PaperB.RamExitFamilyStaged
public import PaperB.RamOwnerRetention

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamOwnerExitStage

open Machine (Word)
open RamProgram RamProgram.FixedROM RamProgram.ExitSummaryBuild
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image)
open RamOwnerRetention (Span Descriptors PackedAt payloadWords packLookup run_packPhases)
open RamForestProgram.Finish (packedPayload)
open RamQuotientEmitter
open RamExitFamilyLoop (exitBuildInput_of_staged wordCols_sizes payload_field_slices ramQuotient_vertexCount_le)
open RamFamilyForestLoop (ramQuotient_arcCount_eq countingSortedArcs countingSortedArcs_length)
open RamLadder (atCell)
open LabelledQuotient
open ForestHead (Vertex)
open RetainedProperLoss (WordColumns packWordColumns)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- The eight input columns in the exit builder's prescribed order.
The unused tail of a backing endpoint column is omitted. -/
def spans (w : WordColumns bits) (base n nodes arcs src head tailRank : Nat) : List Span :=
  let left := base+w.dictionary.size
  let right := left+w.back.tagAndFirst.size
  let labels := right+w.back.second.size
  let entry := labels+w.labels.size
  let stop := entry+w.entry.size
  [⟨labels,n⟩,⟨left,nodes⟩,⟨right,nodes⟩,⟨entry,nodes⟩,⟨stop,nodes⟩,
   ⟨src,arcs⟩,⟨head,arcs⟩,⟨tailRank,arcs⟩]

private theorem span_words (w : WordColumns bits) (base n nodes arcs src head tailRank : Nat) :
    payloadWords (spans w base n nodes arcs src head tailRank) = n+4*nodes+3*arcs := by
  simp only [spans,payloadWords]
  omega

private def inputView {inCap exitCap : Nat} {inFit : inCap ≤ 2^bits} {exitFit : exitCap ≤ 2^bits}
    (s : State M) (base : Nat) (fit : base+inCap ≤ workCap) :
    Input (RamForestProgram.layout bits inCap exitCap inFit exitFit) :=
  ⟨s.data.extract base (base+inCap),
    by
      have size : s.data.size = workCap := s.data_size
      rw [Array.size_extract,size,Nat.min_eq_left fit,Nat.add_sub_cancel_left]⟩

/-- The same eight-span RAM copier used for owner retention stages a
forest's five columns and the three emitted arc columns. The already
written header and the source ranges remain available after staging. -/
theorem run_stage {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    {p : ForestDictionary.Rows (S.ramQuotient d)}
    {data : Array (Vertex (S.ramQuotient d))} {sizeData : data.size = (S.ramQuotient d).vertexCount}
    {rank : Vertex (S.ramQuotient d) → Nat} {large : 3 ≤ (S.ramQuotient d).vertexCount}
    (reader : OrderedReaderResult p data sizeData rank large)
    (width : 1+18*(S.ramQuotient d).vertexCount < 2^bits)
    (wide : 1 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (start : State M)
    {inCap exitCap : Nat} {inFit : inCap ≤ 2^bits} {exitFit : exitCap ≤ 2^bits}
    {base forestBase table arcSrc arcHead arcTail : Nat}
    (cursor : (image start).reg 0 = table) (dst : (image start).reg 2 = base+4)
    (inputRoom : base+inCap ≤ workCap)
    (header : atCell start.data base (S.ramQuotient d).vertexCount ∧
      atCell start.data (base+1) (S.ramQuotient d).arcCount ∧
      atCell start.data (base+2) reader.out.tables.next ∧
      atCell start.data (base+3) g.vertexCount)
    (space : 4+(S.ramQuotient d).vertexCount+4*reader.out.tables.next+
      3*(S.ramQuotient d).arcCount ≤ inCap)
    (forestFit : forestBase+(packWordColumns reader width).wordCount ≤ start.data.size)
    (forestWords : ∀ j < (packWordColumns reader width).wordCount,
      start.data[forestBase+j]? = (packedPayload (packWordColumns reader width))[j]?)
    (arcWords : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let ea := (countingSortedArcs (1+(S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell start.data (arcSrc+k) ea.srcLocal ∧
      atCell start.data (arcHead+k) ea.headLocal ∧
      atCell start.data (arcTail+k) ea.tailEntry)
    (descriptors : Descriptors start.data table
      (spans (packWordColumns reader width) forestBase (S.ramQuotient d).vertexCount
        reader.out.tables.next (S.ramQuotient d).arcCount arcSrc arcHead arcTail))
    (tableBefore : table+16 ≤ base+4)
    (sourcesBefore : ∀ a ∈ spans (packWordColumns reader width) forestBase (S.ramQuotient d).vertexCount
      reader.out.tables.next (S.ramQuotient d).arcCount arcSrc arcHead arcTail, a.start+a.words ≤ base+4) :
    let body := (S.ramQuotient d).vertexCount+4*reader.out.tables.next+3*(S.ramQuotient d).arcCount
    let work := 6*body+89
    ∃ (t : State M) (staged : Input (RamForestProgram.layout bits inCap exitCap inFit exitFit)),
      run (packLookup (hi := hi) (hw := hw) wide).code input work (Phase.initial start) = some ⟨t,work⟩ ∧
      (∀ j < inCap, t.data[base+j]? = staged.words[j]?) ∧
      ExitBuildInput staged (S.ramQuotient d) reader (RamStaticReaderBridge.denseRank S) g.vertexCount ∧
      (∀ j, j < base+4 ∨ base+4+body ≤ j → t.data[j]? = start.data[j]?) := by
  intro body work
  let n := (S.ramQuotient d).vertexCount
  let N := reader.out.tables.next
  let m := (S.ramQuotient d).arcCount
  let w := packWordColumns reader width
  let rows := spans w forestBase n N m arcSrc arcHead arcTail
  have rowsLen : rows.length = 8 := rfl
  have bodyLen : payloadWords rows = body := span_words w forestBase n N m arcSrc arcHead arcTail
  change 4+n+4*N+3*m ≤ inCap at space
  have size : 4+body ≤ inCap := by
    change 4+(n+4*N+3*m) ≤ inCap
    simpa only [Nat.add_assoc] using space
  have destRoom : base+4+payloadWords rows ≤ workCap := by
    rw [bodyLen, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left size base) inputRoom
  have bounds : table+2*rows.length ≤ base+4 := by rw [rowsLen]; exact tableBefore
  obtain ⟨t,ran,packed,frame⟩ := run_packPhases wide word input start rows cursor dst descriptors
    bounds sourcesBefore destRoom
  rw [bodyLen,rowsLen] at ran
  rw [bodyLen] at frame
  let staged := inputView (inFit := inFit) (exitFit := exitFit) t base inputRoom
  have view (j : Nat) (inside : j < inCap) : t.data[base+j]? = staged.words[j]? := by
    change _ = (t.data.extract base (base+inCap))[j]?
    have size : t.data.size = workCap := t.data_size
    rw [Array.getElem?_extract,size,Nat.min_eq_left inputRoom,Nat.add_sub_cancel_left,
      ite_eq_left inside]
  have mapped (j : Nat) (inside : j < inCap) :
      (staged.words[j]?).map Fin.val = (t.data[base+j]?).map Fin.val :=
    congrArg (Option.map Fin.val) (view j inside).symm
  have headWord (i : Nat) (small : i < 4) {v : Nat}
      (before : atCell start.data (base+i) v) :
      (staged.words[i]?).map Fin.val = some v :=
    (mapped i (by omega)).trans
      ((congrArg (Option.map Fin.val) (frame _ (.inl (by omega)))).trans before)
  obtain ⟨_,leftSize,rightSize,labelSize,entrySize,stopSize,nodes⟩ := wordCols_sizes reader width
  obtain ⟨leftWords,rightWords,labelWords,entryWords,stopWords⟩ :=
    payload_field_slices w forestFit forestWords
  obtain ⟨labels,left,right,entry,stop,sources,heads,tails,_⟩ := packed
  refine ⟨t,staged,ran,view,?_,frame⟩
  refine exitBuildInput_of_staged S d reader (hWidth := width) staged space
    (ramQuotient_vertexCount_le S d) (headWord 0 (by decide) header.1)
    (headWord 1 (by decide) header.2.1) (headWord 2 (by decide) header.2.2.1)
    (headWord 3 (by decide) header.2.2.2) ?_ ?_ ?_ ?_ ?_ ?_
  · intro y
    have h := y.isLt
    rw [mapped _ (by omega), show base+(4+y.val) = base+4+y.val by omega]
    exact congrArg (Option.map Fin.val) ((labels _ h).trans (labelWords _ (labelSize.symm ▸ h)))
  · intro u
    have h := u.isLt
    rw [mapped _ (by omega), show base+(4+n+u.val) = base+4+n+u.val by omega]
    exact congrArg (Option.map Fin.val)
      ((left _ h).trans (leftWords _ (leftSize.symm ▸ Nat.lt_of_lt_of_le h nodes)))
  · intro u
    have h := u.isLt
    rw [mapped _ (by omega), show base+(4+n+N+u.val) = base+4+n+N+u.val by omega]
    exact congrArg (Option.map Fin.val)
      ((right _ h).trans (rightWords _ (rightSize.symm ▸ Nat.lt_of_lt_of_le h nodes)))
  · intro u
    have h := u.isLt
    rw [mapped _ (by omega), show base+(4+n+2*N+u.val) = base+4+n+N+N+u.val by omega]
    exact congrArg (Option.map Fin.val) ((entry _ h).trans (entryWords _ (entrySize.symm ▸ h)))
  · intro u
    have h := u.isLt
    rw [mapped _ (by omega), show base+(4+n+3*N+u.val) = base+4+n+N+N+N+u.val by omega]
    exact congrArg (Option.map Fin.val) ((stop _ h).trans (stopWords _ (stopSize.symm ▸ h)))
  · intro k hk
    have arcCount : m = (S.emittedArcs d).length := ramQuotient_arcCount_eq S d
    have h : k < m := arcCount.symm ▸ hk
    obtain ⟨src,head,tail⟩ := arcWords k hk
    refine ⟨?_,?_,?_⟩
    · rw [mapped _ (by omega), show base+(4+n+4*N+k) = base+4+n+N+N+N+N+k by omega]
      exact (congrArg (Option.map Fin.val) (sources _ h)).trans src
    · rw [mapped _ (by omega), show base+(4+n+4*N+(S.emittedArcs d).length+k) =
        base+4+n+N+N+N+N+m+k by omega]
      exact (congrArg (Option.map Fin.val) (heads _ h)).trans head
    · rw [mapped _ (by omega), show base+(4+n+4*N+2*(S.emittedArcs d).length+k) =
        base+4+n+N+N+N+N+m+m+k by omega]
      exact (congrArg (Option.map Fin.val) (tails _ h)).trans tail

end PaperB.StaticLookup.RamOwnerExitStage
