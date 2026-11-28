module

public import PaperB.RamOwnerReaderEntry
public import PaperB.RamOwnerSourceControls

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamOwnerSourceTrace

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamOwnerReturn (Installed returningBlock installed_append)
open RamOwnerPrefixSources (PackedFrom graphCode graphImage)
open RamOwnerExitEntry (Control ControlsAt SavedAt)
open RamOwnerCallEntry (LookupResumeRow)
open RamOwnerSourceCopy (forestWords packed_forestWords local_columns)
open RamOwnerSourceControls (raw_vertex_cell)
open RamForestProgram.RawBuild (RawQuotientInput rawWorkCap)
open RamForestProgram.Finish (packedPrefix packedPayload)
open RetainedProperLoss (WordColumns)
open RamLadder (atCell)
open RamQuotientEmitter
open RamFamilyForestLoop (forestArenaBase countingSortedArcs countingSortedArcs_length ramQuotient_arcCount_eq)
open RamPrefixAndForestLoop (loopBaseOf emitBaseOf OwnerForestPackedRecord)
open RamExitFamilyLoop (wordCols_sizes)
open LabelledQuotient

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "Graph" => (Layout.mk 17 inputCap workCap hi hw)

private theorem packed_header {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {w : WordColumns bits} {mem : Array (Word bits)} {forest : Nat}
    (packedForm : PackedFrom H w)
    (words : ∀ k < w.wordCount, mem[forest+k]? = (packedPayload w)[k]?) :
    let D := ((w.dictionary[0]?).map Fin.val).getD 0
    atCell mem forest D ∧ w.wordCount = forestWords D H.vertexCount w.entry.size := by
  obtain ⟨p,order,size,rank,large,reader,width,rfl⟩ := packedForm
  intro D
  let w := RetainedProperLoss.packWordColumns reader width
  obtain ⟨dictionary,_,_,_,entry,_,_⟩ := wordCols_sizes reader width
  have dictionarySize : w.dictionary.size = 1+3*D := dictionary
  have dictPos : 0 < w.dictionary.size := by rw [dictionarySize]; omega
  have lengthPos : 0 < w.wordCount := by unfold WordColumns.wordCount; omega
  have first : (packedPayload w)[0]? = w.dictionary[0]? := by
    simp only [packedPayload,packedPrefix]
    repeat' rw [Array.getElem?_append_left
      (by first | exact dictPos | simp only [Array.size_append] <;> omega)]
  have head : atCell mem forest D := by
    unfold atCell
    rw [← Nat.add_zero forest,words 0 lengthPos,first]
    change (w.dictionary[0]?).map Fin.val = some (((w.dictionary[0]?).map Fin.val).getD 0)
    rw [Array.getElem?_eq_getElem dictPos]
    rfl
  have sizes := packed_forestWords reader width
  change w.wordCount = forestWords D H.vertexCount reader.out.tables.next at sizes
  exact ⟨head,by rwa [entry]⟩

/-- Read the actual prefix forest and emitter ranges, publish the exit
controls, and stage those same words in one owner workspace. -/
theorem run_source_trace (input : Input Graph) (s : State Graph) {loop : Program Graph}
    {entry readerEntry controlEntry copyEntry continuation prefixCap forestUsed : Nat}
    (wide : 37 < 2^bits) (word : workCap < 2^bits) (prefixFits : prefixCap ≤ workCap)
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {mem : Array (Word bits)} {treeBase : Nat}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    (budget : 512*(g.vertexCount+g.arcCount+1) ≤ prefixCap) (pc : s.pc = entry)
    (nAt : (graphImage s).reg 1 = g.vertexCount) (mAt : (graphImage s).reg 2 = g.arcCount)
    (ownerAt : (graphImage s).reg 4 = d.val)
    (row : Control workCap) (saved : LookupResumeRow workCap) (copyTable : Word bits)
    (preparation : RamOwnerReturn.Installed
      (graphCode (RamOwnerReaderEntry.program (hi := hi) (hw := hw)
        ⟨loopBaseOf prefixCap,by unfold loopBaseOf RamBuildPrefix.prefixQuarter; omega⟩
        ⟨emitBaseOf prefixCap,by unfold emitBaseOf RamBuildPrefix.prefixQuarter; omega⟩ wide).code)
      loop entry readerEntry)
    (reader : RamOwnerReturn.Installed
      (RamOwnerPrefixSources.graphProgram (hi := hi) (hw := hw) (Nat.lt_trans (by decide : 4 < 37) wide))
      loop readerEntry controlEntry)
    (controls : RamOwnerReturn.Installed
      (graphCode (RamOwnerSourceControls.program (hi := hi) (hw := hw) row saved copyTable
        (Nat.lt_trans (by decide : 17 < 37) wide)).code) loop controlEntry copyEntry)
    (copier : RamOwnerReturn.Installed
      (graphCode (RamOwnerSourceCopy.program (hi := hi) (hw := hw)
        (Nat.lt_trans (by decide : 3 < 37) wide)).code) loop copyEntry continuation)
    (large : 3 ≤ 1+(S.childSlice d).length)
    (packed : OwnerForestPackedRecord S d (loopBaseOf prefixCap)
      g.vertexCount g.arcCount forestUsed s.data)
    (offsets : ∀ j ≤ dense.length, atCell s.data (emitBaseOf prefixCap+2*g.vertexCount+j) (qStartFn S j))
    {cursor cap inputBase rawIn rawWork : Nat} {rawHi : rawIn ≤ 2^bits} {rawHw : rawWork ≤ 2^bits}
    (rawInput : Input (RamForestProgram.layout bits rawIn rawWork rawHi rawHw))
    (raw : RawQuotientInput rawInput (S.ramQuotient d))
    (inputWords : ∀ j < rawIn, s.data[inputBase+j]? = rawInput.words[j]?)
    (savedWords : SavedAt s.data saved cursor cap inputBase)
    (inputFit : inputBase < workCap) (cursorFits : cursor ≤ workCap) (available : cap ≤ cursor)
    (room : rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount+
      (1+18*(S.ramQuotient d).vertexCount)+3*(S.ramQuotient d).arcCount ≤ cap)
    (rowBefore : row.base+3 ≤ copyTable.val)
    (tableBefore : copyTable.val+16 ≤ cursor-cap)
    (forestBefore : forestArenaBase (loopBaseOf prefixCap) g.vertexCount g.arcCount+forestUsed ≤ row.base)
    (emitterBefore : emitBaseOf prefixCap+3*g.vertexCount+3*g.arcCount+1 ≤ row.base)
    (arcWords : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1+(S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      let src := emitBaseOf prefixCap+3*g.vertexCount+1+qStartFn S d.val
      atCell s.data (src+k) a.srcLocal ∧ atCell s.data (src+g.arcCount+k) a.headLocal ∧
        atCell s.data (src+2*g.arcCount+k) a.tailEntry) :
    let H := S.ramQuotient d
    let offset := rawWorkCap H.vertexCount H.arcCount
    ∃ (t : State Graph) (w : WordColumns bits),
      let area := w.wordCount+3*H.arcCount
      let localData := t.data.extract (cursor-cap) (cursor-cap+cap)
      let localSrc := offset+w.wordCount
      let localHead := localSrc+H.arcCount
      let localTail := localHead+H.arcCount
      Steps loop input (45+(40+(6*area+135))) s t ∧ t.pc = continuation ∧
      PackedFrom H w ∧ ControlsAt t.data row offset w.wordCount g.vertexCount ∧
      (∀ j < w.wordCount, localData[offset+j]? = (packedPayload w)[j]?) ∧
      (∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
        let a := (countingSortedArcs (1+(S.childSlice d).length) (S.emittedArcs d))[k]'(by
          rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
        atCell localData (localSrc+k) a.srcLocal ∧ atCell localData (localHead+k) a.headLocal ∧
          atCell localData (localTail+k) a.tailEntry) ∧
      (∀ j : Nat, (j < row.base ∨ row.base+3 ≤ j) → (j < copyTable.val ∨ copyTable.val+16 ≤ j) →
        (j < cursor-cap+offset ∨ cursor-cap+offset+area ≤ j) → t.data[j]? = s.data[j]?) := by
  intro H offset
  obtain ⟨u,forest,w,readTrace,next,source,global,serialized,packedForm,within,words,readFrame⟩ :=
    RamOwnerReaderEntry.run_read input s wide word prefixFits S d budget pc nAt mAt ownerAt
      preparation reader large packed offsets
  let src := emitBaseOf prefixCap+3*g.vertexCount+1+qStartFn S d.val
  let D := ((w.dictionary[0]?).map Fin.val).getD 0
  have memory : u.data = s.data := Array.ext_getElem? readFrame
  obtain ⟨dictionary,length⟩ := packed_header packedForm words
  change atCell u.data forest D at dictionary
  change w.wordCount = forestWords D H.vertexCount w.entry.size at length
  have rawHeader : atCell s.data inputBase H.vertexCount := raw_vertex_cell rawInput raw inputWords
  have sourceSpace : rawWorkCap H.vertexCount H.arcCount+forestWords D H.vertexCount w.entry.size+
      3*H.arcCount ≤ cap := by
    rw [← length]
    have small : w.wordCount ≤ 1+18*H.vertexCount := serialized.wordCount_le
    change rawWorkCap H.vertexCount H.arcCount+(1+18*H.vertexCount)+3*H.arcCount ≤ cap at room
    omega
  have forestEnd : forest+forestWords D H.vertexCount w.entry.size ≤ row.base := by
    rw [← length]
    exact Nat.le_trans within forestBefore
  have used : qStartFn S d.val+H.arcCount ≤ g.arcCount := by
    have endBound := qStartFn_le_arcCount S (d.val+1)
    rw [qStartFn_succ S d.isLt] at endBound
    exact (ramQuotient_arcCount_eq S d).symm ▸ endBound
  have arcsEnd : src+H.arcCount ≤ row.base ∧ src+g.arcCount+H.arcCount ≤ row.base ∧
      src+2*g.arcCount+H.arcCount ≤ row.base := by
    dsimp only [src]
    omega
  obtain ⟨t,copyTrace,last,ready,copied,frame⟩ :=
    RamOwnerSourceControls.run_prepare_and_copy input u row saved copyTable
      (Nat.lt_trans (by decide : 17 < 37) wide) word controls copier next source global
      (memory.symm ▸ savedWords) (memory.symm ▸ rawHeader) dictionary inputFit cursorFits available
      sourceSpace rowBefore tableBefore forestEnd arcsEnd
  rw [← length] at copyTrace ready copied frame
  have exactWords (j : Nat) (inside : j < w.wordCount) : s.data[forest+j]? = (packedPayload w)[j]? :=
    (readFrame _).symm.trans (words j inside)
  rw [memory] at copied
  obtain ⟨forestLocal,arcLocal⟩ := local_columns S d w copied exactWords arcWords
  exact ⟨t,w,readTrace.append copyTrace,last,packedForm,ready,forestLocal,arcLocal,
    fun j a b c => (frame j a b c).trans (readFrame j)⟩

private def attach (before phase : Program Graph) : Program Graph :=
  before ++ returningBlock phase before.size (before.size+phase.size)

private theorem attach_size (before phase : Program Graph) :
    (attach before phase).size = before.size+phase.size := by
  simp [attach,returningBlock]

/-- Append the four source phases, with each halt returning to the
start of the following phase. The owner ROM can follow the result. -/
def assemble (before preparation reader controls copier : Program Graph) : Program Graph :=
  attach (attach (attach (attach before preparation) reader) controls) copier

theorem assemble_installed (before preparation reader controls copier after : Program Graph)
    (more : 0 < after.size) :
    let code := assemble before preparation reader controls copier ++ after
    let start := before.size
    let read := start+preparation.size
    let control := read+reader.size
    let copy := control+controls.size
    let next := copy+copier.size
    Installed preparation code start read ∧ Installed reader code read control ∧
      Installed controls code control copy ∧ Installed copier code copy next := by
  let first := attach before preparation
  let second := attach first reader
  let third := attach second controls
  let rest1 := returningBlock reader first.size (first.size+reader.size)
  let rest2 := returningBlock controls second.size (second.size+controls.size)
  let rest3 := returningBlock copier third.size (third.size+copier.size)
  let code := assemble before preparation reader controls copier ++ after
  have firstSize : first.size = before.size+preparation.size := attach_size _ _
  have secondSize : second.size = before.size+preparation.size+reader.size := by
    calc second.size = first.size+reader.size := attach_size _ _
         _ = _ := by rw [firstSize]
  have thirdSize : third.size = before.size+preparation.size+reader.size+controls.size := by
    calc third.size = second.size+controls.size := attach_size _ _
         _ = _ := by rw [secondSize]
  have eqA : code = first ++ (rest1 ++ rest2 ++ rest3 ++ after) := by
    change (((first ++ rest1) ++ rest2) ++ rest3) ++ after = _
    simp only [Array.append_assoc]
  have eqB : code = second ++ (rest2 ++ rest3 ++ after) := by
    change ((second ++ rest2) ++ rest3) ++ after = _
    simp only [Array.append_assoc]
  have eqC : code = third ++ (rest3 ++ after) := by
    change (third ++ rest3) ++ after = _
    rw [Array.append_assoc]
  have a : Installed preparation code before.size (before.size+preparation.size) := by
    rw [eqA]
    exact installed_append before preparation _ _ (by simp only [Array.size_append]; omega)
  have b : Installed reader code first.size (first.size+reader.size) := by
    rw [eqB]
    exact installed_append first reader _ _ (by simp only [Array.size_append]; omega)
  have c : Installed controls code second.size (second.size+controls.size) := by
    rw [eqC]
    exact installed_append second controls _ _ (by simp only [Array.size_append]; omega)
  have d : Installed copier code third.size (third.size+copier.size) :=
    installed_append third copier after (third.size+copier.size) (by omega)
  exact ⟨a,firstSize ▸ b,secondSize ▸ c,thirdSize ▸ d⟩

private def prepareCode {prefixCap : Nat} (prefixFits : prefixCap ≤ workCap)
    (word : workCap < 2^bits) (wide : 37 < 2^bits) : Program Graph :=
  graphCode (RamOwnerReaderEntry.program
    ⟨loopBaseOf prefixCap,by unfold loopBaseOf RamBuildPrefix.prefixQuarter; omega⟩
    ⟨emitBaseOf prefixCap,by unfold emitBaseOf RamBuildPrefix.prefixQuarter; omega⟩ wide).code

private def readerCode (wide : 37 < 2^bits) : Program Graph :=
  RamOwnerPrefixSources.graphProgram (Nat.lt_trans (by decide : 4 < 37) wide)

private def controlCode (row : Control workCap) (saved : LookupResumeRow workCap)
    (copyTable : Word bits) (wide : 37 < 2^bits) : Program Graph :=
  graphCode (RamOwnerSourceControls.program row saved copyTable (Nat.lt_trans (by decide : 17 < 37) wide)).code

private def copyCode (wide : 37 < 2^bits) : Program Graph :=
  graphCode (RamOwnerSourceCopy.program (Nat.lt_trans (by decide : 3 < 37) wide)).code

/-- The source portion of an owner iteration, ready to append to the
main graph prefix and before the existing owner ROM. -/
def program (before : Program Graph) {prefixCap : Nat}
    (prefixFits : prefixCap ≤ workCap) (word : workCap < 2^bits) (wide : 37 < 2^bits)
    (row : Control workCap) (saved : LookupResumeRow workCap) (copyTable : Word bits) : Program Graph :=
  assemble before (prepareCode prefixFits word wide) (readerCode wide)
    (controlCode row saved copyTable wide) (copyCode wide)

theorem program_installed (before after : Program Graph) {prefixCap : Nat}
    (prefixFits : prefixCap ≤ workCap) (word : workCap < 2^bits) (wide : 37 < 2^bits)
    (row : Control workCap) (saved : LookupResumeRow workCap) (copyTable : Word bits) (more : 0 < after.size) :
    let preparation := prepareCode (hi := hi) (hw := hw) prefixFits word wide
    let reader := readerCode (hi := hi) (hw := hw) wide
    let controls := controlCode (hi := hi) (hw := hw) row saved copyTable wide
    let copier := copyCode (hi := hi) (hw := hw) wide
    let code := program before prefixFits word wide row saved copyTable ++ after
    let entry := before.size
    let read := entry+preparation.size
    let control := read+reader.size
    let copy := control+controls.size
    let next := copy+copier.size
    Installed preparation code entry read ∧ Installed reader code read control ∧
      Installed controls code control copy ∧ Installed copier code copy next :=
  assemble_installed before _ _ _ _ after more

end PaperB.StaticLookup.RamOwnerSourceTrace
