module

public import PaperB.RamOwnerPrefixSources
public import PaperB.RamOwnerExitStage

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

namespace PaperB.StaticLookup.RamOwnerSourceCopy

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)
open RamOwnerRetention (Span Descriptors PackedAt payloadWords packLookup run_packPhases)
open RamOwnerPrefixSources (Sources)
open RamLadder (atCell)
open RetainedProperLoss (WordColumns packWordColumns)
open RamForestProgram.Finish (packedPayload)
open LabelledQuotient
open ForestHead (Vertex)
open RamExitFamilyLoop (wordCols_sizes)
open RamQuotientEmitter
open RamFamilyForestLoop (countingSortedArcs countingSortedArcs_length ramQuotient_arcCount_eq)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- Absolute source spans for the forest and the three emitted columns.
The empty rows let this use the verified eight-span copier. -/
def rows (forest words src head tail arcs : Nat) : List Span :=
  [⟨forest,words⟩,⟨src,arcs⟩,⟨head,arcs⟩,⟨tail,arcs⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]

private theorem row_words (forest words src head tail arcs : Nat) :
    payloadWords (rows forest words src head tail arcs) = words+3*arcs := by
  simp only [rows,payloadWords]
  omega

/-- Recover the forest copy length from the live dictionary row count,
local quotient size, and forest node count. -/
def forestWords (dictionary vertices nodes : Nat) : Nat :=
  3*dictionary+3*vertices+2*nodes+3

theorem packed_forestWords {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {p : ForestDictionary.Rows H} {data : Array (Vertex H)} {sizeData : data.size = H.vertexCount}
    {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
    (reader : OrderedReaderResult p data sizeData rank large) (width : 1+18*H.vertexCount < 2^bits) :
    let w := packWordColumns reader width
    w.wordCount = forestWords (((w.dictionary[0]?).map Fin.val).getD 0) H.vertexCount reader.out.tables.next := by
  intro w
  obtain ⟨dict,left,right,labels,entry,stop,_⟩ := wordCols_sizes reader width
  change w.dictionary.size = 1+3*((w.dictionary[0]?).map Fin.val).getD 0 at dict
  unfold WordColumns.wordCount forestWords
  rw [dict,left,right,labels,entry,stop]
  omega

def measureOps (wide : 3 < 2^bits) : List (Op bits) :=
  [.read 12 6,.add 13 12 12,.add 12 12 13,
   .add 13 5 5,.add 13 13 5,.add 12 12 13,
   .add 13 11 11,.add 12 12 13,.constant 13 ⟨3,wide⟩,.add 12 12 13]

private def descriptorOps (wide : 3 < 2^bits) : List (Op bits) :=
  [.copy 4 0,.constant 13 ⟨0,Nat.lt_trans (by decide) wide⟩,
   .constant 14 ⟨1,Nat.lt_trans (by decide) wide⟩] ++
   ([(6,12),(7,10),(8,10),(9,10),(13,13),(13,13),(13,13),(13,13)] :
      List (Fin 15 × Fin 15)).flatMap fun (source,len) =>
    [.store 4 source,.add 4 4 14,.store 4 len,.add 4 4 14]

private def prepare (wide : 3 < 2^bits) : Phase M :=
  opsPhase (measureOps wide ++ descriptorOps wide)

/-- Prepare the four live copy descriptors, then copy their payload into
a contiguous range in the owner workspace. -/
def program (wide : 3 < 2^bits) : Phase M :=
  (prepare wide).link (packLookup (Nat.lt_trans (by decide : 1 < 3) wide))

private theorem fits_append (x y : List (Op bits)) (I : Image)
    (front : Fits workCap x I) (back : Fits workCap y (eval x I)) : Fits workCap (x ++ y) I := by
  induction x generalizing I with
  | nil => exact back
  | cons a as ih => exact ⟨front.1,ih _ front.2 back⟩

theorem measure_fits (wide : 3 < 2^bits) (I : Image) {D : Nat}
    (header : I.cell (I.reg 6) = some D) (loc : I.reg 6 < workCap)
    (fits : forestWords D (I.reg 5) (I.reg 11) < 2^bits) :
    Fits workCap (measureOps wide) I := by
  unfold forestWords at fits
  simp [measureOps,Fits,Op.fits,Op.eval,Image.setReg,header] <;> omega

theorem measured (wide : 3 < 2^bits) (I : Image) {D : Nat}
    (header : I.cell (I.reg 6) = some D) :
    (eval (measureOps wide) I).reg 12 = forestWords D (I.reg 5) (I.reg 11) := by
  simp [measureOps,eval,Op.eval,Image.setReg,forestWords,header] <;> omega

theorem measure_keeps (wide : 3 < 2^bits) (I : Image) (r : Fin 15)
    (a : r ≠ 12) (b : r ≠ 13) :
    (eval (measureOps wide) I).reg r = I.reg r := by
  simp [measureOps,eval,Op.eval,Image.setReg,a,b]

private def ImageRows (I : Image) (base : Nat) : List Span → Prop
  | [] => True
  | a :: rest => I.cell base = some a.start ∧ I.cell (base+1) = some a.words ∧
    ImageRows I (base+2) rest

private theorem write_fits (wide : 3 < 2^bits) (I : Image)
    (room : I.reg 0+16 ≤ workCap) (word : workCap < 2^bits) :
    Fits workCap (descriptorOps wide) I := by
  simp [descriptorOps,Fits,Op.fits,Op.eval,Image.setReg,Image.setCell] <;> omega

private theorem written (wide : 3 < 2^bits) (I : Image) :
    ImageRows (eval (descriptorOps wide) I) (I.reg 0)
      (rows (I.reg 6) (I.reg 12) (I.reg 7) (I.reg 8) (I.reg 9) (I.reg 10)) := by
  simp [descriptorOps,eval,Op.eval,Image.setReg,Image.setCell,ImageRows,rows,Nat.add_assoc] <;> omega

private theorem write_frame (wide : 3 < 2^bits) (I : Image) (j : Nat)
    (outside : j < I.reg 0 ∨ I.reg 0+16 ≤ j) :
    (eval (descriptorOps wide) I).cell j = I.cell j := by
  have ne (i : Nat) (inside : i < 16) : j ≠ I.reg 0+i := by omega
  have first : j ≠ I.reg 0 := by omega
  simp [descriptorOps,eval,Op.eval,Image.setReg,Image.setCell,Nat.add_assoc,ne,first]

private theorem rows_real {s : State M} {base : Nat} {plan : List Span}
    (ready : ImageRows (image s) base plan) : Descriptors s.data base plan := by
  induction plan generalizing base with
  | nil => trivial
  | cons a rest ih => exact ⟨ready.1,ready.2.1,ih ready.2.2⟩

/-- Copy the prefix sources from their graph addresses using the live
reader outputs. All writes are within the descriptor table or the
allocated destination range. -/
theorem run_copy (wide : 3 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (start : State M) {table dst forest src head tail arcs n nodes D : Nat}
    (sources : Sources (image start) forest nodes src head tail arcs)
    (nAt : (image start).reg 5 = n)
    (tableAt : (image start).reg 0 = table) (dstAt : (image start).reg 2 = dst)
    (header : atCell start.data forest D)
    (tableBefore : table+16 ≤ dst)
    (forestBefore : forest+forestWords D n nodes ≤ table)
    (arcBefore : src+arcs ≤ table ∧ head+arcs ≤ table ∧ tail+arcs ≤ table)
    (fits : dst+forestWords D n nodes+3*arcs ≤ workCap) :
    let bytes := forestWords D n nodes+3*arcs
    let work := 6*bytes+135
    ∃ t, run (program (hi := hi) (hw := hw) wide).code input work (Phase.initial start) = some ⟨t,work⟩ ∧
      PackedAt start.data t.data dst (rows forest (forestWords D n nodes) src head tail arcs) ∧
      (∀ j : Nat, (j < table ∨ table+16 ≤ j) → (j < dst ∨ dst+bytes ≤ j) →
        t.data[j]? = start.data[j]?) := by
  intro bytes work
  let I := image start
  let J := eval (measureOps wide) I
  have root : I.cell (I.reg 6) = some D := by rw [sources.forestAt]; exact header
  have length : J.reg 12 = forestWords D n nodes := by
    rw [measured wide I root,nAt,sources.nodesAt]
  have keep (r : Fin 15) (a : r ≠ 12) (b : r ≠ 13) : J.reg r = I.reg r :=
    measure_keeps wide I r a b
  have keepTable : J.reg 0 = table := (keep 0 (by decide) (by decide)).trans tableAt
  have keepDest : J.reg 2 = dst := (keep 2 (by decide) (by decide)).trans dstAt
  have tableRoom : table+16 ≤ workCap := by omega
  have safeMeasure := measure_fits wide I root
    (by rw [sources.forestAt]; exact Nat.lt_of_lt_of_le (by omega) tableRoom)
    (by rw [nAt,sources.nodesAt]; omega)
  have safeWrite := write_fits wide J (by rwa [keepTable]) word
  obtain ⟨middle,first,result⟩ := run_ops input start (measureOps wide ++ descriptorOps wide)
    (fits_append _ _ I safeMeasure safeWrite)
  have same : image middle = eval (descriptorOps wide) J := result.trans List.foldl_append
  have tableWritten := written wide J
  rw [← same,keepTable,length,keep 6 (by decide) (by decide),sources.forestAt,
    keep 7 (by decide) (by decide),sources.srcAt,keep 8 (by decide) (by decide),sources.headAt,
    keep 9 (by decide) (by decide),sources.tailAt,keep 10 (by decide) (by decide),sources.arcsAt] at tableWritten
  let plan := rows forest (forestWords D n nodes) src head tail arcs
  have descriptors : Descriptors middle.data table plan := rows_real tableWritten
  have planWords : payloadWords plan = bytes := row_words _ _ _ _ _ _
  have planLen : plan.length = 8 := rfl
  have before (a : Span) (member : a ∈ plan) : a.start+a.words ≤ table := by
    simp only [plan,rows,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega
  have cursor : (image middle).reg 0 = table := by rw [same]; exact keepTable
  have output : (image middle).reg 2 = dst := by rw [same]; exact keepDest
  have held (j : Nat) (outside : j < table ∨ table+16 ≤ j) : middle.data[j]? = start.data[j]? := by
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    change (image middle).cell j = I.cell j
    rw [same]
    exact write_frame wide J j (by rwa [keepTable])
  obtain ⟨out,copied,staged,frame⟩ := run_packPhases (Nat.lt_trans (by decide : 1 < 3) wide) word input middle plan
    cursor output descriptors (by rwa [planLen]) (fun a mem => Nat.le_trans (before a mem) (by omega))
    (by rw [planWords]; dsimp only [bytes]; omega)
  rw [planLen,planWords] at copied
  rw [planWords] at frame
  obtain ⟨t,_,_,data,ran,_,_⟩ := run_linked_pair (prepare wide)
    (packLookup (hi := hi) (hw := hw) (Nat.lt_trans (by decide : 1 < 3) wide)).code
    (Nat.zero_lt_of_lt (packLookup (hi := hi) (hw := hw) (Nat.lt_trans (by decide : 1 < 3) wide)).haltFits) first copied
  refine ⟨t,?_,?_,?_⟩
  · have total : (measureOps wide ++ descriptorOps wide).length+1+(6*bytes+11*8+1) = work := by
      change 46+6*bytes+11*8+1 = 6*bytes+135
      omega
    rw [← total]
    exact ran
  · rw [data]
    exact staged.source_keep before (fun j smaller => held j (.inl smaller))
  · intro j keepTableCell keepDestCell
    rw [data,frame j keepDestCell,held j keepTableCell]

/-- Shift only the target of the copy to the owner workspace view.
The source addresses still refer to the original graph memory. -/
theorem local_packed {before after : Array (Word bits)} {base addr cap : Nat}
    (plan : List Span) (fit : base+cap ≤ after.size)
    (room : addr+payloadWords plan ≤ cap)
    (copied : PackedAt before after (base+addr) plan) :
    PackedAt before (after.extract base (base+cap)) addr plan := by
  induction plan generalizing addr with
  | nil => trivial
  | cons a rest ih =>
    constructor
    · intro j inside
      have useful : addr+j < cap := by simp only [payloadWords] at room; omega
      rw [Array.getElem?_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left, ite_eq_left useful]
      simpa only [Nat.add_assoc] using copied.1 j inside
    · have fits : addr+a.words+payloadWords rest ≤ cap := by
        simp only [payloadWords] at room
        omega
      exact ih fits (by rw [← Nat.add_assoc]; exact copied.2)

/-- Recover the precise forest and arc inputs consumed by the exit
stage from the four packed spans in the local workspace. -/
theorem local_columns {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {mem : Array (Word bits)} {treeBase : Nat}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    (w : WordColumns bits) {before localData : Array (Word bits)}
    {localForest forest src head tail : Nat}
    (copied : PackedAt before localData localForest
      (rows forest w.wordCount src head tail (S.ramQuotient d).arcCount))
    (forestWordsAt : ∀ k < w.wordCount, before[forest+k]? = (packedPayload w)[k]?)
    (arcsAt : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1+(S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell before (src+k) a.srcLocal ∧ atCell before (head+k) a.headLocal ∧ atCell before (tail+k) a.tailEntry) :
    let m := (S.ramQuotient d).arcCount
    let localSrc := localForest+w.wordCount
    let localHead := localSrc+m
    let localTail := localHead+m
    (∀ k < w.wordCount, localData[localForest+k]? = (packedPayload w)[k]?) ∧
    ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1+(S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell localData (localSrc+k) a.srcLocal ∧
        atCell localData (localHead+k) a.headLocal ∧ atCell localData (localTail+k) a.tailEntry := by
  intro m localSrc localHead localTail
  rcases copied with ⟨forestCopy,sourceCopy,headCopy,tailCopy,_⟩
  refine ⟨fun k hk => (forestCopy k hk).trans (forestWordsAt k hk),?_⟩
  intro k hk a
  have inside : k < m := by rw [show m = (S.emittedArcs d).length from ramQuotient_arcCount_eq S d]; exact hk
  obtain ⟨srcAt,headAt,tailAt⟩ := arcsAt k hk
  have srcEq : localData[localSrc+k]? = before[src+k]? := sourceCopy k inside
  have headEq : localData[localHead+k]? = before[head+k]? := headCopy k inside
  have tailEq : localData[localTail+k]? = before[tail+k]? := tailCopy k inside
  exact ⟨(congrArg (Option.map Fin.val) srcEq).trans srcAt,
    (congrArg (Option.map Fin.val) headEq).trans headAt,
    (congrArg (Option.map Fin.val) tailEq).trans tailAt⟩

local notation "Graph" => (Layout.mk 17 inputCap workCap hi hw)

/-- Install the source copy in the graph program and return actual
owner-relative columns for the existing exit-staging routine. -/
theorem run_in_graph (wide : 3 < 2^bits) (word : workCap < 2^bits)
    (input : Input Graph) (s : State Graph) {loop : Program Graph} {entry continuation : Nat}
    {table localForest workBase ownerCap forest src head tail arcs n nodes D : Nat}
    (installed : RamOwnerReturn.Installed
      (RamOwnerPrefixSources.graphCode (program (hi := hi) (hw := hw) wide).code)
      loop entry continuation)
    (pc : s.pc = entry)
    (sources : Sources (RamOwnerPrefixSources.graphImage s) forest nodes src head tail arcs)
    (nAt : (RamOwnerPrefixSources.graphImage s).reg 5 = n)
    (tableAt : (RamOwnerPrefixSources.graphImage s).reg 0 = table)
    (dstAt : (RamOwnerPrefixSources.graphImage s).reg 2 = workBase+localForest)
    (header : atCell s.data forest D)
    (tableBefore : table+16 ≤ workBase+localForest)
    (forestBefore : forest+forestWords D n nodes ≤ table)
    (arcBefore : src+arcs ≤ table ∧ head+arcs ≤ table ∧ tail+arcs ≤ table)
    (owned : workBase+ownerCap ≤ workCap)
    (room : localForest+forestWords D n nodes+3*arcs ≤ ownerCap) :
    let words := forestWords D n nodes
    let work := 6*(words+3*arcs)+135
    ∃ (t : State Graph), Steps loop input work s t ∧ t.pc = continuation ∧
      PackedAt s.data (t.data.extract workBase (workBase+ownerCap)) localForest
        (rows forest words src head tail arcs) ∧
      (∀ j : Nat, (j < table ∨ table+16 ≤ j) →
        (j < workBase+localForest ∨ workBase+localForest+words+3*arcs ≤ j) →
        t.data[j]? = s.data[j]?) ∧ reg t 16 = reg s 16 := by
  intro words work
  let native := RamOwnerPrefixSources.graphSnapshot s
  let projected : Input M := ⟨input.words,input.size_eq⟩
  have fits : workBase+localForest+forestWords D n nodes+3*arcs ≤ workCap := by omega
  obtain ⟨finished,ran,copied,frame⟩ := run_copy wide word projected native sources nAt tableAt dstAt
    header (by omega) forestBefore arcBefore fits
  obtain ⟨t,steps,next,_,data,scratch⟩ :=
    RamOwnerPrefixSources.run_native_in_graph input s installed pc ran
  have inside : workBase+ownerCap ≤ t.data.size := by rw [t.data_size]; exact owned
  have localFits : localForest+payloadWords (rows forest words src head tail arcs) ≤ ownerCap := by
    rw [row_words]; dsimp only [words]; omega
  have copies : PackedAt s.data t.data (workBase+localForest) (rows forest words src head tail arcs) := by
    rw [data]; exact copied
  refine ⟨t,steps,next,local_packed _ inside localFits copies,?_,scratch⟩
  intro j keepTable keepWorkspace
  rw [data]
  exact frame j keepTable (by dsimp only [words] at keepWorkspace ⊢; omega)

end PaperB.StaticLookup.RamOwnerSourceCopy
