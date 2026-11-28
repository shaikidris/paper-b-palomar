module

public import PaperB.RamOwnerExitStage

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

namespace PaperB.StaticLookup.RamOwnerExitSetup

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Image Op Fits eval)
open RamLadder (atCell)
open RamOwnerRetention (Span Descriptors packLookup)
open RamOwnerExitStage (spans run_stage)
open RamProgram.ExitSummaryBuild (ExitBuildInput)
open RamForestProgram.Finish (packedPayload packedPrefix)
open RamQuotientEmitter
open RamFamilyForestLoop (countingSortedArcs countingSortedArcs_length ramQuotient_arcCount_eq)
open RamExitFamilyLoop (wordCols_sizes)
open ForestHead (Vertex)
open LabelledQuotient
open RetainedProperLoss (WordColumns packWordColumns)

variable {bits inputCap workCap : Nat} {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- Runtime coordinates and dimensions the graph loop supplies before
preparing the exit input and its range descriptors. -/
structure Registers (s : State M)
    (table base n m N global forest src head tailRank : Nat) : Prop where
  tableAt : (image s).reg 0 = table
  verticesAt : (image s).reg 1 = n
  inputAt : (image s).reg 2 = base
  arcsAt : (image s).reg 3 = m
  nodesAt : (image s).reg 4 = N
  globalAt : (image s).reg 5 = global
  forestAt : (image s).reg 6 = forest
  srcAt : (image s).reg 7 = src
  headAt : (image s).reg 8 = head
  tailAt : (image s).reg 9 = tailRank

/-- The four consecutive header words read by the exit summary. -/
def Header (mem : Array (Word bits)) (base n m N global : Nat) : Prop :=
  atCell mem base n ∧ atCell mem (base+1) m ∧
    atCell mem (base+2) N ∧ atCell mem (base+3) global

private def geometry (wide : 1 < 2^bits) : List (Op bits) :=
  [.read 10 6, .add 11 10 10, .add 10 10 11, .add 10 10 6,
   .constant 6 ⟨1,wide⟩, .add 10 10 6,
   .add 11 1 6, .add 12 10 11, .add 13 12 11, .add 14 13 1, .add 11 14 4]

private def headerOps (bits : Nat) : List (Op bits) :=
  [1,3,4,5].flatMap fun r => [.store 2 r, .add 2 2 6]

private def descriptorOps (bits : Nat) : List (Op bits) :=
  [.copy 5 0] ++
    ([(13,1),(10,4),(12,4),(14,4),(11,4),(7,3),(8,3),(9,3)] :
      List (Fin 15 × Fin 15)).flatMap
      (fun (a,n) => [.store 0 a, .add 0 0 6, .store 0 n, .add 0 0 6]) ++
    [.copy 0 5]

/-- Compute the five forest offsets using the stored dictionary size,
write the input header and the eight range descriptors, and position both
copy cursors. -/
def prepare (wide : 1 < 2^bits) : Phase M :=
  opsPhase (geometry wide ++ headerOps bits ++ descriptorOps bits)

private theorem eval_append (first last : List (Op bits)) (I : Image) :
    eval (first ++ last) I = eval last (eval first I) :=
  List.foldl_append

private theorem fits_append (first last : List (Op bits)) (I : Image)
    (front : Fits workCap first I) (back : Fits workCap last (eval first I)) :
    Fits workCap (first ++ last) I := by
  induction first generalizing I with
  | nil => exact back
  | cons op rest ih => exact ⟨front.1, ih _ front.2 back⟩

private theorem geometry_fits (wide : 1 < 2^bits) (I : Image) {D : Nat}
    (dictionary : I.cell (I.reg 6) = some D)
    (forestIn : I.reg 6 < workCap)
    (endpoints : I.reg 6+3*D+1+2*(I.reg 1+1)+I.reg 1+I.reg 4 < 2^bits) :
    Fits workCap (geometry wide) I := by
  simp [geometry,Fits,Op.fits,Op.eval,Image.setReg,dictionary] <;> omega

private theorem geometry_values (wide : 1 < 2^bits) (I : Image) {D : Nat}
    (dictionary : I.cell (I.reg 6) = some D) :
    let G := eval (geometry wide) I
    let b := I.reg 6+3*D+1
    let right := b+(I.reg 1+1)
    let labels := right+(I.reg 1+1)
    let entry := labels+I.reg 1
    G.reg 6 = 1 ∧ G.reg 10 = b ∧ G.reg 12 = right ∧ G.reg 13 = labels ∧
      G.reg 14 = entry ∧ G.reg 11 = entry+I.reg 4 ∧
      (∀ r : Fin 15, r ≠ 6 → r.val < 10 → G.reg r = I.reg r) ∧ G.cell = I.cell := by
  have same (r : Fin 15) (different : r ≠ 6) (low : r.val < 10) :
      (eval (geometry wide) I).reg r = I.reg r := by
    have n10 : r ≠ 10 := by intro h; rw [h] at low; contradiction
    have n11 : r ≠ 11 := by intro h; rw [h] at low; contradiction
    have n12 : r ≠ 12 := by intro h; rw [h] at low; contradiction
    have n13 : r ≠ 13 := by intro h; rw [h] at low; contradiction
    have n14 : r ≠ 14 := by intro h; rw [h] at low; contradiction
    simp [geometry,eval,Op.eval,Image.setReg,different,n10,n11,n12,n13,n14]
  refine ⟨?_,?_,?_,?_,?_,?_,same,rfl⟩ <;>
    simp [geometry,eval,Op.eval,Image.setReg,dictionary] <;> omega

private theorem header_fits (I : Image) (one : I.reg 6 = 1)
    (room : I.reg 2+4 ≤ workCap) (word : workCap < 2^bits) :
    Fits workCap (headerOps bits) I := by
  simp [headerOps,Fits,Op.fits,Op.eval,Image.setCell,Image.setReg,one] <;> omega

private theorem header_registers (I : Image) (one : I.reg 6 = 1) :
    let J := eval (headerOps bits) I
    J.reg 2 = I.reg 2+4 ∧ (∀ r : Fin 15, r ≠ 2 → J.reg r = I.reg r) := by
  simp [headerOps,eval,Op.eval,Image.setCell,Image.setReg,one,Nat.add_assoc]
  intro r h
  simp [h]

private theorem header_written (I : Image) (one : I.reg 6 = 1) :
    let J := eval (headerOps bits) I
    J.cell (I.reg 2) = some (I.reg 1) ∧ J.cell (I.reg 2+1) = some (I.reg 3) ∧
      J.cell (I.reg 2+2) = some (I.reg 4) ∧ J.cell (I.reg 2+3) = some (I.reg 5) := by
  simp [headerOps,eval,Op.eval,Image.setCell,Image.setReg,one,Nat.add_assoc]

private theorem header_frame (I : Image) (one : I.reg 6 = 1) (j : Nat)
    (outside : j < I.reg 2 ∨ I.reg 2+4 ≤ j) : (eval (headerOps bits) I).cell j = I.cell j := by
  have other (k : Nat) (within : k < 4) : j ≠ I.reg 2+k := by omega
  have first : j ≠ I.reg 2 := by omega
  simp [headerOps,eval,Op.eval,Image.setCell,Image.setReg,one,Nat.add_assoc,other,first]

private theorem descriptor_fits (I : Image) (one : I.reg 6 = 1)
    (room : I.reg 0+16 ≤ workCap) (word : workCap < 2^bits) :
    Fits workCap (descriptorOps bits) I := by
  simp [descriptorOps,Fits,Op.fits,Op.eval,Image.setCell,Image.setReg,one] <;> omega

private def ImageDescriptors (I : Image) (base : Nat) : List Span → Prop
  | [] => True
  | a::as => I.cell base = some a.start ∧ I.cell (base+1) = some a.words ∧
      ImageDescriptors I (base+2) as

private theorem descriptor_written (I : Image) (one : I.reg 6 = 1) :
    let J := eval (descriptorOps bits) I
    J.reg 0 = I.reg 0 ∧ J.reg 2 = I.reg 2 ∧
    ImageDescriptors J (I.reg 0)
      [⟨I.reg 13,I.reg 1⟩,⟨I.reg 10,I.reg 4⟩,⟨I.reg 12,I.reg 4⟩,
       ⟨I.reg 14,I.reg 4⟩,⟨I.reg 11,I.reg 4⟩,
       ⟨I.reg 7,I.reg 3⟩,⟨I.reg 8,I.reg 3⟩,⟨I.reg 9,I.reg 3⟩] := by
  simp [descriptorOps,eval,Op.eval,Image.setCell,Image.setReg,ImageDescriptors,one,Nat.add_assoc]

private theorem descriptor_frame (I : Image) (one : I.reg 6 = 1) (j : Nat)
    (outside : j < I.reg 0 ∨ I.reg 0+16 ≤ j) :
    (eval (descriptorOps bits) I).cell j = I.cell j := by
  have other (k : Nat) (within : k < 16) : j ≠ I.reg 0+k := by omega
  have first : j ≠ I.reg 0 := by omega
  simp [descriptorOps,eval,Op.eval,Image.setCell,Image.setReg,one,Nat.add_assoc,other,first]

private theorem descriptors_of_image (s : State M) (rows : List Span) (base : Nat)
    (found : ImageDescriptors (image s) base rows) : Descriptors s.data base rows := by
  induction rows generalizing base with
  | nil => exact True.intro
  | cons a as ih => exact ⟨found.1, found.2.1, ih _ found.2.2⟩

/-- The preparation costs 53 instructions and one halt. It changes only
the four header words and sixteen descriptor words. -/
theorem run_prepare (wide : 1 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (start : State M) (w : WordColumns bits)
    {table base n m N global forest src head tailRank D : Nat}
    (args : Registers start table base n m N global forest src head tailRank)
    (dictionary : atCell start.data forest D) (dictionarySize : w.dictionary.size = 1+3*D)
    (leftSize : w.back.tagAndFirst.size = n+1) (rightSize : w.back.second.size = n+1)
    (labelSize : w.labels.size = n) (entrySize : w.entry.size = N)
    (forestBefore : forest+w.wordCount ≤ table) (tableBefore : table+16 ≤ base)
    (headerFits : base+4 ≤ workCap) :
    ∃ t, run (prepare (hi := hi) (hw := hw) wide).code input 54 (Phase.initial start) = some ⟨t,54⟩ ∧
      Header t.data base n m N global ∧ Descriptors t.data table (spans w forest n N m src head tailRank) ∧
      (image t).reg 0 = table ∧ (image t).reg 2 = base+4 ∧
      (∀ j, (j < table ∨ table+16 ≤ j) → (j < base ∨ base+4 ≤ j) → t.data[j]? = start.data[j]?) := by
  obtain ⟨tab,vertices,inBase,arcs,nodes,total,packed,sources,heads,tails⟩ := args
  let I := image start
  let G := eval (geometry wide) I
  let J := eval (headerOps bits) G
  have count : I.cell (I.reg 6) = some D := by rw [packed]; exact dictionary
  have below : I.reg 6 < workCap := by rw [packed]; omega
  have endFit : I.reg 6+3*D+1+2*(I.reg 1+1)+I.reg 1+I.reg 4 < 2^bits := by
    rw [packed,vertices,nodes]
    unfold WordColumns.wordCount at forestBefore
    omega
  have fitsG := geometry_fits wide I count below endFit
  obtain ⟨one,left,right,labels,entry,stop,kept,cell⟩ := geometry_values wide I count
  have low (r : Fin 15) (different : r ≠ 6) (below : r.val < 10) : G.reg r = I.reg r :=
    kept r different below
  have Gbase : G.reg 2 = base := (low 2 (by decide) (by decide)).trans inBase
  have Gtable : G.reg 0 = table := (low 0 (by decide) (by decide)).trans tab
  have fitsH := header_fits G one (Gbase.symm ▸ headerFits) word
  obtain ⟨into,regH⟩ := header_registers G one
  have Jtable : J.reg 0 = table := (regH 0 (by decide)).trans Gtable
  have Jone : J.reg 6 = 1 := (regH 6 (by decide)).trans one
  have fitsD := descriptor_fits J Jone (by rw [Jtable]; omega) word
  have fits := fits_append (geometry wide ++ headerOps bits) (descriptorOps bits) I
    (fits_append (geometry wide) (headerOps bits) I fitsG fitsH)
    (by rw [eval_append]; exact fitsD)
  obtain ⟨t,ran,effect⟩ := run_ops input start _ fits
  change image t = eval (geometry wide ++ headerOps bits ++ descriptorOps bits) I at effect
  rw [eval_append,eval_append] at effect
  change image t = eval (descriptorOps bits) J at effect
  have cellFrame (j : Nat) (outside : j < table ∨ table+16 ≤ j) :
      (image t).cell j = J.cell j := by rw [effect, descriptor_frame J Jone j (by rwa [Jtable])]
  obtain ⟨h0,h1,h2,h3⟩ := header_written G one
  rw [Gbase,low 1 (by decide) (by decide),vertices] at h0
  rw [Gbase,low 3 (by decide) (by decide),arcs] at h1
  rw [Gbase,low 4 (by decide) (by decide),nodes] at h2
  rw [Gbase,low 5 (by decide) (by decide),total] at h3
  have header : Header t.data base n m N global :=
    ⟨(cellFrame _ (.inr (by omega))).trans h0,
      (cellFrame _ (.inr (by omega))).trans h1,
      (cellFrame _ (.inr (by omega))).trans h2,
      (cellFrame _ (.inr (by omega))).trans h3⟩
  obtain ⟨cursor,destination,found⟩ := descriptor_written J Jone
  have same (r : Fin 15) (different : r ≠ 2) : J.reg r = G.reg r := regH r different
  rw [← effect,Jtable] at found
  simp only [same 13 (by decide),same 1 (by decide),same 10 (by decide),same 4 (by decide),
    same 12 (by decide),same 14 (by decide),same 11 (by decide),same 7 (by decide),
    same 3 (by decide),same 8 (by decide),same 9 (by decide)] at found
  rw [labels,left,right,entry,stop,packed,vertices,nodes,
    low 1 (by decide) (by decide),vertices,
    low 4 (by decide) (by decide),nodes,low 3 (by decide) (by decide),arcs,
    low 7 (by decide) (by decide),sources,low 8 (by decide) (by decide),heads,
    low 9 (by decide) (by decide),tails] at found
  have tableRows : Descriptors t.data table (spans w forest n N m src head tailRank) := by
    apply descriptors_of_image
    simpa only [spans,dictionarySize,leftSize,rightSize,labelSize,entrySize,
      Nat.add_assoc,Nat.add_comm 1 (3*D)] using found
  refine ⟨t,ran,header,tableRows,?_,?_,?_⟩
  · rw [effect,cursor,Jtable]
  · rw [effect,destination,into,Gbase]
  · intro j tabOutside headOutside
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    exact (cellFrame j tabOutside).trans
      ((header_frame G one j (by rwa [Gbase])).trans (congrFun cell j))


/-- Prepare the owner header and copy all eight columns in one fixed
program, with the same input register convention as `prepare`. -/
def stageFromRegisters (wide : 1 < 2^bits) : Phase M :=
  (prepare wide).link (packLookup wide)

private theorem fits_before_table (w : WordColumns bits)
    {forest n N m src head tailRank table : Nat}
    (leftSize : w.back.tagAndFirst.size = n+1) (rightSize : w.back.second.size = n+1)
    (labelSize : w.labels.size = n) (entrySize : w.entry.size = N) (stopSize : w.stop.size = N)
    (nodes : N ≤ n+1) (forestFit : forest+w.wordCount ≤ table)
    (srcFit : src+m ≤ table) (headFit : head+m ≤ table) (tailFit : tailRank+m ≤ table) :
    ∀ a ∈ spans w forest n N m src head tailRank, a.start+a.words ≤ table := by
  intro a mem
  simp only [spans,List.mem_cons,List.not_mem_nil,or_false] at mem
  unfold WordColumns.wordCount at forestFit
  rcases mem with eq | eq | eq | eq | eq | eq | eq | eq <;> subst a <;> dsimp <;> omega

/-- Build the staged exit input from live forest and emitted arc words.
The header and descriptor premises of the copier are supplied by the
first phase of this very trace. -/
theorem run_stage_from_registers {mem : Array (Word bits)} {treeBase : Nat}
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
    {base forest table arcSrc arcHead arcTail : Nat}
    (args : Registers start table base (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount
      reader.out.tables.next g.vertexCount forest arcSrc arcHead arcTail)
    (inputRoom : base+inCap ≤ workCap)
    (space : 4+(S.ramQuotient d).vertexCount+4*reader.out.tables.next+
      3*(S.ramQuotient d).arcCount ≤ inCap)
    (forestBefore : forest+(packWordColumns reader width).wordCount ≤ table)
    (forestWords : ∀ j < (packWordColumns reader width).wordCount,
      start.data[forest+j]? = (packedPayload (packWordColumns reader width))[j]?)
    (arcBefore : arcSrc+(S.ramQuotient d).arcCount ≤ table ∧
      arcHead+(S.ramQuotient d).arcCount ≤ table ∧ arcTail+(S.ramQuotient d).arcCount ≤ table)
    (arcWords : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1+(S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell start.data (arcSrc+k) a.srcLocal ∧
      atCell start.data (arcHead+k) a.headLocal ∧
      atCell start.data (arcTail+k) a.tailEntry)
    (tableBefore : table+16 ≤ base) :
    let body := (S.ramQuotient d).vertexCount+4*reader.out.tables.next+3*(S.ramQuotient d).arcCount
    let work := 6*body+143
    let code := (stageFromRegisters (hi := hi) (hw := hw) wide).code
    ∃ (t : State M) (trace : List (State M))
      (staged : Input (RamForestProgram.layout bits inCap exitCap inFit exitFit)),
      run code input work (Phase.initial start) = some ⟨t,work⟩ ∧
      SuccessfulTrace code input (Phase.initial start) trace ⟨t,work⟩ ∧
      tracePeakWords input trace = inputCap+workCap+16 ∧
      (∀ j < inCap, t.data[base+j]? = staged.words[j]?) ∧
      ExitBuildInput staged (S.ramQuotient d) reader (RamStaticReaderBridge.denseRank S) g.vertexCount ∧
      (∀ j, (j < table ∨ table+16 ≤ j) → (j < base ∨ base+4+body ≤ j) →
        t.data[j]? = start.data[j]?) := by
  intro body work code
  let H := S.ramQuotient d
  let w := packWordColumns reader width
  let D := ((w.dictionary[0]?).map Fin.val).getD 0
  obtain ⟨dictionarySize,leftSize,rightSize,labelSize,entrySize,stopSize,nodes⟩ :=
    wordCols_sizes reader width
  have dictPos : 0 < w.dictionary.size := by rw [dictionarySize]; omega
  have totalPos : 0 < w.wordCount := by unfold WordColumns.wordCount; omega
  have first : (packedPayload w)[0]? = w.dictionary[0]? := by
    simp only [packedPayload,packedPrefix]
    repeat' rw [Array.getElem?_append_left (by first | exact dictPos | simp only [Array.size_append] <;> omega)]
  have dictionary : atCell start.data forest D := by
    unfold atCell
    rw [← Nat.add_zero forest,forestWords 0 totalPos,first]
    change (w.dictionary[0]?).map Fin.val = some D
    simp only [D,Array.getElem?_eq_getElem dictPos,Option.map_some,Option.getD_some]
  have headRoom : base+4 ≤ workCap := by omega
  obtain ⟨middle,prep,header,descriptors,cursor,dst,frame⟩ :=
    run_prepare wide word input start w args dictionary dictionarySize leftSize rightSize
      labelSize entrySize forestBefore tableBefore headRoom
  have saved (j : Nat) (before : j < table) : middle.data[j]? = start.data[j]? :=
    frame j (.inl before) (.inl (by omega))
  have forestFit : forest+w.wordCount ≤ middle.data.size := by
    have size : middle.data.size = workCap := middle.data_size
    rw [size]
    exact Nat.le_trans forestBefore (by omega)
  have packed (j : Nat) (inside : j < w.wordCount) :
      middle.data[forest+j]? = (packedPayload w)[j]? :=
    (saved _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside forest) forestBefore)).trans
      (forestWords j inside)
  have mCount := ramQuotient_arcCount_eq S d
  have sourceFits := fits_before_table w leftSize rightSize labelSize entrySize stopSize nodes
    forestBefore arcBefore.1 arcBefore.2.1 arcBefore.2.2
  have beforeOutput (a : Span) (member : a ∈ spans w forest H.vertexCount reader.out.tables.next
      H.arcCount arcSrc arcHead arcTail) : a.start+a.words ≤ base+4 :=
    Nat.le_trans (sourceFits a member) (by omega)
  obtain ⟨copied,staged,ran,staging,valid,spanFrame⟩ :=
    run_stage S d reader width wide word input middle (inFit := inFit) (exitFit := exitFit)
      cursor dst inputRoom header space forestFit packed
      (fun k hk => by
        have arc : k < H.arcCount := mCount.symm ▸ hk
        obtain ⟨src,head,tail⟩ := arcWords k hk
        have srcFit := Nat.lt_of_lt_of_le (Nat.add_lt_add_left arc arcSrc) arcBefore.1
        have headFit := Nat.lt_of_lt_of_le (Nat.add_lt_add_left arc arcHead) arcBefore.2.1
        have tailFit := Nat.lt_of_lt_of_le (Nat.add_lt_add_left arc arcTail) arcBefore.2.2
        exact ⟨(congrArg (Option.map Fin.val) (saved _ srcFit)).trans src,
          (congrArg (Option.map Fin.val) (saved _ headFit)).trans head,
          (congrArg (Option.map Fin.val) (saved _ tailFit)).trans tail⟩)
      descriptors (by omega) beforeOutput
  obtain ⟨t,trace,_,memory,result,success,peak⟩ :=
    run_linked_pair (prepare wide) (packLookup (hi := hi) (hw := hw) wide).code
      (Nat.zero_lt_of_lt (packLookup (hi := hi) (hw := hw) wide).haltFits) prep ran
  have count : 54+(6*body+89) = work := by dsimp only [work]; omega
  rw [count] at result success
  refine ⟨t,trace,staged,result,success,peak,?_,valid,?_⟩
  · intro j inside
    rw [memory]
    exact staging j inside
  · intro j outsideTable outsideInput
    rw [memory,spanFrame _ (by omega)]
    exact frame j outsideTable (by omega)

end PaperB.StaticLookup.RamOwnerExitSetup
