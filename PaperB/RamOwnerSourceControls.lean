module

public import PaperB.RamOwnerExitEntry

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

namespace PaperB.StaticLookup.RamOwnerSourceControls

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)
open RamOwnerCallEntry (LookupResumeRow)
open RamOwnerPrefixSources (Sources graphCode graphImage graphSnapshot run_native_in_graph)
open RamOwnerExitEntry (Control ControlsAt SavedAt)
open RamOwnerSourceCopy (forestWords measureOps measure_fits measured measure_keeps)
open RamForestProgram.RawBuild (rawWorkCap rawInputCap RawQuotientInput)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw
local notation "Graph" => (Layout.mk 17 inputCap workCap hi hw)

private def cell (base : Nat) {width : Nat} (fits : base+width ≤ workCap)
    (i : Fin width) : Word bits :=
  ⟨base+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (Nat.le_trans fits hw)⟩

private def addressOps (saved : LookupResumeRow workCap) (copyTable : Word bits)
    (wide : 17 < 2^bits) : List (Op bits) :=
  [.constant 14 (cell (hw := hw) saved.base saved.fits 0),.read 2 14,
   .constant 14 (cell (hw := hw) saved.base saved.fits 1),.read 4 14,
   .constant 14 (cell (hw := hw) saved.base saved.fits 5),.read 5 14,.read 5 5,
   .subtract 2 2 4,
   .add 3 5 5,.add 3 3 3,.add 3 3 3,.add 3 3 3,.add 3 3 3,
   .add 13 10 10,.add 14 13 13,.add 13 13 14,.add 13 13 10,
   .add 3 3 13,.constant 14 ⟨17,wide⟩,.add 3 3 14,.add 2 2 3,
   .constant 0 copyTable]

private def publishOps (row : Control workCap) (wide : 17 < 2^bits) : List (Op bits) :=
  [.constant 14 (cell (hw := hw) row.base row.fits 0),.constant 13 ⟨1,Nat.lt_trans (by decide) wide⟩,
   .store 14 3,.add 14 14 13,.store 14 12,.add 14 14 13,.store 14 1]

/-- Read the local size from the raw quotient header, select the first
address above the raw workspace, and publish the exit control of the
same copied forest. -/
def program (row : Control workCap) (saved : LookupResumeRow workCap)
    (copyTable : Word bits) (wide : 17 < 2^bits) : Phase M :=
  opsPhase (addressOps (hw := hw) saved copyTable wide ++
    measureOps (Nat.lt_trans (by decide : 3 < 17) wide) ++ publishOps (hw := hw) row wide)

private theorem fit_append (x y : List (Op bits)) (I : Image)
    (front : Fits workCap x I) (back : Fits workCap y (eval x I)) : Fits workCap (x ++ y) I := by
  induction x generalizing I with
  | nil => exact back
  | cons a as ih => exact ⟨front.1,ih _ front.2 back⟩

private theorem address_fits (I : Image) (saved : LookupResumeRow workCap)
    (copyTable : Word bits) (wide : 17 < 2^bits) {cursor cap inputBase n arcs : Nat}
    (cursorAt : I.cell saved.base = some cursor)
    (capAt : I.cell (saved.base+1) = some cap)
    (inputAt : I.cell (saved.base+5) = some inputBase)
    (header : I.cell inputBase = some n) (arcsAt : I.reg 10 = arcs)
    (inputFit : inputBase < workCap) (word : workCap < 2^bits)
    (cursorFits : cursor ≤ workCap) (available : cap ≤ cursor)
    (room : rawWorkCap n arcs ≤ cap) :
    Fits workCap (addressOps (hw := hw) saved copyTable wide) I := by
  have savedFit := saved.fits
  simp [addressOps,cell,Fits,Op.fits,Op.eval,Image.setReg,
    show (5 : Fin 6).val = 5 from rfl,cursorAt,capAt,inputAt,header,arcsAt]
  unfold rawWorkCap at room
  omega

private theorem addressed (I : Image) (saved : LookupResumeRow workCap)
    (copyTable : Word bits) (wide : 17 < 2^bits) {cursor cap inputBase n arcs : Nat}
    (cursorAt : I.cell saved.base = some cursor)
    (capAt : I.cell (saved.base+1) = some cap)
    (inputAt : I.cell (saved.base+5) = some inputBase)
    (header : I.cell inputBase = some n) (arcsAt : I.reg 10 = arcs) :
    let J := eval (addressOps (hw := hw) saved copyTable wide) I
    J.reg 0 = copyTable.val ∧ J.reg 2 = cursor-cap+rawWorkCap n arcs ∧
      J.reg 3 = rawWorkCap n arcs ∧ J.reg 5 = n ∧
      (∀ r : Fin 15, r = 1 ∨ (6 ≤ r.val ∧ r.val ≤ 11) → J.reg r = I.reg r) ∧ J.cell = I.cell := by
  have keep (r : Fin 15) (range : r = 1 ∨ (6 ≤ r.val ∧ r.val ≤ 11)) :
      (eval (addressOps (hw := hw) saved copyTable wide) I).reg r = I.reg r := by
    have ne (j : Fin 15) (outside : ¬(j = 1 ∨ (6 ≤ j.val ∧ j.val ≤ 11))) : r ≠ j :=
      fun same => outside (same ▸ range)
    apply RamLayoutStraight.eval_reg_eq
    simp [addressOps,Op.destination,ne 14 (by decide),ne 2 (by decide),ne 4 (by decide),
      ne 5 (by decide),ne 3 (by decide),ne 13 (by decide),ne 0 (by decide)]
  refine ⟨?_,?_,?_,?_,keep,rfl⟩
  all_goals simp [addressOps,cell,eval,Op.eval,Image.setReg,rawWorkCap,
    show (5 : Fin 6).val = 5 from rfl,cursorAt,capAt,inputAt,header,arcsAt] <;> omega

private theorem publish_fits (I : Image) (row : Control workCap) (wide : 17 < 2^bits)
    (word : workCap < 2^bits) : Fits workCap (publishOps (hw := hw) row wide) I := by
  have rowFit := row.fits
  simp [publishOps,cell,Fits,Op.fits,Op.eval,Image.setReg,Image.setCell] <;> omega

private theorem published (I : Image) (row : Control workCap) (wide : 17 < 2^bits) :
    let J := eval (publishOps (hw := hw) row wide) I
    J.cell row.base = some (I.reg 3) ∧ J.cell (row.base+1) = some (I.reg 12) ∧
      J.cell (row.base+2) = some (I.reg 1) := by
  simp [publishOps,cell,eval,Op.eval,Image.setReg,Image.setCell] <;> omega

private theorem publish_frame (I : Image) (row : Control workCap) (wide : 17 < 2^bits)
    (j : Nat) (outside : j < row.base ∨ row.base+3 ≤ j) :
    (eval (publishOps (hw := hw) row wide) I).cell j = I.cell j := by
  have ne0 : j ≠ row.base := by omega
  have ne1 : j ≠ row.base+1 := by omega
  have ne2 : j ≠ row.base+2 := by omega
  simp [publishOps,cell,eval,Op.eval,Image.setReg,Image.setCell,ne0,ne1,ne2]

private theorem publish_keeps (I : Image) (row : Control workCap) (wide : 17 < 2^bits)
    (r : Fin 15) (a : r ≠ 13) (b : r ≠ 14) :
    (eval (publishOps (hw := hw) row wide) I).reg r = I.reg r := by
  simp [publishOps,eval,Op.eval,Image.setReg,Image.setCell,a,b]

/-- The source registers are unchanged and the exits use the same
length and workspace coordinate that were derived from the input. -/
theorem run_prepare (input : Input M) (s : State M)
    (row : Control workCap) (saved : LookupResumeRow workCap) (copyTable : Word bits)
    (wide : 17 < 2^bits) (word : workCap < 2^bits)
    {forest nodes src head tail arcs global n D cursor cap inputBase : Nat}
    (source : Sources (image s) forest nodes src head tail arcs)
    (globalAt : (image s).reg 1 = global)
    (savedWords : SavedAt s.data saved cursor cap inputBase)
    (header : atCell s.data inputBase n) (dictionary : atCell s.data forest D)
    (inputFit : inputBase < workCap) (forestFit : forest < workCap)
    (cursorFits : cursor ≤ workCap) (available : cap ≤ cursor)
    (room : rawWorkCap n arcs+forestWords D n nodes+3*arcs ≤ cap) :
    ∃ t, run (program (hi := hi) (hw := hw) row saved copyTable wide).code input 40
        (Phase.initial s) = some ⟨t,40⟩ ∧
      Sources (image t) forest nodes src head tail arcs ∧
      (image t).reg 0 = copyTable.val ∧ (image t).reg 2 = cursor-cap+rawWorkCap n arcs ∧
      (image t).reg 5 = n ∧ ControlsAt t.data row (rawWorkCap n arcs) (forestWords D n nodes) global ∧
      (∀ j : Nat, j < row.base ∨ row.base+3 ≤ j → t.data[j]? = s.data[j]?) := by
  let I := image s
  let small : 3 < 2^bits := Nat.lt_trans (by decide : 3 < 17) wide
  let J := eval (addressOps (hw := hw) saved copyTable wide) I
  let K := eval (measureOps small) J
  have savedCursor : I.cell saved.base = some cursor := savedWords.cursorAt
  have savedCap : I.cell (saved.base+1) = some cap := savedWords.capAt
  have savedInput : I.cell (saved.base+5) = some inputBase := savedWords.inputAt
  have nAt : I.cell inputBase = some n := header
  have addressFit := address_fits (hw := hw) I saved copyTable wide
    savedCursor savedCap savedInput nAt source.arcsAt inputFit word cursorFits available (by omega)
  obtain ⟨table,dest,offset,vertices,unchanged,frame⟩ :=
    addressed (hw := hw) I saved copyTable wide savedCursor savedCap savedInput nAt source.arcsAt
  have keepSrc (r : Fin 15) (lo : 6 ≤ r.val) (hi : r.val ≤ 11) : J.reg r = I.reg r :=
    unchanged r (.inr ⟨lo,hi⟩)
  have forestAt : J.reg 6 = forest := (keepSrc 6 (by decide) (by decide)).trans source.forestAt
  have nodeAt : J.reg 11 = nodes := (keepSrc 11 (by decide) (by decide)).trans source.nodesAt
  have root : J.cell (J.reg 6) = some D := by rw [forestAt,frame]; exact dictionary
  have measureFit := measure_fits small J root (by rwa [forestAt]) (by rw [vertices,nodeAt]; omega)
  have writerFit := publish_fits (hw := hw) K row wide word
  have ready : Fits workCap (addressOps (hw := hw) saved copyTable wide ++ measureOps small ++
      publishOps (hw := hw) row wide) I :=
    fit_append _ _ I (fit_append _ _ I addressFit measureFit) (by
      rw [show eval (addressOps (hw := hw) saved copyTable wide ++ measureOps small) I = K from List.foldl_append]
      exact writerFit)
  obtain ⟨t,ran,result⟩ := run_ops input s (addressOps (hw := hw) saved copyTable wide ++ measureOps small ++
    publishOps (hw := hw) row wide) ready
  have finished : image t = eval (publishOps (hw := hw) row wide) K := by
    rw [result]
    exact (List.foldl_append.trans (congrArg (eval (publishOps (hw := hw) row wide)) List.foldl_append))
  have preserved (r : Fin 15) (a : r ≠ 12) (b : r ≠ 13) (c : r ≠ 14) :
      (image t).reg r = J.reg r := by
    rw [finished,publish_keeps K row wide r b c]
    exact measure_keeps small J r a b
  have resultSource (r : Fin 15) (low : 6 ≤ r.val) (high : r.val ≤ 11) :
      (image t).reg r = I.reg r := by
    have ne (j : Fin 15) (outside : 11 < j.val) : r ≠ j := fun same => by
      have h := congrArg Fin.val same
      omega
    exact (preserved r (ne 12 (by decide)) (ne 13 (by decide)) (ne 14 (by decide))).trans (keepSrc r low high)
  obtain ⟨offsetWritten,wordsWritten,globalWritten⟩ := published (hw := hw) K row wide
  have length : K.reg 12 = forestWords D n nodes := by
    rw [measured small J root,vertices,nodeAt]
  have offsetAt : K.reg 3 = rawWorkCap n arcs :=
    (measure_keeps small J 3 (by decide) (by decide)).trans offset
  have globalKept : K.reg 1 = global :=
    (measure_keeps small J 1 (by decide) (by decide)).trans ((unchanged 1 (.inl rfl)).trans globalAt)
  refine ⟨t,ran,⟨(resultSource 6 (by decide) (by decide)).trans source.forestAt,
    (resultSource 11 (by decide) (by decide)).trans source.nodesAt,
    (resultSource 7 (by decide) (by decide)).trans source.srcAt,
    (resultSource 8 (by decide) (by decide)).trans source.headAt,
    (resultSource 9 (by decide) (by decide)).trans source.tailAt,
    (resultSource 10 (by decide) (by decide)).trans source.arcsAt⟩,
    (preserved 0 (by decide) (by decide) (by decide)).trans table,
    (preserved 2 (by decide) (by decide) (by decide)).trans dest,
    (preserved 5 (by decide) (by decide) (by decide)).trans vertices,⟨?_,?_,?_⟩,?_⟩
  · change (image t).cell _ = _
    rwa [finished,← offsetAt]
  · change (image t).cell _ = _
    rwa [finished,← length]
  · change (image t).cell _ = _
    rwa [finished,← globalKept]
  · intro j outside
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    change (image t).cell j = I.cell j
    rw [finished,publish_frame K row wide j outside]
    exact congrFun frame j

/-- The local vertex operand comes from the verified raw input's first
word at its actual address in graph memory. -/
theorem raw_vertex_cell {subIn subWork : Nat} {subHi : subIn ≤ 2^bits} {subHw : subWork ≤ 2^bits}
    {H : LabelledQuotient} (rawInput : Input (RamForestProgram.layout bits subIn subWork subHi subHw))
    (raw : RawQuotientInput rawInput H) {memory : Array (Word bits)} {base : Nat}
    (words : ∀ j < subIn, memory[base+j]? = rawInput.words[j]?) :
    atCell memory base H.vertexCount := by
  have positive : 0 < subIn := by have := raw.cap_ge; unfold rawInputCap at this; omega
  have first := words 0 positive
  unfold atCell
  rw [Nat.add_zero] at first
  rw [first]
  exact raw.hdr_n

/-- Execute the source-control writer and copier in one graph trace.
The copied payload is certified against the reader's original memory,
and the three published controls survive the copy. -/
theorem run_prepare_and_copy (input : Input Graph) (s : State Graph)
    {loop : Program Graph} {entry copyEntry continuation : Nat}
    (row : Control workCap) (saved : LookupResumeRow workCap) (copyTable : Word bits)
    (wide : 17 < 2^bits) (word : workCap < 2^bits)
    {forest nodes src head tail arcs global n D cursor cap inputBase : Nat}
    (preparePlaced : RamOwnerReturn.Installed
      (graphCode (program (hi := hi) (hw := hw) row saved copyTable wide).code) loop entry copyEntry)
    (copyPlaced : RamOwnerReturn.Installed
      (graphCode (RamOwnerSourceCopy.program (hi := hi) (hw := hw)
        (Nat.lt_trans (by decide : 3 < 17) wide)).code) loop copyEntry continuation)
    (pc : s.pc = entry)
    (source : Sources (graphImage s) forest nodes src head tail arcs)
    (globalAt : (graphImage s).reg 1 = global)
    (savedWords : SavedAt s.data saved cursor cap inputBase)
    (header : atCell s.data inputBase n) (dictionary : atCell s.data forest D)
    (inputFit : inputBase < workCap) (cursorFits : cursor ≤ workCap) (available : cap ≤ cursor)
    (room : rawWorkCap n arcs+forestWords D n nodes+3*arcs ≤ cap)
    (rowBefore : row.base+3 ≤ copyTable.val)
    (tableBefore : copyTable.val+16 ≤ cursor-cap)
    (forestBefore : forest+forestWords D n nodes ≤ row.base)
    (arcBefore : src+arcs ≤ row.base ∧ head+arcs ≤ row.base ∧ tail+arcs ≤ row.base) :
    let base := cursor-cap
    let offset := rawWorkCap n arcs
    let words := forestWords D n nodes
    let area := words+3*arcs
    ∃ (t : State Graph), Steps loop input (40+(6*area+135)) s t ∧ t.pc = continuation ∧
      ControlsAt t.data row offset words global ∧
      RamOwnerRetention.PackedAt s.data (t.data.extract base (base+cap)) offset
        (RamOwnerSourceCopy.rows forest words src head tail arcs) ∧
      (∀ j : Nat, (j < row.base ∨ row.base+3 ≤ j) → (j < copyTable.val ∨ copyTable.val+16 ≤ j) →
        (j < base+offset ∨ base+offset+area ≤ j) → t.data[j]? = s.data[j]?) := by
  intro base offset words area
  let native := graphSnapshot s
  let projected : Input M := ⟨input.words,input.size_eq⟩
  have forestSmall : forest < row.base := by unfold forestWords at forestBefore; omega
  have forestFit : forest < workCap := Nat.lt_of_lt_of_le forestSmall (by
    have := row.fits
    omega)
  obtain ⟨finished,ran,newSource,tableAt,destAt,nAt,published,prepFrame⟩ :=
    run_prepare projected native row saved copyTable wide word source globalAt savedWords header dictionary
      inputFit forestFit cursorFits available room
  obtain ⟨ready,prepTrace,next,registers,memory,_⟩ :=
    run_native_in_graph input s preparePlaced pc ran
  have low (j : Nat) (below : j < row.base) : ready.data[j]? = s.data[j]? := by
    rw [memory]; exact prepFrame j (.inl below)
  have dict : atCell ready.data forest D :=
    Occurrence.RamPairTape.cell_eq (low forest forestSmall) dictionary
  have sourceFits : src+arcs ≤ copyTable.val ∧ head+arcs ≤ copyTable.val ∧ tail+arcs ≤ copyTable.val :=
    ⟨by have := arcBefore.1; omega,by have := arcBefore.2.1; omega,by have := arcBefore.2.2; omega⟩
  obtain ⟨t,copyTrace,exit,copied,copyFrame,_⟩ := RamOwnerSourceCopy.run_in_graph
    (Nat.lt_trans (by decide : 3 < 17) wide) word input ready copyPlaced next
    (registers.symm ▸ newSource) (registers.symm ▸ nAt) (registers.symm ▸ tableAt)
    (registers.symm ▸ destAt) dict (by omega) (by omega) sourceFits (by omega) room
  have keep (j : Nat) (inside : j < row.base+3) : t.data[j]? = finished.data[j]? := by
    rw [← memory]
    exact copyFrame j (.inl (by omega)) (.inl (by omega))
  have controls : ControlsAt t.data row offset words global :=
    ⟨Occurrence.RamPairTape.cell_eq (keep _ (by omega)) published.forestAt,
      Occurrence.RamPairTape.cell_eq (keep _ (by omega)) published.wordsAt,
      Occurrence.RamPairTape.cell_eq (keep _ (by omega)) published.globalAt⟩
  refine ⟨t,prepTrace.append copyTrace,exit,controls,?_,?_⟩
  · apply copied.source_keep (stop := row.base) _ low
    intro a member
    simp only [RamOwnerSourceCopy.rows,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact forestBefore
    · exact arcBefore.1
    · exact arcBefore.2.1
    · exact arcBefore.2.2
    all_goals exact Nat.zero_le _
  · intro j outsideRow outsideTable outsideCopy
    rw [copyFrame j outsideTable (by dsimp only [area,words,offset,base] at outsideCopy ⊢; omega),memory]
    exact prepFrame j outsideRow

end PaperB.StaticLookup.RamOwnerSourceControls
