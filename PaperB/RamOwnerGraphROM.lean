module

public import PaperB.RamOwnerExitROM
public import PaperB.RamOwnerPayload
public import PaperB.RamOwnerExitGraphEntry
public import PaperB.RamOwnerSourceTrace
public import PaperB.RamOwnerLiveForest

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamOwnerGraphROM

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (BodyRelocated liftCode liftCode_size)
open RamOwnerReturn (Installed returningBlock installed_append)
open RamOwnerCallEntry (Slots LookupResumeRow writeLookupArgs lookupReload resumeBlock)
open RamOwnerIteration (beforeWorker)
open RamProgram.ExitSummaryBuild (Placed_append_left Placed_append_right)

variable {bits outerIn outerCap : Nat}
variable {oi : outerIn ≤ 2^bits} {ow : outerCap ≤ 2^bits}
local notation "Outer" => (Layout.mk 17 outerIn outerCap oi ow)

private def exitBody (pin arenaPin : Word bits) (code : Array (Instr bits 16))
    (base : Nat) : Program Outer :=
  ((liftCode pin arenaPin code).extract 0 (4*code.size)).map (relocateInstr base)

private theorem exitBody_size (pin arenaPin : Word bits) (code : Array (Instr bits 16))
    (base : Nat) : (exitBody (oi := oi) (ow := ow) pin arenaPin code base).size = 4*code.size := by
  rw [exitBody,Array.size_map,Array.size_extract,liftCode_size]
  omega

/-- A lifted local worker returns to the first instruction of the
suffix. The unused standalone halt is excluded from the graph ROM. -/
def appendOwnerBody (before : Program Outer) (pin workPin : Word bits)
    (body : Array (Instr bits 16)) : Program Outer :=
  before ++ exitBody pin workPin body before.size

theorem appendOwnerBody_size (before : Program Outer) (pin workPin : Word bits)
    (body : Array (Instr bits 16)) :
    (appendOwnerBody (oi := oi) (ow := ow) before pin workPin body).size =
      before.size + 4 * body.size := by
  unfold appendOwnerBody
  rw [Array.size_append, exitBody_size]

theorem appendOwnerBody_placed (before after : Program Outer) (pin workPin : Word bits)
    (body : Array (Instr bits 16)) (continues : 0 < after.size) :
    let code := appendOwnerBody before pin workPin body ++ after
    BodyRelocated rfl pin workPin body code before.size ∧
      before.size+4*body.size < code.size := by
  let part := exitBody (oi := oi) (ow := ow) pin workPin body before.size
  have count : part.size = 4*body.size := exitBody_size _ _ _ _
  change BodyRelocated rfl pin workPin body ((before ++ part) ++ after) before.size ∧
    before.size+4*body.size < ((before ++ part) ++ after).size
  refine ⟨?_,by rw [Array.size_append,Array.size_append,count]; omega⟩
  intro i inside op fetched
  rw [Array.getElem?_append_left (by rw [Array.size_append,count]; omega),
    Array.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  change (exitBody (oi := oi) (ow := ow) pin workPin body before.size)[i]? = _
  rw [exitBody,Array.getElem?_map,Array.getElem?_extract]
  simp [liftCode_size,show min (4*body.size) (4*body.size+1) = 4*body.size by omega,inside,fetched]

private theorem placed_append (pre post : Program Outer) (block : List (Instr bits 17)) :
    Placed ((pre ++ block.toArray) ++ post) pre.size block := by
  intro i op found
  have fit := (List.getElem?_eq_some_iff.mp found).1
  rw [Array.getElem?_append_left (by simp only [Array.size_append,List.size_toArray]; omega),
    Array.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_toArray]
  exact found

/-- Place the argument writer, relocated exit body, reload, allocator
prelude, returning worker, and resume block between graph code fragments.
The exit adapter jumps directly to the reload at the end of its body. -/
def assemble (before : Program Outer) (save : List (Instr bits 17))
    (pin arenaPin : Word bits) (exit : Array (Instr bits 16))
    (reload prelude : List (Instr bits 17)) (worker : Program Outer)
    (resume : List (Instr bits 17)) (after : Program Outer) : Program Outer :=
  let saved := before ++ save.toArray
  let ready := ((saved ++ exitBody pin arenaPin exit saved.size) ++ reload.toArray) ++ prelude.toArray
  (ready ++ returningBlock worker ready.size (ready.size+worker.size)) ++ (resume.toArray ++ after)

theorem assemble_prefix (before : Program Outer) (save : List (Instr bits 17))
    (pin arenaPin : Word bits) (exit : Array (Instr bits 16))
    (reload prelude : List (Instr bits 17)) (worker : Program Outer)
    (resume : List (Instr bits 17)) (after : Program Outer) (tailRoom : 0 < after.size) :
    ∃ suffix : Program Outer,
      assemble before save pin arenaPin exit reload prelude worker resume after = before ++ suffix ∧
      0 < suffix.size := by
  let saved := before ++ save.toArray
  let lifted := exitBody (oi := oi) (ow := ow) pin arenaPin exit saved.size
  let ready := ((saved ++ lifted) ++ reload.toArray) ++ prelude.toArray
  let body := returningBlock worker ready.size (ready.size+worker.size)
  refine ⟨save.toArray ++ lifted ++ reload.toArray ++ prelude.toArray ++ body ++ (resume.toArray ++ after),?_,?_⟩
  · change (((((before ++ save.toArray) ++ lifted) ++ reload.toArray) ++ prelude.toArray) ++ body) ++
      (resume.toArray ++ after) = _
    simp only [Array.append_assoc]
  · simp only [Array.size_append]
    omega

theorem assemble_correct (before : Program Outer) (save : List (Instr bits 17))
    (pin arenaPin : Word bits) (exit : Array (Instr bits 16))
    (reload prelude : List (Instr bits 17)) (worker : Program Outer)
    (resume : List (Instr bits 17)) (after : Program Outer) (tailRoom : 0 < after.size) :
    let code := assemble before save pin arenaPin exit reload prelude worker resume after
    let exitEntry := before.size+save.length
    let reloadEntry := exitEntry+4*exit.size
    let preludeEntry := reloadEntry+reload.length
    let workerEntry := preludeEntry+prelude.length
    let resumeEntry := workerEntry+worker.size
    Placed code before.size save ∧
      BodyRelocated rfl pin arenaPin exit code exitEntry ∧
      Placed code reloadEntry reload ∧ Placed code preludeEntry prelude ∧
      Installed worker code workerEntry resumeEntry ∧ Placed code resumeEntry resume ∧
      resumeEntry+resume.length < code.size := by
  let saved := before ++ save.toArray
  let exitCode := exitBody (oi := oi) (ow := ow) pin arenaPin exit saved.size
  let exited := saved ++ exitCode
  let resumed := exited ++ reload.toArray
  let ready := resumed ++ prelude.toArray
  let installed := ready ++ returningBlock worker ready.size (ready.size+worker.size)
  let code := assemble before save pin arenaPin exit reload prelude worker resume after
  have prefixSize : saved.size = before.size+save.length := by simp [saved]
  have exitSize : exitCode.size = 4*exit.size := exitBody_size _ _ _ _
  have exitedSize : exited.size = before.size+save.length+4*exit.size := by
    rw [show exited = saved ++ exitCode from rfl,Array.size_append,prefixSize,exitSize]
  have resumedSize : resumed.size = before.size+save.length+4*exit.size+reload.length := by
    simp only [resumed,Array.size_append,List.size_toArray,exitedSize]
  have readySize : ready.size = before.size+save.length+4*exit.size+reload.length+prelude.length := by
    simp only [ready,Array.size_append,List.size_toArray,resumedSize]
  have installedSize : installed.size = ready.size+worker.size := by
    simp only [installed,returningBlock,Array.size_append,Array.size_map]
  have codeEq : code = installed ++ (resume.toArray ++ after) := rfl
  have tailSize : (resume.toArray ++ after).size = resume.length+after.size := by simp
  have codeSize : code.size = ready.size+worker.size+(resume.length+after.size) := by
    rw [codeEq,Array.size_append,installedSize,tailSize]
  have writePlaced : Placed code before.size save := by
    rw [codeEq]
    change Placed (((((before ++ save.toArray) ++ exitCode) ++ reload.toArray) ++
      prelude.toArray) ++ returningBlock worker ready.size (ready.size+worker.size) ++
      (resume.toArray ++ after)) before.size save
    simpa only [Array.append_assoc] using
      placed_append before (exitCode ++ reload.toArray ++ prelude.toArray ++
        returningBlock worker ready.size (ready.size+worker.size) ++ (resume.toArray ++ after)) save
  have lifted : BodyRelocated rfl pin arenaPin exit code saved.size := by
    intro i inside op found
    have first : saved.size+i < exited.size := by
      rw [← prefixSize] at exitedSize
      omega
    have inResume : saved.size+i < resumed.size := by omega
    have inReady : saved.size+i < ready.size := by omega
    have inWorker : saved.size+i < installed.size := by omega
    rw [codeEq,Array.getElem?_append_left inWorker]
    change (ready ++ returningBlock worker ready.size (ready.size+worker.size))[saved.size+i]? = _
    rw [Array.getElem?_append_left inReady]
    change (resumed ++ prelude.toArray)[saved.size+i]? = _
    rw [Array.getElem?_append_left inResume]
    change (exited ++ reload.toArray)[saved.size+i]? = _
    rw [Array.getElem?_append_left first]
    change (saved ++ exitCode)[saved.size+i]? = _
    rw [Array.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    change (exitBody (oi := oi) (ow := ow) pin arenaPin exit saved.size)[i]? = _
    rw [exitBody,Array.getElem?_map,Array.getElem?_extract]
    simp [liftCode_size,show min (4*exit.size) (4*exit.size+1) = 4*exit.size by omega,inside,found]
  have reloadPlaced : Placed code exited.size reload := by
    rw [codeEq]
    change Placed ((((exited ++ reload.toArray) ++ prelude.toArray) ++
      returningBlock worker ready.size (ready.size+worker.size)) ++ (resume.toArray ++ after)) exited.size reload
    simpa only [Array.append_assoc] using
      placed_append exited (prelude.toArray ++
        returningBlock worker ready.size (ready.size+worker.size) ++ (resume.toArray ++ after)) reload
  have preludePlaced : Placed code resumed.size prelude := by
    rw [codeEq]
    change Placed (((resumed ++ prelude.toArray) ++ returningBlock worker ready.size
      (ready.size+worker.size)) ++ (resume.toArray ++ after)) resumed.size prelude
    simpa only [Array.append_assoc] using
      placed_append resumed (returningBlock worker ready.size (ready.size+worker.size) ++
        (resume.toArray ++ after)) prelude
  have workerPlaced : Installed worker code ready.size (ready.size+worker.size) := by
    rw [codeEq]
    exact installed_append ready worker (resume.toArray ++ after) (ready.size+worker.size)
      (by rw [tailSize]; omega)
  have resumePlaced : Placed code installed.size resume := by
    rw [codeEq,← Array.append_assoc]
    exact placed_append installed after resume
  exact ⟨writePlaced,prefixSize ▸ lifted,exitedSize ▸ reloadPlaced,resumedSize ▸ preludePlaced,
    readySize ▸ workerPlaced,by rw [← readySize,← installedSize]; exact resumePlaced,
    by rw [← readySize,codeSize]; omega⟩

/-- Execute the payload arithmetic and write both rows before exit
argument preparation. The saved size comes from the live counts. -/
theorem run_entry (input : Input Outer) {code : Program Outer} {s : State Outer} {entry : Nat}
    (row : LookupResumeRow outerCap) (slots : Slots bits outerCap)
    (wide : 5969 < 2^bits) (graph : LabelledQuotient) (m : RamOwnerCallEntry.Metadata)
    (metaRegs : RamOwnerCallEntry.LookupMetadataRegisters s m)
    (vertices : m.vertices = graph.vertexCount)
    (fits : RamOwnerExitHandoff.payloadSize graph m.nodes < 2^bits)
    (apart : row.base+6 ≤ slots.args) (pc : s.pc = entry) (room : entry+59 < code.size)
    (payloadPlaced : Placed code entry (RamOwnerPayload.block wide))
    (savePlaced : Placed code (entry+33) (writeLookupArgs (ow := ow) row slots)) :
    ∃ t, Steps code input 59 s t ∧ t.pc = entry+59 ∧
      RamOwnerCallEntry.MetadataAt t.data slots.args m ∧
      (∀ i : Fin 6, RamLadder.atCell t.data (row.base+i.val)
        (if RamOwnerCallEntry.lookupResumeReg i = 2 then RamOwnerExitHandoff.payloadSize graph m.nodes
          else (reg s (RamDataSliceAdapter.liftReg (RamOwnerCallEntry.lookupResumeReg i))).val)) ∧
      (∀ j, (j < row.base ∨ row.base+6 ≤ j) → (j < slots.args ∨ slots.args+11 ≤ j) →
        t.data[j]? = s.data[j]?) := by
  obtain ⟨u,payloadTrace,ready,payload,unchanged,keep⟩ :=
    RamOwnerPayload.run_block input wide payloadPlaced pc (by omega)
      (metaRegs.vertices.trans vertices) metaRegs.nodes fits
  have keepWord (r : Fin 16) (different : r ≠ 2) :
      reg u (RamDataSliceAdapter.liftReg r) = reg s (RamDataSliceAdapter.liftReg r) :=
    keep _ (fun e => different (RamDataSliceAdapter.liftReg_inj e))
      (RamDataSliceAdapter.liftReg_ne_scratch r)
  have metadata : RamOwnerCallEntry.LookupMetadataRegisters u m := by
    exact ⟨(congrArg Fin.val (keepWord 4 (by decide))).trans metaRegs.vertices,
      (congrArg Fin.val (keepWord 5 (by decide))).trans metaRegs.arcs,
      (congrArg Fin.val (keepWord 6 (by decide))).trans metaRegs.nodes,
      (congrArg Fin.val (keepWord 7 (by decide))).trans metaRegs.floor,
      (congrArg Fin.val (keepWord 8 (by decide))).trans metaRegs.bases,
      (congrArg Fin.val (keepWord 11 (by decide))).trans metaRegs.maps,
      (congrArg Fin.val (keepWord 12 (by decide))).trans metaRegs.top⟩
  obtain ⟨t,saveTrace,next,savedMeta,saved,_,frame⟩ :=
    RamOwnerCallEntry.run_writeLookupArgs row slots input m metadata apart savePlaced ready room
  refine ⟨t,payloadTrace.append saveTrace,by omega,savedMeta,?_,?_⟩
  · intro i
    by_cases changed : RamOwnerCallEntry.lookupResumeReg i = 2
    · have computed : (reg u (RamDataSliceAdapter.liftReg 2)).val =
          RamOwnerExitHandoff.payloadSize graph m.nodes := payload
      simpa only [changed,ite_true,computed] using saved i
    · simpa only [ite_eq_right changed,keepWord _ changed] using saved i
  · intro j outsideSaved outsideMeta
    rw [frame j outsideSaved outsideMeta,unchanged]

section FreshForest

variable {localIn localCap : Nat}
variable {localHi : localIn ≤ 2^bits} {localHw : localCap ≤ 2^bits}

/-- Begin an owner iteration with a fresh forest in its actual slice.
This is the worker whose live banks are certified by `run_in_graph`. -/
def appendLiveForest (before : Program Outer) (pin workPin : Word bits)
    (wide : 30 ≤ 2^bits) : Program Outer :=
  appendOwnerBody before pin workPin (RamOwnerLiveForest.program (hi := localHi) (hw := localHw) wide)

theorem appendLiveForest_placed (before after : Program Outer) (pin workPin : Word bits)
    (wide : 30 ≤ 2^bits) (continues : 0 < after.size) :
    let body := RamOwnerLiveForest.program (hi := localHi) (hw := localHw) wide
    let graph := appendLiveForest (localHi := localHi) (localHw := localHw) before pin workPin wide ++ after
    BodyRelocated rfl pin workPin body graph before.size ∧ before.size+4*body.size < graph.size :=
  appendOwnerBody_placed before after pin workPin _ continues

/-- Begin an owner iteration and preserve the occupied count alongside
the fresh packed forest and its live banks. -/
def appendCountedForest (before : Program Outer) (pin workPin : Word bits)
    (wide : 30 ≤ 2^bits) : Program Outer :=
  appendOwnerBody before pin workPin (RamOwnerLiveForest.countedProgram (hi := localHi) (hw := localHw) wide)

theorem appendCountedForest_placed (before after : Program Outer) (pin workPin : Word bits)
    (wide : 30 ≤ 2^bits) (continues : 0 < after.size) :
    let body := RamOwnerLiveForest.countedProgram (hi := localHi) (hw := localHw) wide
    let graph := appendCountedForest (localHi := localHi) (localHw := localHw) before pin workPin wide ++ after
    BodyRelocated rfl pin workPin body graph before.size ∧ before.size+4*body.size < graph.size :=
  appendOwnerBody_placed before after pin workPin _ continues

end FreshForest

section Concrete

variable {inputCap workCap stagedCap nativeCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
variable {hs : stagedCap ≤ 2^bits} {hn : nativeCap ≤ 2^bits}

private def exitProgram (wide : 5950 < 2^bits) (localInput localWork : Word bits) :
    Array (Instr bits 16) :=
  RamOwnerExitROM.program (hi := hi) (hw := hw) hs hn
    (Nat.le_of_lt (Nat.lt_trans (by decide : 100 < 5950) wide)) localInput localWork

private def workerProgram (slots : Slots bits outerCap) (wide : 5950 < 2^bits) : Program Outer :=
  RamOwnerBuildRetain.program (hi := hi) (hw := hw) (oi := oi) (ow := ow)
    slots.inputPin slots.workPin wide (argBase := slots.args) (slots.argFits ow)

private theorem lookupWidth (wide : 5969 < 2^bits) : 5950 < 2^bits :=
  Nat.lt_trans (by decide : 5950 < 5969) wide

private def descriptorWidth (wide : 5969 < 2^bits) : Word bits :=
  ⟨16,Nat.lt_trans (by decide : 16 < 5969) wide⟩

/-- The graph-ROM segment for a large owner, with all branches fixed by
the ROM offsets and all owner-dependent addresses supplied at runtime. -/
def program (before : Program Outer) (row : LookupResumeRow outerCap) (slots : Slots bits outerCap)
    (wide : 5969 < 2^bits) (localInput localWork graphInput graphWorkspace : Word bits)
    (prepareExit : List (Instr bits 17)) (after : Program Outer) : Program Outer :=
  assemble before ((RamOwnerPayload.block wide ++ writeLookupArgs (ow := ow) row slots) ++ prepareExit)
    graphInput graphWorkspace
    (exitProgram (hi := hi) (hw := hw) (hs := hs) (hn := hn) (lookupWidth wide) localInput localWork)
    (lookupReload (ow := ow) row (descriptorWidth wide))
    (beforeWorker (ow := ow) slots (Nat.lt_trans (by decide : 1 < 5969) wide))
    (workerProgram (hi := hi) (hw := hw) slots (lookupWidth wide)) (resumeBlock (ow := ow) slots) after

theorem program_correct (before : Program Outer) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (wide : 5969 < 2^bits)
    (localInput localWork graphInput graphWorkspace : Word bits)
    (prepareExit : List (Instr bits 17)) (after : Program Outer) (last : 0 < after.size) :
    let exit := exitProgram (hi := hi) (hw := hw) (hs := hs) (hn := hn) (lookupWidth wide) localInput localWork
    let worker := workerProgram (hi := hi) (hw := hw) (oi := oi) (ow := ow) slots (lookupWidth wide)
    let code := program (hi := hi) (hw := hw) (hs := hs) (hn := hn)
      before row slots wide localInput localWork graphInput graphWorkspace prepareExit after
    let exitEntry := before.size+33+26+prepareExit.length
    let reloadEntry := exitEntry+4*exit.size
    let lookupEntry := reloadEntry+13
    let workerEntry := lookupEntry+35
    let resumeEntry := workerEntry+worker.size
    Placed code before.size (RamOwnerPayload.block wide) ∧
      Placed code (before.size+33) (writeLookupArgs (ow := ow) row slots) ∧
      Placed code (before.size+33+26) prepareExit ∧
      BodyRelocated rfl graphInput graphWorkspace exit code exitEntry ∧
      Placed code reloadEntry (lookupReload (ow := ow) row (descriptorWidth wide)) ∧
      Placed code lookupEntry (beforeWorker (ow := ow) slots (Nat.lt_trans (by decide : 1 < 5969) wide)) ∧
      Installed worker code workerEntry resumeEntry ∧ Placed code resumeEntry (resumeBlock (ow := ow) slots) ∧
      resumeEntry+4 < code.size := by
  have reloadSize : (lookupReload (ow := ow) row (descriptorWidth wide)).length = 13 := rfl
  have startupSize :
      (beforeWorker (ow := ow) slots (Nat.lt_trans (by decide : 1 < 5969) wide)).length = 35 := rfl
  have resumeSize : (resumeBlock (ow := ow) slots).length = 4 := rfl
  have payloadSize : (RamOwnerPayload.block wide).length = 33 := rfl
  have installed := assemble_correct before
    ((RamOwnerPayload.block wide ++ writeLookupArgs (ow := ow) row slots) ++ prepareExit)
    graphInput graphWorkspace
    (exitProgram (hi := hi) (hw := hw) (hs := hs) (hn := hn) (lookupWidth wide) localInput localWork)
    (lookupReload (ow := ow) row (descriptorWidth wide))
    (beforeWorker (ow := ow) slots (Nat.lt_trans (by decide : 1 < 5969) wide))
    (workerProgram (hi := hi) (hw := hw) slots (lookupWidth wide)) (resumeBlock (ow := ow) slots) after last
  dsimp only at installed ⊢
  unfold program
  obtain ⟨save,rest⟩ := installed
  have beforeExit := Placed_append_left save
  refine ⟨Placed_append_left beforeExit,?_,?_,?_⟩
  · simpa only [payloadSize] using Placed_append_right beforeExit
  · simpa only [List.length_append,Nat.add_assoc,payloadSize,RamOwnerCallEntry.writeLookupArgs_length]
      using Placed_append_right save
  · simpa only [List.length_append,Nat.add_assoc,payloadSize,RamOwnerCallEntry.writeLookupArgs_length,
      reloadSize,startupSize,resumeSize] using rest

private def exitEntryBody (controls : RamOwnerExitEntry.Control outerCap)
    (row : LookupResumeRow outerCap) (slots : Slots bits outerCap) (pins : RamOwnerExitEntry.Pins bits)
    (stageCap : Word bits) (wide : 5969 < 2^bits) : Program Outer :=
  RamOwnerPrefixSources.graphCode
    (RamOwnerExitEntry.program (hi := oi) (hw := ow) controls row slots pins stageCap
      (Nat.lt_trans (by decide : 16 < 5969) wide)).code

/-- The owner ROM with the physical exit-entry phase installed in its
preparation slot. Both lifted programs refer to the same pointer cells. -/
def program_with_entry (before : Program Outer) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (controls : RamOwnerExitEntry.Control outerCap)
    (pins : RamOwnerExitEntry.Pins bits) (stageCap : Word bits) (wide : 5969 < 2^bits)
    (after : Program Outer) : Program Outer :=
  program (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
    before row slots wide pins.localInput pins.localWork pins.graphInput pins.graphWork
    (RamOwnerExitGraphEntry.block (exitEntryBody (oi := oi) (ow := ow) controls row slots pins stageCap wide)
      (before.size+33+26)) after

/-- The exit preparation returns directly to the relocated exit body. -/
theorem program_with_entry_installed (before : Program Outer) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (controls : RamOwnerExitEntry.Control outerCap)
    (pins : RamOwnerExitEntry.Pins bits) (stageCap : Word bits) (wide : 5969 < 2^bits)
    (after : Program Outer) (last : 0 < after.size) :
    let body := exitEntryBody (oi := oi) (ow := ow) controls row slots pins stageCap wide
    let entry := before.size+33+26
    let code := program_with_entry (hi := hi) (hw := hw) (hn := hn) before row slots controls pins stageCap wide after
    Installed body code entry (entry+body.size) := by
  intro body entry code
  let prep := RamOwnerExitGraphEntry.block body entry
  obtain ⟨_,_,placed,_,_,_,_,_,room⟩ :=
    program_correct (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
      before row slots wide pins.localInput pins.localWork pins.graphInput pins.graphWork prep after last
  have prepSize : prep.length = body.size := RamOwnerExitGraphEntry.block_length body entry
  dsimp only at room
  change _ < code.size at room
  rw [prepSize] at room
  have entryAddress : entry = before.size+33+26 := rfl
  exact RamOwnerExitGraphEntry.block_installed placed (by rw [entryAddress]; omega)

/-- Full placement summary for `program_with_entry` exposing public body definitions. -/
theorem program_with_entry_correct (before : Program Outer) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (controls : RamOwnerExitEntry.Control outerCap)
    (pins : RamOwnerExitEntry.Pins bits) (stageCap : Word bits) (wide : 5969 < 2^bits)
    (after : Program Outer) (last : 0 < after.size) :
    let prepBody := RamOwnerPrefixSources.graphCode
      (RamOwnerExitEntry.program (hi := oi) (hw := ow) controls row slots pins stageCap
        (Nat.lt_trans (by decide : 16 < 5969) wide)).code
    let exit := RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn
      (Nat.le_of_lt (Nat.lt_trans (by decide : 100 < 5950) (lookupWidth wide))) pins.localInput pins.localWork
    let worker := RamOwnerBuildRetain.program (hi := hi) (hw := hw) (oi := oi) (ow := ow)
      slots.inputPin slots.workPin (lookupWidth wide) (argBase := slots.args) (slots.argFits ow)
    let code := program_with_entry (hi := hi) (hw := hw) (hn := hn) before row slots controls pins stageCap wide after
    let prepEntry := before.size+33+26
    let exitEntry := prepEntry+prepBody.size
    let reloadEntry := exitEntry+4*exit.size
    let lookupEntry := reloadEntry+13
    let workerEntry := lookupEntry+35
    let resumeEntry := workerEntry+worker.size
    Placed code before.size (RamOwnerPayload.block wide) ∧
      Placed code (before.size+33) (writeLookupArgs (ow := ow) row slots) ∧
      Installed prepBody code prepEntry exitEntry ∧
      BodyRelocated rfl pins.graphInput pins.graphWork exit code exitEntry ∧
      Placed code reloadEntry (lookupReload (ow := ow) row ⟨16,Nat.lt_trans (by decide : 16 < 5969) wide⟩) ∧
      Placed code lookupEntry (beforeWorker (ow := ow) slots (Nat.lt_trans (by decide : 1 < 5969) wide)) ∧
      Installed worker code workerEntry resumeEntry ∧ Placed code resumeEntry (resumeBlock (ow := ow) slots) ∧
      resumeEntry+4 < code.size ∧ code.size = resumeEntry+4+after.size := by
  intro prepBody exit worker code prepEntry exitEntry reloadEntry lookupEntry workerEntry resumeEntry
  let prep := RamOwnerExitGraphEntry.block prepBody prepEntry
  have prepLen : prep.length = prepBody.size := RamOwnerExitGraphEntry.block_length prepBody prepEntry
  have hCodeEq : code = program (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
      before row slots wide pins.localInput pins.localWork pins.graphInput pins.graphWork prep after := rfl
  have hExitEq : exit = exitProgram (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
      (lookupWidth wide) pins.localInput pins.localWork := rfl
  have hWorkEq : worker = workerProgram (hi := hi) (hw := hw) slots (lookupWidth wide) := rfl
  have hDesc : (⟨16,Nat.lt_trans (by decide : 16 < 5969) wide⟩ : Word bits) = descriptorWidth wide := rfl
  dsimp only [prepEntry, exitEntry, reloadEntry, lookupEntry, workerEntry, resumeEntry]
  rw [hCodeEq, hExitEq, hWorkEq, hDesc]
  obtain ⟨pPay,pArgs,_,pExit,pRel,pLook,pWork,pRes,hRoom⟩ :=
    program_correct (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
      before row slots wide pins.localInput pins.localWork pins.graphInput pins.graphWork prep after last
  have pInst := program_with_entry_installed (hi := hi) (hw := hw) (hn := hn)
    before row slots controls pins stageCap wide after last
  have hblLen : (RamOwnerPayload.block wide).length = 33 := rfl
  have hwaLen : (writeLookupArgs (ow := ow) row slots).length = 26 := rfl
  have hlrLen : (lookupReload (ow := ow) row (descriptorWidth wide)).length = 13 := rfl
  have hbwLen : (beforeWorker (ow := ow) slots (Nat.lt_trans (by decide : 1 < 5969) wide)).length = 35 := rfl
  have hrbLen : (resumeBlock (ow := ow) slots).length = 4 := rfl
  have hSz : (program (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
      before row slots wide pins.localInput pins.localWork pins.graphInput pins.graphWork prep after).size =
      before.size + 33 + 26 + prep.length +
        4 * (exitProgram (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
          (lookupWidth wide) pins.localInput pins.localWork).size +
        13 + 35 + (workerProgram (hi := hi) (hw := hw) (oi := oi) (ow := ow) slots (lookupWidth wide)).size + 4 + after.size := by
    simp only [program, assemble, RamOwnerReturn.returningBlock, Array.size_append, Array.size_map,
      List.size_toArray, List.length_append, hblLen, hwaLen, hlrLen, hbwLen, hrbLen]
    rw [exitBody_size]
    omega
  refine ⟨pPay,pArgs,pInst,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [← prepLen] using pExit
  · simpa only [← prepLen] using pRel
  · simpa only [← prepLen] using pLook
  · simpa only [← prepLen] using pWork
  · simpa only [← prepLen] using pRes
  · simpa only [← prepLen] using hRoom
  · rw [hSz, prepLen]

/-- Pre-retain subset of `assemble`, stopping cleanly after `reload` and continuing with `after`. -/
def assemblePreRetain (before : Program Outer) (save : List (Instr bits 17))
    (pin arenaPin : Word bits) (exit : Array (Instr bits 16))
    (reload : List (Instr bits 17)) (after : Program Outer) : Program Outer :=
  let saved := before ++ save.toArray
  ((saved ++ exitBody pin arenaPin exit saved.size) ++ reload.toArray) ++ after

theorem assemblePreRetain_prefix (before : Program Outer) (save : List (Instr bits 17))
    (pin arenaPin : Word bits) (exit : Array (Instr bits 16))
    (reload : List (Instr bits 17)) (after : Program Outer) (tailRoom : 0 < after.size) :
    ∃ suffix : Program Outer,
      assemblePreRetain before save pin arenaPin exit reload after = before ++ suffix ∧
      0 < suffix.size := by
  let saved := before ++ save.toArray
  let lifted := exitBody (oi := oi) (ow := ow) pin arenaPin exit saved.size
  refine ⟨save.toArray ++ lifted ++ reload.toArray ++ after, ?_, ?_⟩
  · change (((before ++ save.toArray) ++ lifted) ++ reload.toArray) ++ after = _
    simp only [Array.append_assoc]
  · simp only [Array.size_append]
    omega

theorem assemblePreRetain_correct (before : Program Outer) (save : List (Instr bits 17))
    (pin arenaPin : Word bits) (exit : Array (Instr bits 16))
    (reload : List (Instr bits 17)) (after : Program Outer) (tailRoom : 0 < after.size) :
    let code := assemblePreRetain before save pin arenaPin exit reload after
    let exitEntry := before.size + save.length
    let reloadEntry := exitEntry + 4 * exit.size
    Placed code before.size save ∧
      BodyRelocated rfl pin arenaPin exit code exitEntry ∧
      Placed code reloadEntry reload ∧
      reloadEntry + reload.length < code.size ∧
      code.size = reloadEntry + reload.length + after.size := by
  let saved := before ++ save.toArray
  let exitCode := exitBody (oi := oi) (ow := ow) pin arenaPin exit saved.size
  let exited := saved ++ exitCode
  let resumed := exited ++ reload.toArray
  let code := assemblePreRetain before save pin arenaPin exit reload after
  have prefixSize : saved.size = before.size + save.length := by simp [saved]
  have exitSize : exitCode.size = 4 * exit.size := exitBody_size _ _ _ _
  have exitedSize : exited.size = before.size + save.length + 4 * exit.size := by
    rw [show exited = saved ++ exitCode from rfl, Array.size_append, prefixSize, exitSize]
  have resumedSize : resumed.size = before.size + save.length + 4 * exit.size + reload.length := by
    simp only [resumed, Array.size_append, List.size_toArray, exitedSize]
  have codeEq : code = resumed ++ after := rfl
  have codeSize : code.size = resumed.size + after.size := by rw [codeEq, Array.size_append]
  have writePlaced : Placed code before.size save := by
    rw [codeEq]
    change Placed (((before ++ save.toArray) ++ exitCode) ++ reload.toArray ++ after) before.size save
    simpa only [Array.append_assoc] using placed_append before (exitCode ++ reload.toArray ++ after) save
  have lifted : BodyRelocated rfl pin arenaPin exit code saved.size := by
    intro i inside op found
    have first : saved.size + i < exited.size := by rw [← prefixSize] at exitedSize; omega
    have inResume : saved.size + i < resumed.size := by omega
    rw [codeEq, Array.getElem?_append_left inResume]
    change (exited ++ reload.toArray)[saved.size + i]? = _
    rw [Array.getElem?_append_left first]
    change (saved ++ exitCode)[saved.size + i]? = _
    rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    change (exitBody (oi := oi) (ow := ow) pin arenaPin exit saved.size)[i]? = _
    rw [exitBody, Array.getElem?_map, Array.getElem?_extract]
    simp [liftCode_size, show min (4 * exit.size) (4 * exit.size + 1) = 4 * exit.size by omega, inside, found]
  have reloadPlaced : Placed code exited.size reload := by
    rw [codeEq]
    exact placed_append exited after reload
  refine ⟨writePlaced, prefixSize ▸ lifted, exitedSize ▸ reloadPlaced, ?_, ?_⟩
  · rw [codeSize, resumedSize]; omega
  · rw [codeSize, resumedSize]

/-- Pre-retain ROM segment through `lookupReload` (`t9`), omitting the lookup/retain worker. -/
def preRetain_with_entry (before : Program Outer) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (controls : RamOwnerExitEntry.Control outerCap)
    (pins : RamOwnerExitEntry.Pins bits) (stageCap : Word bits) (wide : 5969 < 2 ^ bits)
    (after : Program Outer) : Program Outer :=
  let prep := RamOwnerExitGraphEntry.block
    (exitEntryBody (oi := oi) (ow := ow) controls row slots pins stageCap wide) (before.size + 33 + 26)
  assemblePreRetain before ((RamOwnerPayload.block wide ++ writeLookupArgs (ow := ow) row slots) ++ prep)
    pins.graphInput pins.graphWork
    (exitProgram (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
      (lookupWidth wide) pins.localInput pins.localWork)
    (lookupReload (ow := ow) row (descriptorWidth wide)) after

theorem preRetain_with_entry_prefix (before : Program Outer) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (controls : RamOwnerExitEntry.Control outerCap)
    (pins : RamOwnerExitEntry.Pins bits) (stageCap : Word bits) (wide : 5969 < 2 ^ bits)
    (after : Program Outer) (last : 0 < after.size) :
    ∃ suffix : Program Outer,
      preRetain_with_entry (hi := hi) (hw := hw) (hn := hn)
        before row slots controls pins stageCap wide after = before ++ suffix ∧
      0 < suffix.size :=
  assemblePreRetain_prefix before _ pins.graphInput pins.graphWork _ _ after last

theorem preRetain_with_entry_correct (before : Program Outer) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (controls : RamOwnerExitEntry.Control outerCap)
    (pins : RamOwnerExitEntry.Pins bits) (stageCap : Word bits) (wide : 5969 < 2 ^ bits)
    (after : Program Outer) (last : 0 < after.size) :
    let prepBody := RamOwnerPrefixSources.graphCode
      (RamOwnerExitEntry.program (hi := oi) (hw := ow) controls row slots pins stageCap
        (Nat.lt_trans (by decide : 16 < 5969) wide)).code
    let exit := RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn
      (Nat.le_of_lt (Nat.lt_trans (by decide : 100 < 5950) (lookupWidth wide))) pins.localInput pins.localWork
    let code := preRetain_with_entry (hi := hi) (hw := hw) (hn := hn)
      before row slots controls pins stageCap wide after
    let prepEntry := before.size + 33 + 26
    let exitEntry := prepEntry + prepBody.size
    let reloadEntry := exitEntry + 4 * exit.size
    let lookupEntry := reloadEntry + 13
    Placed code before.size (RamOwnerPayload.block wide) ∧
      Placed code (before.size + 33) (writeLookupArgs (ow := ow) row slots) ∧
      Installed prepBody code prepEntry exitEntry ∧
      BodyRelocated rfl pins.graphInput pins.graphWork exit code exitEntry ∧
      Placed code reloadEntry (lookupReload (ow := ow) row ⟨16, Nat.lt_trans (by decide : 16 < 5969) wide⟩) ∧
      lookupEntry < code.size ∧ code.size = lookupEntry + after.size := by
  intro prepBody exit code prepEntry exitEntry reloadEntry lookupEntry
  let prep := RamOwnerExitGraphEntry.block prepBody prepEntry
  have prepLen : prep.length = prepBody.size := RamOwnerExitGraphEntry.block_length prepBody prepEntry
  have hPayloadLen : (RamOwnerPayload.block wide).length = 33 := rfl
  have hReloadLen : (lookupReload (ow := ow) row (descriptorWidth wide)).length = 13 := rfl
  have hCodeEq : code = assemblePreRetain before ((RamOwnerPayload.block wide ++ writeLookupArgs (ow := ow) row slots) ++ prep)
      pins.graphInput pins.graphWork
      (exitProgram (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
        (lookupWidth wide) pins.localInput pins.localWork)
      (lookupReload (ow := ow) row (descriptorWidth wide)) after := rfl
  have hExitEq : exit = exitProgram (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
      (lookupWidth wide) pins.localInput pins.localWork := rfl
  have hDesc : (⟨16, Nat.lt_trans (by decide : 16 < 5969) wide⟩ : Word bits) = descriptorWidth wide := rfl
  dsimp only [prepEntry, exitEntry, reloadEntry, lookupEntry]
  rw [hCodeEq, hExitEq, hDesc]
  obtain ⟨hSave, hExit, hReload, hRoom, hSz⟩ :=
    assemblePreRetain_correct before ((RamOwnerPayload.block wide ++ writeLookupArgs (ow := ow) row slots) ++ prep)
      pins.graphInput pins.graphWork
      (exitProgram (hi := hi) (hw := hw) (hs := Nat.le_of_lt stageCap.isLt) (hn := hn)
        (lookupWidth wide) pins.localInput pins.localWork)
      (lookupReload (ow := ow) row (descriptorWidth wide)) after last
  have hBeforeExit := Placed_append_left hSave
  have hPay := Placed_append_left hBeforeExit
  have hArgs := Placed_append_right hBeforeExit
  rw [hPayloadLen] at hArgs
  have hPrepPl := Placed_append_right hSave
  rw [List.length_append, ← Nat.add_assoc, hPayloadLen,
    RamOwnerCallEntry.writeLookupArgs_length] at hPrepPl
  have hPrepInst : Installed prepBody _ (before.size + 33 + 26) (before.size + 33 + 26 + prepBody.size) :=
    RamOwnerExitGraphEntry.block_installed hPrepPl (by
      rw [List.length_append, List.length_append, hPayloadLen,
        RamOwnerCallEntry.writeLookupArgs_length, prepLen] at hRoom
      omega)
  refine ⟨hPay, hArgs, hPrepInst, ?_, ?_, ?_, ?_⟩
  · simpa only [List.length_append, Nat.add_assoc, hPayloadLen,
      RamOwnerCallEntry.writeLookupArgs_length, prepLen] using hExit
  · simpa only [List.length_append, Nat.add_assoc, hPayloadLen,
      RamOwnerCallEntry.writeLookupArgs_length, prepLen] using hReload
  · rw [List.length_append, List.length_append, hPayloadLen,
      RamOwnerCallEntry.writeLookupArgs_length, prepLen, hReloadLen] at hRoom
    simpa only [Nat.add_assoc] using hRoom
  · rw [List.length_append, List.length_append, hPayloadLen,
      RamOwnerCallEntry.writeLookupArgs_length, prepLen, hReloadLen] at hSz
    simpa only [Nat.add_assoc] using hSz

/-- The source phases use the graph workspace, then the exit and lookup
workers use the allocated owner slice. -/
def program_with_sources (before : Program Outer) {prefixCap : Nat}
    (prefixFits : prefixCap ≤ outerCap) (word : outerCap < 2^bits)
    (row : LookupResumeRow outerCap) (slots : Slots bits outerCap)
    (controls : RamOwnerExitEntry.Control outerCap) (copyTable : Word bits)
    (pins : RamOwnerExitEntry.Pins bits) (stageCap : Word bits) (wide : 5969 < 2^bits)
    (after : Program Outer) : Program Outer :=
  let sources := RamOwnerSourceTrace.program before prefixFits word
    (Nat.lt_trans (by decide : 37 < 5969) wide) controls row copyTable
  program_with_entry (hi := hi) (hw := hw) (hn := hn) sources row slots controls pins stageCap wide after

/-- Keep the source return addresses valid when the owner constructor is
attached. The nonempty suffix includes the exact exit and lookup ROM. -/
theorem program_with_sources_prefix (before : Program Outer) {prefixCap : Nat}
    (prefixFits : prefixCap ≤ outerCap) (word : outerCap < 2^bits)
    (row : LookupResumeRow outerCap) (slots : Slots bits outerCap)
    (controls : RamOwnerExitEntry.Control outerCap) (copyTable : Word bits)
    (pins : RamOwnerExitEntry.Pins bits) (stageCap : Word bits) (wide : 5969 < 2^bits)
    (after : Program Outer) (tailRoom : 0 < after.size) :
    let sources := RamOwnerSourceTrace.program before prefixFits word
      (Nat.lt_trans (by decide : 37 < 5969) wide) controls row copyTable
    ∃ suffix : Program Outer,
      program_with_sources (hi := hi) (hw := hw) (hn := hn)
        before prefixFits word row slots controls copyTable pins stageCap wide after = sources ++ suffix ∧
      0 < suffix.size := by
  intro sources
  unfold program_with_sources program_with_entry program
  exact assemble_prefix sources _ _ _ _ _ _ _ _ after tailRoom

end Concrete

end PaperB.StaticLookup.RamOwnerGraphROM
