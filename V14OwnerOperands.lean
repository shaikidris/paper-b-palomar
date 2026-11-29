module

public import PaperB.RamOwnerFamilyLoopParts
import Lean

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14OwnerOperands

open Machine (Word)
open RamProgram
open StaticLookup
open RamOwnerCompleteIter (IterSlots metaAndControlsBlock)
open RamOwnerExitEntry (Control Pins)
open RamOwnerCallEntry (Slots LookupResumeRow)

set_option maxRecDepth 4096 in
/-- The metadata code reads the capacity from one literal at offset 34. -/
theorem metadata_patch {bits outerCap : Nat}
    (entry : Nat) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (old value : Word bits)
    (fit : outerCap < 2 ^ bits) (wide : 16 < 2 ^ bits) :
    metaAndControlsBlock entry it ctrl saved value fit wide =
      (metaAndControlsBlock entry it ctrl saved old fit wide).set 34 (.imm 3 value) := by
  rfl

set_option maxRecDepth 4096 in
/-- The exit-entry code reads the same capacity at offset 25. -/
theorem exitEntry_patch {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (ctrl : Control workCap) (saved : LookupResumeRow workCap)
    (slots : Slots bits workCap) (pins : Pins bits) (old value : Word bits)
    (wide : 16 < 2 ^ bits) :
    (RamOwnerExitEntry.program (hi := hi) (hw := hw) ctrl saved slots pins value wide).code.toList =
      (RamOwnerExitEntry.program (hi := hi) (hw := hw) ctrl saved slots pins old wide).code.toList.set
        25 (.imm ⟨14, by change 14 < 16; decide⟩ value) := by
  simp only [RamOwnerExitEntry.program, RamQuotientSeed.opsPhase, embedProgram,
    RamLayoutStraight.phase, RamForestProgram.Sweep.mkPhase,
    RamProgram.FixedROM.Phase.ofLast, Array.toList_map]
  rfl

/-- Embedding the entry program in the graph worker and relocating its
return preserves the position of the capacity operand. -/
theorem exitEntry_returning_patch {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (ctrl : Control workCap) (saved : LookupResumeRow workCap)
    (slots : Slots bits workCap) (pins : Pins bits) (old value : Word bits)
    (wide : 16 < 2 ^ bits) (entry continuation : Nat) :
    let body := fun operand => RamOwnerPrefixSources.graphCode
      (RamOwnerExitEntry.program (hi := hi) (hw := hw) ctrl saved slots pins operand wide).code
    (RamOwnerReturn.returningBlock (body value) entry continuation).toList =
      (RamOwnerReturn.returningBlock (body old) entry continuation).toList.set
        25 (.imm 14 value) := by
  dsimp only
  simp only [RamOwnerReturn.returningBlock, RamOwnerPrefixSources.graphCode, embedProgram,
    Array.toList_map, exitEntry_patch (old := old) (value := value), List.map_set]
  rfl

open PaperB.StaticLookup.RamOwnerFamilyLoop (compileVM encodeInstrAt vmStride)

private theorem compileVM_get {bits regs inputCap workCap subIn subWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hsi : subIn ≤ 2 ^ bits} {hsw : subWork ≤ 2 ^ bits}
    (wide : 24 < 2 ^ bits) (registers : regs ≤ 17) (base returnPC : Nat)
    (code : Program (Layout.mk regs subIn subWork hsi hsw)) (i : Nat)
    (atSource : i / vmStride < code.size)
    (atTarget : i < (compileVM (hi := hi) (hw := hw) wide registers base returnPC code).size) :
    (compileVM (hi := hi) (hw := hw) wide registers base returnPC code)[i] =
      encodeInstrAt wide registers base returnPC (i / vmStride) code[i / vmStride] (i % vmStride) := by
  simp only [compileVM, Array.getElem_ofFn]

/-- Updating a virtual immediate changes only the first native instruction
in its slot. The remaining nine instructions depend on its register, but
carry no copy of its literal. -/
theorem compileVM_patchImm {bits regs inputCap workCap subIn subWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hsi : subIn ≤ 2 ^ bits} {hsw : subWork ≤ 2 ^ bits}
    (wide : 24 < 2 ^ bits) (registers : regs ≤ 17) (base returnPC : Nat)
    (code : Program (Layout.mk regs subIn subWork hsi hsw))
    (j : Nat) (fits : j < code.size) (dst : Fin regs) (old value : Word bits)
    (literal : code[j] = .imm dst old) :
    let compile := compileVM (hi := hi) (hw := hw) wide registers base returnPC
    let offset := vmStride * j
    let edit := encodeInstrAt wide registers base returnPC j (.imm dst value) 0
    compile (code.set j (.imm dst value) fits) =
      (compile code).set offset edit
        (by rw [PaperB.StaticLookup.RamOwnerFamilyLoop.compileVM_size]
            unfold offset vmStride; omega) := by
  dsimp only
  apply Array.ext
  · simp [compileVM]
  · intro i il ir
    have hleft : i / vmStride < (code.set j (.imm dst value) fits).size := by
      apply Nat.div_lt_of_lt_mul
      simpa [compileVM] using il
    have hright : i / vmStride < code.size := by
      simpa only [Array.size_set] using hleft
    rw [Array.getElem_set]
    have atLeft := compileVM_get wide registers base returnPC
      (code.set j (.imm dst value) fits) i hleft il
    rw [atLeft]
    by_cases replaced : vmStride * j = i
    · subst i
      simp [vmStride]
    · rw [ite_eq_right replaced, compileVM_get wide registers base returnPC code i hright]
      rw [Array.getElem_set]
      by_cases same : j = i / vmStride
      · simp only [← same, literal]
        have nonzero : i % vmStride ≠ 0 := by unfold vmStride at *; omega
        cases off : i % vmStride with
        | zero => exact (nonzero off).elim
        | succ k => cases k with
          | zero => rfl
          | succ k => cases k with
            | zero => rfl
            | succ k => cases k with
              | zero => rfl
              | succ _ => rfl
      · rw [ite_eq_right same]

private theorem listSet_left {α : Type} (front back : List α) (i : Nat) (v : α)
    (fit : i < front.length) :
    (front ++ back).set i v = front.set i v ++ back := by
  induction front generalizing i with
  | nil => simp at fit
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at fit
      simp only [List.cons_append, List.set_cons_succ, ih j fit]

private theorem listSet_right {α : Type} (front back : List α) (i : Nat) (v : α) :
    (front ++ back).set (front.length + i) v = front ++ back.set i v := by
  induction front with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.set_cons_succ, ih]

open Lean in
local macro "pre_meta" "(" name:str "," b:term "," oi:term "," ow:term "," oiFit:term "," owFit:term "," i:term "," w:term "," hi:term "," hw:term "," before:term "," it:term "," ctrl:term "," row:term "," pins:term "," cap:term "," word:term "," wide:term ")" : term => do
  let base := (Name.num `_private.PaperB.RamOwnerCompleteIter 0) ++
    `PaperB.StaticLookup.RamOwnerCompleteIter
  let ident := mkIdent (Name.str base name.getString)
  `(@$ident $b $oi $ow $oiFit $owFit $i $w $hi $hw $before $it $ctrl $row $pins $cap $word $wide)

open Lean in
local macro "pre_stage" "(" b:term "," oi:term "," ow:term "," oiFit:term "," owFit:term "," i:term "," w:term "," hi:term "," hw:term "," before:term "," it:term "," pins:term "," word:term "," wide:term ")" : term => do
  let base := (Name.num `_private.PaperB.RamOwnerCompleteIter 0) ++
    `PaperB.StaticLookup.RamOwnerCompleteIter.preStage
  `(@$(mkIdent base) $b $oi $ow $oiFit $owFit $i $w $hi $hw $before $it $pins $word $wide)

open Lean Elab Tactic in
local elab "unfold_pre_metadata" : tactic => do
  let n := (Name.num `_private.PaperB.RamOwnerCompleteIter 0) ++
    `PaperB.StaticLookup.RamOwnerCompleteIter.preMetadata
  evalTactic (← `(tactic| unfold $(mkIdent n)))

set_option maxHeartbeats 1000000 in
/-- The complete metadata prefix changes exactly one instruction.
The counted forest and source copies occupy the unchanged prefix. -/
theorem preMetadata_patch {bits outerIn outerCap inputCap workCap : Nat}
    {oi : outerIn ≤ 2 ^ bits} {ow : outerCap ≤ 2 ^ bits}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (before : Program (Layout.mk 17 outerIn outerCap oi ow))
    (it : IterSlots outerCap) (ctrl : Control outerCap) (row : LookupResumeRow outerCap)
    (pins : Pins bits) (old value : Word bits)
    (word : outerCap < 2 ^ bits) (wide : 5969 < 2 ^ bits) :
    let wide30 : 30 ≤ 2 ^ bits := Nat.le_of_lt (Nat.lt_trans (by decide : 30 < 5969) wide)
    let codeStart := pre_stage(bits, outerIn, outerCap, oi, ow, inputCap, workCap, hi, hw,
      before, it, pins, word, wide30)
    (pre_meta("preMetadata", bits, outerIn, outerCap, oi, ow, inputCap, workCap, hi, hw,
      before, it, ctrl, row, pins, value, word, wide)).toList =
      (pre_meta("preMetadata", bits, outerIn, outerCap, oi, ow, inputCap, workCap, hi, hw,
        before, it, ctrl, row, pins, old, word, wide)).toList.set (codeStart.size + 34) (.imm 3 value) := by
  dsimp only
  unfold_pre_metadata
  dsimp only
  simp only [Array.toList_append]
  rw [metadata_patch (old := old) (value := value), listSet_left]
  · rw [← Array.length_toList, listSet_right]
  · rw [List.length_append, RamOwnerCompleteIter.metaAndControlsBlock_length,
      Array.length_toList]
    omega

open RamOwnerPrefixSources (graphCode)

set_option maxHeartbeats 1000000 in
theorem exitEntry_block_patch {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (ctrl : Control workCap) (saved : LookupResumeRow workCap)
    (slots : Slots bits workCap) (pins : Pins bits) (old value : Word bits)
    (wide : 16 < 2 ^ bits) (entry : Nat) :
    let body := fun (w : Word bits) => graphCode
      (RamOwnerExitEntry.program (hi := hi) (hw := hw) ctrl saved slots pins w wide).code
    RamOwnerExitGraphEntry.block (body value) entry =
      (RamOwnerExitGraphEntry.block (body old) entry).set 25 (.imm 14 value) := by
  dsimp only
  let body := fun (w : Word bits) => graphCode
    (RamOwnerExitEntry.program (hi := hi) (hw := hw) ctrl saved slots pins w wide).code
  change RamOwnerExitGraphEntry.block (body value) entry =
    (RamOwnerExitGraphEntry.block (body old) entry).set 25 (.imm 14 value)
  have lengths : (body value).size = (body old).size := by
    unfold body graphCode
    rw [size_embedProgram, size_embedProgram]
    have same := congrArg List.length (exitEntry_patch (hi := hi) (hw := hw) ctrl saved slots pins old value wide)
    simpa only [Array.length_toList, List.length_set] using same
  unfold RamOwnerExitGraphEntry.block
  rw [lengths]
  exact exitEntry_returning_patch ctrl saved slots pins old value wide entry (entry + (body old).size)

/-- Install the two immediate changes in the outer pre-retain code.
Their positions survive appending the lifted exit worker and reload
because neither change alters the length of the prefix. -/
theorem assemblePreRetain_patch {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (before before' : Program (Layout.mk 17 inputCap workCap hi hw))
    (save save' : List (Instr bits 17))
    (pin arena : Word bits) (exit : Array (Instr bits 16))
    (reload : List (Instr bits 17)) (after : Program (Layout.mk 17 inputCap workCap hi hw))
    (i j : Nat) (a b : Instr bits 17) (iFits : i < before.size)
    (jFits : j < save.length)
    (headPatch : before'.toList = before.toList.set i a)
    (savePatch : save' = save.set j b) :
    (RamOwnerGraphROM.assemblePreRetain before' save' pin arena exit reload after).toList =
      ((RamOwnerGraphROM.assemblePreRetain before save pin arena exit reload after).toList.set i a).set
        (before.size + j) b := by
  have headSize : before'.size = before.size := by
    have same := congrArg List.length headPatch
    simpa only [Array.length_toList, List.length_set] using same
  have saveSize : save'.length = save.length := by
    rw [savePatch, List.length_set]
  unfold RamOwnerGraphROM.assemblePreRetain
  dsimp only
  simp only [Array.size_append, List.size_toArray, headSize, saveSize,
    Array.toList_append]
  rw [headPatch, savePatch]
  simp only [List.append_assoc]
  rw [listSet_left before.toList _ i a (by simpa only [Array.length_toList] using iFits)]
  have len : (before.toList.set i a).length = before.size := by simp
  rw [← len, listSet_right, listSet_left save _ j b jFits]

open RamOwnerCallEntry (writeLookupArgs writeLookupArgs_length)
open RamOwnerExitGraphEntry (block_length)

open Lean Elab Tactic in
local elab "unfold_owner_entry" : tactic => do
  let root := (Name.num `_private.PaperB.RamOwnerGraphROM 0) ++
    `PaperB.StaticLookup.RamOwnerGraphROM
  let names := #["exitEntryBody", "exitProgram"].map
    fun suffix => mkIdent (Name.str root suffix)
  evalTactic (← `(tactic| unfold $names:ident*))

private theorem exitEntryCodeSize {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (ctrl : Control workCap) (saved : LookupResumeRow workCap) (slots : Slots bits workCap)
    (pins : Pins bits) (cap : Word bits) (wide : 16 < 2 ^ bits) :
    (graphCode (RamOwnerExitEntry.program (hi := hi) (hw := hw)
      ctrl saved slots pins cap wide).code).size = 38 := by
  simp only [graphCode, embedProgram, Array.size_map, RamOwnerExitEntry.program,
    RamQuotientSeed.opsPhase, RamLayoutStraight.phase, RamForestProgram.Sweep.mkPhase,
    RamProgram.FixedROM.Phase.ofLast, List.size_toArray, List.length_append, List.length_map]
  rfl

set_option maxHeartbeats 1600000 in
theorem preRetain_withEntry_patch {bits outerIn outerCap ownerIn ownerCap exitCap : Nat}
    {oi : outerIn ≤ 2 ^ bits} {ow : outerCap ≤ 2 ^ bits}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    (before before' : Program (Layout.mk 17 outerIn outerCap oi ow))
    (row : LookupResumeRow outerCap) (slots : Slots bits outerCap) (ctrl : Control outerCap)
    (pins : Pins bits) (old value : Word bits) (wide : 5969 < 2 ^ bits)
    (after : Program (Layout.mk 17 outerIn outerCap oi ow))
    (i : Nat) (a : Instr bits 17) (iFits : i < before.size)
    (headPatch : before'.toList = before.toList.set i a)
    (exitSame :
      RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt value.isLt) hn
        (by omega : 100 ≤ 2 ^ bits) pins.localInput pins.localWork =
      RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt old.isLt) hn
        (by omega : 100 ≤ 2 ^ bits) pins.localInput pins.localWork) :
    (RamOwnerGraphROM.preRetain_with_entry (hi := hi) (hw := hw) (hn := hn) before'
      row slots ctrl pins value wide after).toList =
      ((RamOwnerGraphROM.preRetain_with_entry (hi := hi) (hw := hw) (hn := hn) before
        row slots ctrl pins old wide after).toList.set i a).set (before.size + 84) (.imm 14 value) := by
  have headSize : before'.size = before.size := by
    have same := congrArg List.length headPatch
    simpa only [Array.length_toList, List.length_set] using same
  unfold RamOwnerGraphROM.preRetain_with_entry
  dsimp only
  unfold_owner_entry
  erw [headSize, exitSame]
  let entry := before.size + 33 + 26
  let prelude := RamOwnerPayload.block wide ++ writeLookupArgs (ow := ow) row slots
  let w16 := Nat.lt_trans (by decide : 16 < 5969) wide
  let oldBlock := RamOwnerExitGraphEntry.block
    (graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow) ctrl row slots pins old w16).code) entry
  let newBlock := RamOwnerExitGraphEntry.block
    (graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow) ctrl row slots pins value w16).code) entry
  have blockPatch : newBlock = oldBlock.set 25 (.imm 14 value) :=
    exitEntry_block_patch ctrl row slots pins old value w16 entry
  have blockSize : oldBlock.length = 38 := by
    unfold oldBlock
    rw [block_length, exitEntryCodeSize]
  have preludeSize : prelude.length = 59 := by
    unfold prelude
    rw [List.length_append, writeLookupArgs_length]
    rfl
  have savePatch : prelude ++ newBlock = (prelude ++ oldBlock).set 84 (.imm 14 value) := by
    have index : prelude.length + 25 = 84 := by simp [preludeSize]
    rw [← index, listSet_right, blockPatch]
  have saveFits : 84 < (prelude ++ oldBlock).length := by
    rw [List.length_append, preludeSize, blockSize]
    decide
  exact assemblePreRetain_patch before before' (prelude ++ oldBlock) (prelude ++ newBlock)
    _ _ _ _ after i 84 a (.imm 14 value) iFits saveFits headPatch savePatch


/-- Both capacity literals in the actual virtual program, before native compilation. -/
theorem preProgram_patch {bits outerIn outerCap ownerIn ownerCap exitCap : Nat}
    {oi : outerIn ≤ 2 ^ bits} {ow : outerCap ≤ 2 ^ bits}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    (before : Program (Layout.mk 17 outerIn outerCap oi ow))
    (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved row : LookupResumeRow outerCap) (slots : Slots bits outerCap) (pins : Pins bits)
    (old value : Word bits) (fit : outerCap < 2 ^ bits) (wide : 5969 < 2 ^ bits)
    (after : Program (Layout.mk 17 outerIn outerCap oi ow))
    (exitSame :
      RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt value.isLt) hn
        (by omega : 100 ≤ 2 ^ bits) pins.localInput pins.localWork =
      RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt old.isLt) hn
        (by omega : 100 ≤ 2 ^ bits) pins.localInput pins.localWork) :
    let stg := pre_stage(bits, outerIn, outerCap, oi, ow, ownerIn, ownerCap, hi, hw,
      before, it, pins, fit, (by omega : 30 ≤ 2 ^ bits))
    (RamOwnerCompleteIter.preProgram (hi := hi) (hw := hw) (hn := hn) before
      it ctrl saved row slots pins value fit wide after).toList =
    ((RamOwnerCompleteIter.preProgram (hi := hi) (hw := hw) (hn := hn) before
      it ctrl saved row slots pins old fit wide after).toList.set (stg.size + 34) (.imm 3 value)).set
        (stg.size + 146) (.imm 14 value) := by
  intro stg
  let m := pre_meta("preMetadata", bits, outerIn, outerCap, oi, ow, ownerIn, ownerCap, hi, hw,
    before, it, ctrl, saved, pins, old, fit, wide)
  let m' := pre_meta("preMetadata", bits, outerIn, outerCap, oi, ow, ownerIn, ownerCap, hi, hw,
    before, it, ctrl, saved, pins, value, fit, wide)
  have mSize : m.size = stg.size + 62 := by
    dsimp only [m]
    unfold_pre_metadata
    dsimp only
    simp only [Array.size_append, List.size_toArray, RamOwnerCompleteIter.metaAndControlsBlock_length,
      List.length_cons, List.length_nil]
    rfl
  have edit : m'.toList = m.toList.set (stg.size + 34) (.imm 3 value) :=
    preMetadata_patch before it ctrl saved pins old value fit wide
  have inBounds : stg.size + 34 < m.size := by omega
  have patched := preRetain_withEntry_patch m m' row slots ctrl pins old value wide after
    (stg.size + 34) (.imm 3 value) inBounds edit exitSame
  rw [mSize, show stg.size + 62 + 84 = stg.size + 146 by omega] at patched
  exact patched


open RamOwnerFamilyLoop (vPreCode vOuterIn vOuterCap vOwnerIn vOwnerCap vExitCap
  v_caps_lt vIt vCtrl vRow vSlots vPins)

section VirtualCapacity

variable {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap)

def vCapacity : Word bits :=
  ⟨workCap / 64, Nat.lt_of_le_of_lt
      (by unfold vExitCap RamOwnerFamilyLoop.vSb; omega)
      (v_caps_lt hw wide arena).2.2.2.2.2⟩

/-- The same virtual program, with the stage-capacity immediate explicit. -/
def vPreAt (capacity : Word bits) :
    Program (Layout.mk 17 (vOuterIn workCap) (vOuterCap workCap)
      (v_caps_lt hw wide arena).1 (Nat.le_of_lt (v_caps_lt hw wide arena).2.1)) :=
  RamOwnerCompleteIter.preProgram (oi := (v_caps_lt hw wide arena).1)
    (ow := Nat.le_of_lt (v_caps_lt hw wide arena).2.1)
    (hi := (v_caps_lt hw wide arena).2.2.1) (hw := (v_caps_lt hw wide arena).2.2.2.1)
    (hn := (v_caps_lt hw wide arena).2.2.2.2.1)
    #[] (vIt workCap arena) (vCtrl workCap arena) (vRow workCap arena) (vRow workCap arena)
    (vSlots workCap wide arena) (vPins wide) capacity
    (v_caps_lt hw wide arena).2.1 wide #[.halt]

set_option maxHeartbeats 1000000 in
theorem vPreAt_actual : vPreAt hw wide arena (vCapacity (hw := hw) (wide := wide) (arena := arena)) = vPreCode hw wide arena := rfl

/-- The first section of the virtual pre-program, before either changing word. -/
def vStagePC : Nat :=
  (pre_stage(bits, (vOuterIn workCap), (vOuterCap workCap), ((v_caps_lt hw wide arena).1),
    (Nat.le_of_lt (v_caps_lt hw wide arena).2.1), (vOwnerIn workCap), (vOwnerCap workCap),
    ((v_caps_lt hw wide arena).2.2.1), ((v_caps_lt hw wide arena).2.2.2.1), #[],
    (vIt workCap arena), (vPins wide), ((v_caps_lt hw wide arena).2.1), (by omega : 30 ≤ 2 ^ bits))).size

end VirtualCapacity


set_option maxHeartbeats 1200000 in
/-- Both capacity load sites are inside the output, even in the zero image. -/
theorem vStagePC_fits {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (capacity : Word bits) :
    vStagePC hw wide arena + 146 < (vPreAt hw wide arena capacity).size := by
  unfold vPreAt RamOwnerCompleteIter.preProgram
  dsimp only
  unfold RamOwnerGraphROM.preRetain_with_entry
  dsimp only
  unfold_owner_entry
  unfold RamOwnerGraphROM.assemblePreRetain
  dsimp only
  unfold_pre_metadata
  dsimp only
  simp only [Array.size_append, List.size_toArray, RamOwnerCompleteIter.metaAndControlsBlock_length,
    List.length_append, writeLookupArgs_length, block_length,
    List.length_cons, List.length_nil, vStagePC]
  have payload : (RamOwnerPayload.block wide).length = 33 := rfl
  have entry := exitEntryCodeSize (hi := (v_caps_lt hw wide arena).1)
    (hw := Nat.le_of_lt (v_caps_lt hw wide arena).2.1)
    (vCtrl workCap arena) (vRow workCap arena) (vSlots workCap wide arena) (vPins wide)
    capacity (by omega : 16 < 2 ^ bits)
  erw [payload, entry]
  omega

end PaperB.RamV14OwnerOperands

#print axioms PaperB.RamV14OwnerOperands.metadata_patch
#print axioms PaperB.RamV14OwnerOperands.exitEntry_patch

#print axioms PaperB.RamV14OwnerOperands.compileVM_patchImm

#print axioms PaperB.RamV14OwnerOperands.exitEntry_returning_patch

#print axioms PaperB.RamV14OwnerOperands.preMetadata_patch

#print axioms PaperB.RamV14OwnerOperands.exitEntry_block_patch

#print axioms PaperB.RamV14OwnerOperands.assemblePreRetain_patch

#print axioms PaperB.RamV14OwnerOperands.preRetain_withEntry_patch

#print axioms PaperB.RamV14OwnerOperands.preProgram_patch

#print axioms PaperB.RamV14OwnerOperands.vPreAt_actual

#print axioms PaperB.RamV14OwnerOperands.vStagePC_fits
