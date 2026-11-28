module

public import PaperB.RamOwnerPackedForest
public import PaperB.RamOwnerExitSlice
public import PaperB.RamOwnerPrefixSources
public import PaperB.RamOwnerReturn

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

namespace PaperB.StaticLookup.RamOwnerLiveForest

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamForestProgram (layout)
open RamForestProgram.RawBuild
open ForestHead (Vertex)
open LabelledQuotient
open RamForestProgram.Finish (packedPayload fullPackedFinishProgram)
open RamForestProgram.Sweep (slNext)
open RamOwnerReturn (Installed returningBlock installed_append return_run
  returningBlock_size installed_returning counted_reassoc fetch_after_returning
  fetch_halt_suffix)
open RetainedProperLoss (packWordColumns)
open RamDataSliceAdapter (BodyRelocated SliceConfig liftCode liftCode_size liftRunWithPayload
  liftProgram_relocated_steps)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "Raw" => layout bits inputCap workCap hi hw
local notation "Owner" => outerLayout bits inputCap workCap hi hw

/-- A single raw run produced both the packed forest and the rank,
jump, and endpoint banks. The finish overwrites the low count cell;
the staging worker needs the count separately. -/
def PackedBanks (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (width : 1+18*H.vertexCount < 2^bits) (mem : Array (Word bits)) : Prop :=
  ∃ (rank : Vertex H → Nat) (F : JumpForest) (origin : Array (Word bits))
    (sweep : CompletedSweep H rank F origin),
    let words := packWordColumns sweep.reader width
    ForestColumns H rank F origin ∧ origin.size = mem.size ∧ words.wordCount ≤ mem.size ∧
    mem.extract 0 words.wordCount = packedPayload words ∧
    ∀ j : Nat, ranksBase H.vertexCount H.arcCount ≤ j → mem[j]? = origin[j]?

private def ownerMap : ArenaMap Raw Owner := fun i => ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩

private theorem ownerMap_inj {a b : Fin 15} (equal : ownerMap (hi := hi) (hw := hw) a = ownerMap b) : a = b :=
  Fin.ext (congrArg (fun r : Fin 16 => r.val) equal)

def program (wide : 30 ≤ 2^bits) : Program Owner :=
  embedProgram ownerMap (modeLargeBuildProgram hi hw
    (Nat.le_trans (by decide : 8 ≤ 30) wide) (.cutoff wide))

private def rawView (s : State Owner) : State Raw :=
  ⟨s.regs.extract 0 15,s.data,0,by rw [Array.size_extract,s.regs_size]; rfl,s.data_size⟩

private theorem rawView_reg (s : State Owner) (r : Fin 15) :
    reg (rawView s) r = reg s (ownerMap r) := by
  have found := Array.getElem?_extract (xs := s.regs) (start := 0) (stop := 15) (i := r.val)
  have count : s.regs.size = 16 := s.regs_size
  rw [count,Nat.min_eq_left (by decide : 15 ≤ 16),Nat.sub_zero,ite_eq_left r.isLt,Nat.zero_add] at found
  change (rawView s).regs[r.val]? = s.regs[r.val]? at found
  have small : r.val < (rawView s).regs.size := by rw [(rawView s).regs_size]; exact r.isLt
  have large : r.val < s.regs.size := by rw [s.regs_size]; exact Nat.lt_succ_of_lt r.isLt
  rw [Array.getElem?_eq_getElem small,Array.getElem?_eq_getElem large] at found
  exact Option.some.inj found

/-- The checked cutoff forest runs in the sixteen-register owner
layout with its original instruction count. -/
theorem run_native (wide : 30 ≤ 2^bits) (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (flat : H.IsFlat) (acyclic : H.IsAcyclic) (large : 3 ≤ H.vertexCount)
    (input : Input Owner) (raw : RawQuotientInput (⟨input.words,input.size_eq⟩ : Input Raw) H)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (width : 1+18*H.vertexCount < 2^bits) (start : State Owner) :
    ∃ t work, work ≤ 11654*((H.vertexCount+H.arcCount)*OracleContract.L H.vertexCount) ∧
      run (program (hi := hi) (hw := hw) wide) input work (Phase.initial start) = some ⟨t,work⟩ ∧
      PackedBanks H width t.data := by
  let smallInput : Input Raw := ⟨input.words,input.size_eq⟩
  obtain ⟨rank,F,origin,packed,_,work,sweep,columns,room,words,kept,bound,ran,_,_,_⟩ :=
    RamOwnerPackedForest.run_packed wide H flat acyclic large smallInput raw capacity width (rawView start)
  have before : ArenaAgreement ownerMap (Phase.initial start) (Phase.initial (rawView start)) (Phase.initial start) :=
    ⟨rfl,rfl,rawView_reg start,fun _ _ => rfl⟩
  obtain ⟨steps,stopped,path,halted,count⟩ := run_has_steps_then_halt ran
  obtain ⟨_,t,traced,stop,agreement⟩ := path.embedRegisterFramesWithStore_thenHalt
    (j := input) halted ownerMap_inj rfl before
  have lifted : run (program (hi := hi) (hw := hw) wide) input work (Phase.initial start) = some ⟨t,work⟩ := by
    change work = steps+1 at count
    rw [count]
    exact traced.halts stop
  refine ⟨t,work,bound,lifted,rank,F,origin.data,sweep,columns,
    origin.data_size.trans t.data_size.symm,(t.data_size.symm ▸ room),?_,?_⟩
  · rw [← agreement.data_eq]
    exact words
  · intro j useful
    rw [← agreement.data_eq]
    exact kept j useful

/-- Packed columns and the occupied node count from the same ordered
sweep. The count remains live after the finish reuses its old cell. -/
def CountedBanks (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (width : 1+18*H.vertexCount < 2^bits) (mem : Array (Word bits)) (count : Nat) : Prop :=
  ∃ (rank : Vertex H → Nat) (F : JumpForest) (origin : Array (Word bits))
    (sweep : CompletedSweep H rank F origin),
    let words := packWordColumns sweep.reader width
    count = sweep.reader.out.tables.next ∧ ForestColumns H rank F origin ∧
    origin.size = mem.size ∧ words.wordCount ≤ mem.size ∧
    mem.extract 0 words.wordCount = packedPayload words ∧
    ∀ j : Nat, ranksBase H.vertexCount H.arcCount ≤ j → mem[j]? = origin[j]?

private abbrev countReg : Fin 16 := 15

private theorem ownerMap_ne_count (r : Fin 15) : ownerMap (hi := hi) (hw := hw) r ≠ countReg := by
  intro equal
  have value := congrArg Fin.val equal
  change r.val = 15 at value
  omega

private theorem run_embed (input : Input Owner) (s : State Owner)
    {body : Program Raw} {initial final : State Raw} {work : Nat}
    (memory : initial.data = s.data)
    (regs : ∀ r : Fin 15, reg initial r = reg s (ownerMap r))
    (ran : run body (⟨input.words,input.size_eq⟩ : Input Raw) work (Phase.initial initial) =
      some ⟨final,work⟩) :
    ∃ t, run (embedProgram ownerMap body) input work (Phase.initial s) = some ⟨t,work⟩ ∧
      t.data = final.data ∧ (∀ r : Fin 15, reg final r = reg t (ownerMap r)) ∧
      reg t countReg = reg s countReg := by
  have before : ArenaAgreement ownerMap (Phase.initial s) (Phase.initial initial) (Phase.initial s) :=
    ⟨rfl,memory,regs,fun _ _ => rfl⟩
  obtain ⟨steps,_,path,halted,count⟩ := run_has_steps_then_halt ran
  obtain ⟨_,t,traced,stop,agreement⟩ := path.embedRegisterFramesWithStore_thenHalt
    (j := input) halted ownerMap_inj rfl before
  refine ⟨t,?_,agreement.data_eq.symm,agreement.reg_eq,agreement.frame countReg ownerMap_ne_count⟩
  change work = steps+1 at count
  rw [count]
  exact traced.halts stop

attribute [local irreducible] modeLargeBuildProgram modeLargeFrontPhase fullPackedFinishProgram

private def ownerFront (wide : 30 ≤ 2^bits) : Program Owner :=
  embedProgram ownerMap (modeLargeFrontPhase hi hw (Nat.le_trans (by decide : 8 ≤ 30) wide)
    (.cutoff wide)).code

private def ownerFinish : Program Owner :=
  embedProgram ownerMap (fullPackedFinishProgram (hi := hi) (hw := hw))

private def captureCount (wide : 30 ≤ 2^bits) : Program Owner :=
  #[.imm countReg ⟨slNext,by change 2 < 2^bits; omega⟩,.loadData countReg countReg]

/-- Capture the occupied node count in the spare register before the
fifteen-register packed finish reuses the low memory cells. -/
def countedProgram (wide : 30 ≤ 2^bits) : Program Owner :=
  let front := ownerFront (hi := hi) (hw := hw) wide
  let finish := ownerFinish (hi := hi) (hw := hw)
  let ready := returningBlock front 0 front.size ++ captureCount wide
  (ready ++ returningBlock finish ready.size (ready.size+finish.size)) ++ #[.halt]

/-- The packed worker saves the live count with two instructions and
returns it in register 15 alongside the matching banks. -/
theorem run_counted (wide : 30 ≤ 2^bits) (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (flat : H.IsFlat) (acyclic : H.IsAcyclic) (large : 3 ≤ H.vertexCount)
    (input : Input Owner) (raw : RawQuotientInput (⟨input.words,input.size_eq⟩ : Input Raw) H)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (width : 1+18*H.vertexCount < 2^bits) (start : State Owner) :
    ∃ t work, work ≤ 11654*((H.vertexCount+H.arcCount)*OracleContract.L H.vertexCount)+3 ∧
      run (countedProgram (hi := hi) (hw := hw) wide) input work (Phase.initial start) =
        some ⟨t,work⟩ ∧ CountedBanks H width t.data (reg t countReg).val := by
  let smallInput : Input Raw := ⟨input.words,input.size_eq⟩
  obtain ⟨rank,F,origin,packed,_,work,sweep,columns,room,words,kept,bound,_,_,_,
      front,finish,a,b,frontData,finishData,workEq,runA,runB⟩ :=
    RamOwnerPackedForest.run_packed wide H flat acyclic large smallInput raw capacity width (rawView start)
  let first := ownerFront (hi := hi) (hw := hw) wide
  let last := ownerFinish (hi := hi) (hw := hw)
  let firstROM := returningBlock first 0 first.size
  let ready := firstROM ++ captureCount (hi := hi) (hw := hw) wide
  let lastROM := returningBlock last ready.size (ready.size+last.size)
  let code := countedProgram (hi := hi) (hw := hw) wide
  have codeEq : code = (ready ++ lastROM) ++ #[.halt] := rfl
  have firstSize : firstROM.size = first.size :=
    returningBlock_size first 0 first.size
  have lastSize : lastROM.size = last.size :=
    returningBlock_size last ready.size (ready.size+last.size)
  have capSize : (captureCount (hi := hi) (hw := hw) wide).size = 2 := rfl
  have readySize : ready.size = first.size+2 := by
    rw [show ready = firstROM ++ captureCount (hi := hi) (hw := hw) wide from rfl,
      Array.size_append, firstSize, capSize]
  have codeSize : code.size = first.size+2+last.size+1 := by
    rw [codeEq, Array.size_append, Array.size_append, Array.size_singleton, readySize, lastSize]
  let after := (captureCount (hi := hi) (hw := hw) wide ++ lastROM) ++ #[.halt]
  have afterSize : after.size = last.size+3 := by
    rw [Array.size_append, Array.size_append, Array.size_singleton, lastSize, capSize]
    omega
  have fitsFront : first.size < first.size+after.size := by
    rw [afterSize]; omega
  have putFront := installed_returning first after fitsFront
  have frontShape : returningBlock first 0 first.size ++ after = code := by
    rw [codeEq]
    exact (counted_reassoc firstROM (captureCount (hi := hi) (hw := hw) wide) lastROM #[.halt]).symm
  have putFirst : Installed first code 0 first.size := frontShape ▸ putFront
  have putLast : Installed last code ready.size (ready.size+last.size) :=
    installed_append ready last #[.halt] (ready.size+last.size) (by
      rw [Array.size_singleton]; omega)
  obtain ⟨wideFront,ranA,memA,regsA,_⟩ :=
    run_embed input (Phase.initial start) rfl (rawView_reg start) runA
  let u : State Owner := {wideFront with pc := first.size}
  have firstSteps : Steps code input a (Phase.initial start) u := return_run putFirst rfl ranA
  have fetchCount (i : Nat) (inside : i < 2) :
      code[first.size+i]? = (captureCount (hi := hi) (hw := hw) wide)[i]? := by
    have iAfter : i < after.size := by
      rw [afterSize]
      omega
    have fromFront := fetch_after_returning first after i iAfter
    have fromAfter : after[i]? = (captureCount (hi := hi) (hw := hw) wide)[i]? := by
      rw [Array.getElem?_append_left (by rw [Array.size_append,lastSize,capSize]; omega)]
      exact Array.getElem?_append_left (by rw [capSize]; exact inside)
    rw [frontShape] at fromFront
    exact fromFront.trans fromAfter
  have fetchImm : code[u.pc]? = some (.imm countReg ⟨slNext,by change 2 < 2^bits; omega⟩) := by
    have h0 : u.pc = first.size + 0 := (Nat.add_zero first.size).symm
    exact (congrArg (fun k => code[k]?) h0).trans ((fetchCount 0 (by decide)).trans (by dsimp [captureCount]))
  obtain ⟨v,imm,pcV,addr,sameV,memV⟩ :=
    RamProgram.ExitSummaryBuild.step_imm_at (input := input) fetchImm
      (by change first.size+1 < code.size; rw [codeSize]; omega)
  obtain ⟨w,cell,value⟩ := Option.map_eq_some_iff.mp columns.count
  have fetched : v.data[(reg v countReg).val]? = some w := by
    rw [addr,memV]
    change wideFront.data[slNext]? = some w
    rw [memA,frontData]
    exact cell
  have nextV : v.pc = first.size+1 := pcV
  have fetchLoad : code[v.pc]? = some (.loadData countReg countReg) := by
    exact (congrArg (fun k => code[k]?) nextV).trans ((fetchCount 1 (by decide)).trans (by dsimp [captureCount]))
  obtain ⟨z,loaded,pcZ,count,sameZ,memZ⟩ :=
    RamProgram.ExitSummaryBuild.step_loadData_at (input := input) fetchLoad
      (by rw [nextV, codeSize]; omega) fetched
  have capture : Steps code input 2 u z := .cons imm (.cons loaded (.zero _))
  have readyPC : z.pc = ready.size := by rw [pcZ, nextV, readySize]
  have readyMem : front.data = z.data := by
    rw [memZ,memV]
    exact memA.symm
  have readyRegs (r : Fin 15) : reg front r = reg z (ownerMap r) := by
    have h1 := regsA r
    have h2 := sameZ _ (ownerMap_ne_count r)
    have h3 := sameV _ (ownerMap_ne_count r)
    rw [h1, h2, h3]
    simp [u, reg, readReg]
  obtain ⟨t,ranB,memB,_,countB⟩ := run_embed input z readyMem readyRegs runB
  let stop : State Owner := {t with pc := ready.size+last.size}
  have finishSteps : Steps code input b z stop := return_run putLast readyPC ranB
  have haltFetch : code[stop.pc]? = some .halt := by
    have base : (ready ++ lastROM).size = ready.size+last.size := by
      rw [Array.size_append,lastSize]
    have halted := fetch_halt_suffix (ready ++ lastROM)
    rw [base] at halted
    have asCode : (ready ++ lastROM) ++ #[.halt] = code := codeEq.symm
    rw [asCode] at halted
    have pc : stop.pc = ready.size+last.size := rfl
    rw [← pc] at halted
    exact halted
  have execution := ((firstSteps.append capture).append finishSteps).halts
    (step_halt_at (input := input) haltFetch)
  have data : stop.data = packed.data := memB.trans finishData
  refine ⟨stop,(a+2+b)+1,by omega,execution,rank,F,origin.data,sweep,?_,columns,
    origin.data_size.trans stop.data_size.symm,(stop.data_size.symm ▸ room),?_,?_⟩
  · change (reg t countReg).val = _
    rw [countB,count,value,sweep.ground.size_eq]
  · rw [data]
    exact words
  · intro j useful
    rw [data]
    exact kept j useful

variable {outerIn outerCap : Nat} {oi : outerIn ≤ 2^bits} {ow : outerCap ≤ 2^bits}
local notation "Graph" => (Layout.mk 17 outerIn outerCap oi ow)

/-- Run the forest constructor in its actual graph arena and retain the
packed and live columns from that same sweep. -/
theorem run_in_graph (wide : 30 ≤ 2^bits) (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (flat : H.IsFlat) (acyclic : H.IsAcyclic) (large : 3 ≤ H.vertexCount)
    (input : Input Owner) (raw : RawQuotientInput (⟨input.words,input.size_eq⟩ : Input Raw) H)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (width : 1+18*H.vertexCount < 2^bits)
    (graphInput : Input Graph) (s : State Graph) {code : Program Graph}
    {inputPin workPin : Word bits} {inBase workBase entry : Nat}
    (cfg : SliceConfig Owner Graph inputPin workPin inBase workBase input s.data)
    (pc : s.pc = entry)
    (placed : BodyRelocated (regs := 16) rfl inputPin workPin
      (program (hi := hi) (hw := hw) wide) code entry)
    (room : entry+4*(program (hi := hi) (hw := hw) wide).size < code.size) :
    ∃ (t : State Graph) (mem : Array (Word bits)) (work : Nat),
      work ≤ 46616*((H.vertexCount+H.arcCount)*OracleContract.L H.vertexCount) ∧
      Steps code graphInput work s t ∧ t.pc = entry+4*(program (hi := hi) (hw := hw) wide).size ∧
      (∀ j < workCap, t.data[workBase+j]? = mem[j]?) ∧
      (∀ j : Nat, (j < workBase ∨ workBase+workCap ≤ j) → t.data[j]? = s.data[j]?) ∧
      mem.size = workCap ∧ PackedBanks H width mem := by
  let localStart := RamOwnerExitSlice.entryView (hi := hi) (hw := hw) s workBase cfg.dataFit
  let bound := 11654*((H.vertexCount+H.arcCount)*OracleContract.L H.vertexCount)
  let valid (mem : Array (Word bits)) : Prop := mem.size = workCap ∧ PackedBanks H width mem
  have native : ∃ (t : State Owner) (work : Nat), work ≤ bound ∧
      run (program (hi := hi) (hw := hw) wide) input work (Phase.initial localStart) = some ⟨t,work⟩ ∧
      valid t.data := by
    obtain ⟨t,work,workBound,ran,packed⟩ := run_native wide H flat acyclic large input raw capacity width localStart
    exact ⟨t,work,workBound,ran,t.data_size,packed⟩
  have sim := RamOwnerExitSlice.entryView_sim (hi := hi) (hw := hw) s cfg.dataFit pc
  obtain ⟨t,mem,work,workBound,trace,next,words,frame,size,packed⟩ :=
    liftRunWithPayload (regs := 16) (bound := bound) (valid := valid) rfl rfl graphInput native
      rfl cfg sim placed room
  refine ⟨t,mem,work,?_,trace,next,words,frame,size,packed⟩
  simpa only [bound,← Nat.mul_assoc] using workBound

/-- Relocate the counted worker without losing its live count register. -/
theorem run_counted_in_graph (wide : 30 ≤ 2^bits) (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (flat : H.IsFlat) (acyclic : H.IsAcyclic) (large : 3 ≤ H.vertexCount)
    (input : Input Owner) (raw : RawQuotientInput (⟨input.words,input.size_eq⟩ : Input Raw) H)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (width : 1+18*H.vertexCount < 2^bits)
    (graphInput : Input Graph) (s : State Graph) {code : Program Graph}
    {inputPin workPin : Word bits} {inBase workBase entry : Nat}
    (cfg : SliceConfig Owner Graph inputPin workPin inBase workBase input s.data)
    (pc : s.pc = entry)
    (placed : BodyRelocated (regs := 16) rfl inputPin workPin
      (countedProgram (hi := hi) (hw := hw) wide) code entry)
    (room : entry+4*(countedProgram (hi := hi) (hw := hw) wide).size < code.size) :
    ∃ (t : State Graph) (mem : Array (Word bits)) (work : Nat),
      work ≤ 4*(11654*((H.vertexCount+H.arcCount)*OracleContract.L H.vertexCount)+3) ∧
      Steps code graphInput work s t ∧
      t.pc = entry+4*(countedProgram (hi := hi) (hw := hw) wide).size ∧
      (∀ j < workCap, t.data[workBase+j]? = mem[j]?) ∧
      (∀ j : Nat, (j < workBase ∨ workBase+workCap ≤ j) → t.data[j]? = s.data[j]?) ∧
      mem.size = workCap ∧ CountedBanks H width mem (reg t ⟨15, Nat.lt_succ_of_lt (Nat.lt_succ_self 15)⟩).val := by
  let localStart := RamOwnerExitSlice.entryView (hi := hi) (hw := hw) s workBase cfg.dataFit
  obtain ⟨localFinal,work,bound,ran,counted⟩ :=
    run_counted wide H flat acyclic large input raw capacity width localStart
  have sim := RamOwnerExitSlice.entryView_sim (hi := hi) (hw := hw) s cfg.dataFit pc
  obtain ⟨steps,t,stepsBound,trace,next,regs,words,frame⟩ :=
    liftProgram_relocated_steps (regs := 16) rfl rfl _ input code graphInput
      inputPin workPin inBase workBase entry work _ _ s ran cfg placed room sim
  have count := regs ⟨15, Nat.lt_succ_self 15⟩
  rw [Array.getElem?_eq_getElem (by
        rw [t.regs_size]
        exact Nat.lt_succ_of_lt (Nat.lt_succ_self 15)),
      Array.getElem?_eq_getElem (by
        rw [localFinal.regs_size]
        exact Nat.lt_succ_self 15)] at count
  have sameCount : reg t ⟨15, Nat.lt_succ_of_lt (Nat.lt_succ_self 15)⟩ =
      reg localFinal countReg := Option.some.inj count
  refine ⟨t,localFinal.data,steps,Nat.le_trans stepsBound (Nat.mul_le_mul_left 4 bound),
    trace,next,words,frame,localFinal.data_size,?_⟩
  rw [sameCount]
  exact counted

end PaperB.StaticLookup.RamOwnerLiveForest
