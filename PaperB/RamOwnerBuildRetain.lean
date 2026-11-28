module

public import PaperB.RamOwnerRetentionEntry
public import PaperB.RamOwnerLookupComplete

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 350000

namespace PaperB.StaticLookup.RamOwnerBuildRetain

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords)
open RamDataSliceAdapter (SliceConfig SliceSim BodyRelocated liftProgram liftProgram_size
  liftProgram_exit bodyRelocated_of_relocatedSlice)
open RamOwnerRetention
open LabelledQuotient
open RamForestProgram.RawBuild
open ExitActualContract
open ExitMap.Retention (Width RankBound)
open ExitMap.SealedPriorBase (BaseBound BaseView)
open ExitMap.JumpMapRoute.StoredExit (Region DecodedOccupied)
open ForestHead (Vertex)
open RamQuotientArena (fromFloor extraWords)
open RamQuotientResident (Prepared)
open RamQuotientSeed (image)

private def argsReg (i : Fin 7) : Fin 17 :=
  ⟨i.val,Nat.lt_trans i.isLt (by decide : 7 < 17)⟩

/-- The caller stores these seven words beyond the current work slice. -/
def argsValue (table dst vertices arcs nodes floor bases : Nat) : Fin 7 → Nat
  | 0 => table
  | 1 => vertices
  | 2 => dst
  | 3 => arcs
  | 4 => nodes
  | 5 => floor
  | 6 => bases

private def argsAddress {bits argBase : Nat} (fits : argBase+7 ≤ 2^bits) (i : Fin 7) : Word bits :=
  ⟨argBase+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) fits⟩

private def argsCode {bits argBase : Nat} (fits : argBase+7 ≤ 2^bits) : Array (Instr bits 17) :=
  Array.ofFn fun k : Fin 15 =>
    if h : k.val < 14 then
      let i : Fin 7 := ⟨k.val/2,by omega⟩
      if k.val%2 = 0 then .imm (argsReg i) (argsAddress fits i)
      else .loadData (argsReg i) (argsReg i)
    else .halt

private theorem argsCode_size {bits argBase : Nat} (fits : argBase+7 ≤ 2^bits) :
    (argsCode fits).size = 15 := Array.size_ofFn

private theorem argsCode_fetch {bits argBase : Nat} (fits : argBase+7 ≤ 2^bits) (i : Fin 7) :
    (argsCode fits)[2*i.val]? =
      some (.imm (argsReg i) (argsAddress fits i)) ∧
    (argsCode fits)[2*i.val+1]? =
      some (.loadData (argsReg i) (argsReg i)) := by
  have lo : 2*i.val < 14 := by have := i.isLt; omega
  have hi : 2*i.val+1 < 14 := by have := i.isLt; omega
  have even : 2*i.val%2 = 0 := by omega
  have odd : (2*i.val+1)%2 ≠ 0 := by omega
  have div₀ : 2*i.val/2 = i.val := by omega
  have div₁ : (2*i.val+1)/2 = i.val := by omega
  constructor
  · rw [Array.getElem?_eq_getElem (by rw [argsCode_size]; omega)]
    simp only [argsCode,Array.getElem_ofFn,lo,↓reduceDIte,even,div₀,ite_true]
  · rw [Array.getElem?_eq_getElem (by rw [argsCode_size]; omega)]
    simp only [argsCode,Array.getElem_ofFn,hi,↓reduceDIte,odd,div₁,ite_false]

variable {bits outerIn outerCap : Nat}
variable {oi : outerIn ≤ 2^bits} {ow : outerCap ≤ 2^bits}
private abbrev ownerLayout (oi : outerIn ≤ 2^bits) (ow : outerCap ≤ 2^bits) : Layout bits :=
  ⟨17,outerIn,outerCap,oi,ow⟩
local notation "Outer" => ownerLayout oi ow

private theorem run_args {argBase base : Nat} (fits : argBase+7 ≤ 2^bits)
    {code : Program Outer} (input : Input Outer) {s : State Outer}
    (place : ∀ k < 14, code[base+k]? = (argsCode fits)[k]?)
    (entry : s.pc = base) (room : base+14 < code.size)
    (values : Fin 7 → Nat)
    (stored : ∀ i, ∃ w : Word bits, s.data[argBase+i.val]? = some w ∧ w.val = values i) :
    ∃ t, Steps code input 14 s t ∧ t.pc = base+14 ∧ t.data = s.data ∧
      ∀ i, (reg t (argsReg i)).val = values i := by
  have through (k : Nat) (upto : k ≤ 7) :
      ∃ t, Steps code input (2*k) s t ∧ t.pc = base+2*k ∧ t.data = s.data ∧
        ∀ i : Fin 7, i.val < k → (reg t (argsReg i)).val = values i := by
    induction k with
    | zero => exact ⟨s,Steps.zero _,by simpa using entry,rfl,fun i h => by omega⟩
    | succ k ih =>
      obtain ⟨u,path,pc,data,loaded⟩ := ih (by omega)
      let i : Fin 7 := ⟨k,by omega⟩
      have imm : code[u.pc]? = some (.imm (argsReg i) (argsAddress fits i)) := by
        rw [pc,place _ (by omega)]
        exact (argsCode_fetch fits i).1
      obtain ⟨v,first,vPC,ptr,unchanged,vData⟩ :=
        RamDagReach.step_imm_at (input := input) imm (by omega)
      have addr : (reg v (argsReg i)).val = argBase+k := congrArg Fin.val ptr
      obtain ⟨w,read,val⟩ := stored i
      have atWord : v.data[(reg v (argsReg i)).val]? = some w := by
        rw [addr,vData,data]
        exact read
      have load : code[v.pc]? = some (.loadData (argsReg i) (argsReg i)) := by
        rw [vPC,pc,Nat.add_assoc,place _ (by omega)]
        exact (argsCode_fetch fits i).2
      obtain ⟨t,second,tPC,dst,saved,tData⟩ :=
        step_loadData_at (input := input) load atWord (by omega)
      have count : 2*(k+1) = 2*k+2 := by omega
      refine ⟨t, by rw [count]; exact path.append (Steps.cons first (Steps.cons second (Steps.zero _))),
        by omega,tData.trans (vData.trans data),?_⟩
      intro j seen
      by_cases newest : j.val = k
      · have eq : j = i := Fin.ext newest
        subst j
        exact (congrArg Fin.val dst).trans val
      · have ne : argsReg j ≠ argsReg i := fun eq => newest (congrArg Fin.val eq)
        rw [saved _ ne,unchanged _ ne]
        exact loaded _ (by omega)
  obtain ⟨t,path,exit,data,loaded⟩ := through 7 (by decide)
  exact ⟨t,path,exit,data,fun j => loaded j j.isLt⟩

private theorem args_after_join (first last : Program Outer) {haltIdx argBase : Nat}
    (firstFit : haltIdx < first.size) (fits : argBase+7 ≤ 2^bits)
    (argsFit : 14 < (argsCode fits).size) (k : Nat) (lt : k < 14) :
    (join (L := Outer) first (join (L := Outer) (argsCode fits) last 14 argsFit) haltIdx firstFit)[first.size+k]? =
      (argsCode fits)[k]? := by
  let i : Fin 7 := ⟨k/2,by omega⟩
  by_cases even : k%2 = 0
  · have eq : k = 2*i.val := by dsimp [i]; omega
    have fetched : (argsCode fits)[k]? = some (.imm (argsReg i) (argsAddress fits i)) :=
      eq.symm ▸ (argsCode_fetch fits i).1
    have read := fetch_left (L := Outer) (argsCode fits) last argsFit (Nat.ne_of_lt lt) fetched
    rw [fetched]
    exact relocated_right (L := Outer) first _ firstFit k _ read
  · have eq : k = 2*i.val+1 := by dsimp [i]; omega
    have fetched : (argsCode fits)[k]? = some (.loadData (argsReg i) (argsReg i)) :=
      eq.symm ▸ (argsCode_fetch fits i).2
    have read := fetch_left (L := Outer) (argsCode fits) last argsFit (Nat.ne_of_lt lt) fetched
    rw [fetched]
    exact relocated_right (L := Outer) first _ firstFit k _ read

private theorem run_args_between (first last : Program Outer)
    {haltIdx argBase : Nat} (firstFit : haltIdx < first.size) (fits : argBase+7 ≤ 2^bits)
    (lastPos : 0 < last.size) (input : Input Outer) (s : State Outer)
    (entry : s.pc = haltIdx) (values : Fin 7 → Nat)
    (stored : ∀ i : Fin 7, ∃ w : Word bits, s.data[argBase+i.val]? = some w ∧ w.val = values i) :
    let args := argsCode fits
    let argsFit : 14 < args.size := by dsimp only [args]; rw [argsCode_size]; decide
    let rest := join (L := Outer) args last 14 argsFit
    let code := join (L := Outer) first rest haltIdx firstFit
    ∃ t, Steps code input 16 s t ∧ t.pc = first.size+args.size ∧ t.data = s.data ∧
      ∀ j, (reg t (argsReg j)).val = values j := by
  intro args argsFit rest code
  have argsSize : args.size = 15 := argsCode_size fits
  have codeSize : code.size = first.size+args.size+last.size := by
    simp only [code,rest,join,Array.size_append,Array.size_set,Array.size_map,Nat.add_assoc]
  let entryState := {s with pc := first.size}
  have firstJump : code[s.pc]? = some (.goto first.size) := by
    rw [entry]
    exact (fetch_halt (L := Outer) first rest firstFit).1
  have enter : Steps code input 1 s entryState :=
    Steps.cons (step_goto_at firstJump (by omega)) (Steps.zero _)
  have atArgs (k : Nat) (lt : k < 14) : code[first.size+k]? = args[k]? :=
    args_after_join first last firstFit fits argsFit k lt
  obtain ⟨middle,route,pc,mem,loaded⟩ :=
    run_args (s := entryState) fits input atArgs rfl (by omega) values stored
  let exitState := {middle with pc := first.size+args.size}
  have lastJump : code[middle.pc]? = some (.goto (first.size+args.size)) := by
    rw [pc]
    exact relocated_right (L := Outer) first rest firstFit 14 _
      (fetch_halt (L := Outer) args last argsFit).1
  have leave : Steps code input 1 middle exitState :=
    Steps.cons (step_goto_at lastJump (by omega)) (Steps.zero _)
  exact ⟨exitState,(enter.append route).append leave,rfl,mem,loaded⟩

variable {inputCap cap : Nat} {hi : inputCap ≤ 2^bits} {hw : cap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap cap hi hw

private def lifted (inPin workPin : Word bits) (sub : Program M) : Program Outer :=
  liftProgram (subL := M) (regs := 16) rfl rfl inPin workPin sub

private def afterBuild (last : Program Outer)
    {argBase : Nat} (fits : argBase+7 ≤ 2^bits) : Program Outer :=
  join (argsCode fits) last 14 (by rw [argsCode_size]; decide)

private def linkWorkers (inPin workPin : Word bits) (build retain : Program M)
    {argBase : Nat} (fits : argBase+7 ≤ 2^bits) : Program Outer :=
  let first := lifted (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin build
  let last := lifted (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin retain
  join first (afterBuild last fits) (4*build.size)
    (by
      have size : first.size = 4*build.size+1 := liftProgram_size (regs := 16) rfl rfl _ _ _
      omega)

/-- The same instruction array builds and packs every large owner. -/
def program (inPin workPin : Word bits) (wide : 5950 < 2^bits)
    {argBase : Nat} (fits : argBase+7 ≤ 2^bits) : Program Outer :=
  linkWorkers (hi := hi) (hw := hw) inPin workPin
    (RamOwnerLookupComplete.buildFromRegisters (Nat.lt_trans (by decide : 2500 < 5950) wide))
    (retainFromRegisters wide).code fits

/-- The lifted constructor starts at zero. After the first jump,
fourteen loads and immediates and the second jump, the serializer
starts at this entry. -/
def retainEntry (wide : 5950 < 2^bits) : Nat :=
  4*(RamOwnerLookupComplete.buildFromRegisters (hi := hi) (hw := hw)
    (Nat.lt_trans (by decide : 2500 < 5950) wide)).size+16

private theorem placements (inPin workPin : Word bits) (build retain : Program M)
    {argBase : Nat} (fits : argBase+7 ≤ 2^bits) :
    let linked := linkWorkers (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin build retain fits
    let entry := 4*build.size+16
    BodyRelocated (regs := 16) rfl inPin workPin build linked 0 ∧
      4*build.size < linked.size ∧
      BodyRelocated (regs := 16) rfl inPin workPin retain linked entry ∧
      entry+4*retain.size < linked.size ∧ linked[entry+4*retain.size]? = some .halt := by
  intro linked entry
  let first := lifted (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin build
  let args := argsCode fits
  let last := lifted (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin retain
  let rest := afterBuild (oi := oi) (ow := ow) last fits
  have firstSize : first.size = 4*build.size+1 := liftProgram_size (regs := 16) rfl rfl _ _ _
  have argsSize : args.size = 15 := argsCode_size _
  have lastSize : last.size = 4*retain.size+1 := liftProgram_size (regs := 16) rfl rfl _ _ _
  have firstFit : 4*build.size < first.size := by omega
  have argsHalt : 14 < args.size := by omega
  have restEq : rest = join (L := Outer) args last 14 argsHalt := rfl
  have codeEq : linked = join (L := Outer) first rest (4*build.size) firstFit := rfl
  have codeSize : linked.size = first.size+args.size+last.size := by
    rw [codeEq,restEq,join,Array.size_append,Array.size_set,Array.size_map,
      join,Array.size_append,Array.size_set,Array.size_map,Nat.add_assoc]
  have entryEq : entry = first.size+args.size := by
    change 4*build.size+16 = first.size+args.size
    omega
  have right : RelocatedSlice last linked entry := by
    intro i op read
    have middle := relocated_right (L := Outer) args last argsHalt i op read
    have onRest : rest[args.size+i]? = some (relocateInstr args.size op) := by rwa [restEq]
    have moved := relocated_right (L := Outer) first rest firstFit _ _ onRest
    have same : relocateInstr first.size (relocateInstr args.size op) = relocateInstr entry op := by
      rw [entryEq]
      cases op <;> simp [relocateInstr,Nat.add_assoc]
    simpa only [codeEq,entryEq,Nat.add_assoc,same] using moved
  refine ⟨?_,by omega,?_,by omega,?_⟩
  · intro i inside op fetched
    change i < 4*build.size at inside
    have source : first[i]? = some op := fetched
    have value := fetch_left (L := Outer) first rest firstFit (Nat.ne_of_lt inside) source
    have same : relocateInstr 0 op = op := by cases op <;> simp [relocateInstr]
    simpa only [codeEq,Nat.zero_add,cast_eq,same] using value
  · exact bodyRelocated_of_relocatedSlice (subL := M) (bigL := Outer) (regs := 16)
      rfl rfl inPin workPin retain linked entry right
  · exact right _ .halt (liftProgram_exit (subL := M) (bigL := Outer) (regs := 16)
      rfl rfl inPin workPin retain)

/-- Both workers occur with the actual relocated instruction bodies.
The program halts at the end of the serializer's lifted body. -/
theorem worker_placements (inPin workPin : Word bits) (wide : 5950 < 2^bits)
    {argBase : Nat} (fits : argBase+7 ≤ 2^bits) :
    let build := RamOwnerLookupComplete.buildFromRegisters (hi := hi) (hw := hw)
      (Nat.lt_trans (by decide : 2500 < 5950) wide)
    let retain := (retainFromRegisters (hi := hi) (hw := hw) wide).code
    let linked := program (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin wide fits
    let entry := retainEntry (hi := hi) (hw := hw) wide
    BodyRelocated (regs := 16) rfl inPin workPin build linked 0 ∧
      4*build.size < linked.size ∧
      BodyRelocated (regs := 16) rfl inPin workPin retain linked entry ∧
      entry+4*retain.size < linked.size ∧ linked[entry+4*retain.size]? = some .halt :=
  placements (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin
    (RamOwnerLookupComplete.buildFromRegisters (Nat.lt_trans (by decide : 2500 < 5950) wide))
    (retainFromRegisters wide).code fits

private theorem run_between (inPin workPin : Word bits) (build retain : Program M)
    {argBase : Nat} (fits : argBase+7 ≤ 2^bits) (input : Input Outer) (s : State Outer)
    (pc : s.pc = 4*build.size) (values : Fin 7 → Nat)
    (stored : ∀ i : Fin 7, ∃ w : Word bits, s.data[argBase+i.val]? = some w ∧ w.val = values i) :
    ∃ t, Steps (linkWorkers (hi := hi) (hw := hw) inPin workPin build retain fits) input 16 s t ∧
      t.pc = 4*build.size+16 ∧ t.data = s.data ∧
      ∀ j, (reg t (argsReg j)).val = values j := by
  let first := lifted (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin build
  let last := lifted (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin retain
  have firstSize : first.size = 4*build.size+1 := liftProgram_size (regs := 16) rfl rfl _ _ _
  have firstFit : 4*build.size < first.size := by omega
  have lastPos : 0 < last.size := by
    have size : last.size = 4*retain.size+1 := liftProgram_size (regs := 16) rfl rfl _ _ _
    omega
  obtain ⟨t,path,exit,mem,regs⟩ :=
    run_args_between first last firstFit fits lastPos input s pc values stored
  have argsSize : (argsCode fits).size = 15 := argsCode_size _
  exact ⟨t,path,by omega,mem,regs⟩

/-- The fixed program goes from the constructor's exit to the
serializer's entry in sixteen steps, restoring the seven caller words
without writing any work memory. -/
theorem run_between_workers (inPin workPin : Word bits) (wide : 5950 < 2^bits)
    {argBase : Nat} (fits : argBase+7 ≤ 2^bits) (input : Input Outer) (s : State Outer)
    (pc : s.pc = 4*(RamOwnerLookupComplete.buildFromRegisters (hi := hi) (hw := hw)
      (Nat.lt_trans (by decide : 2500 < 5950) wide)).size)
    (values : Fin 7 → Nat)
    (stored : ∀ i : Fin 7, ∃ w : Word bits, s.data[argBase+i.val]? = some w ∧ w.val = values i) :
    ∃ t, Steps (program (hi := hi) (hw := hw) inPin workPin wide fits) input 16 s t ∧
      t.pc = retainEntry (hi := hi) (hw := hw) wide ∧ t.data = s.data ∧
      ∀ j, (reg t (argsReg j)).val = values j :=
  run_between (hi := hi) (hw := hw) inPin workPin
    (RamOwnerLookupComplete.buildFromRegisters (Nat.lt_trans (by decide : 2500 < 5950) wide))
    (retainFromRegisters wide).code fits input s pc values stored

private theorem sliceConfig_preserved {inPin workPin : Word bits} {inBase workBase : Nat}
    {input : Input M} {old new : Array (Word bits)}
    (cfg : SliceConfig M Outer inPin workPin inBase workBase input old)
    (frame : ∀ j, j < workBase ∨ workBase+cap ≤ j → new[j]? = old[j]?) :
    SliceConfig M Outer inPin workPin inBase workBase input new := by
  refine { cfg with
    inPtr_at := (frame _ cfg.inPtr_outside).trans cfg.inPtr_at
    dataPtr_at := (frame _ cfg.dataPtr_outside).trans cfg.dataPtr_at
    inSlice_eq := ?_ }
  intro j inside
  rw [frame]
  · exact cfg.inSlice_eq j inside
  · rcases cfg.slices_disjoint with below | above
    · exact .inl (by change j < inputCap at inside; change inBase+inputCap ≤ workBase at below; omega)
    · exact .inr (by change workBase+cap ≤ inBase at above; omega)

private def serializerStart (s : State Outer) (data : Array (Word bits))
    (size : data.size = cap) : State M :=
  ⟨Array.ofFn fun i : Fin 16 => reg s (RamDataSliceAdapter.liftReg i),data,0,
    Array.size_ofFn,size⟩

private theorem serializerStart_registers (s : State Outer) (data : Array (Word bits))
    (size : data.size = cap) (i : Fin 16) :
    s.regs[i.val]? = (serializerStart (hi := hi) (hw := hw) s data size).regs[i.val]? := by
  rw [Array.getElem?_eq_getElem (by rw [s.regs_size]; exact Nat.lt_succ_of_lt i.isLt)]
  simp only [serializerStart, Array.getElem?_ofFn, i.isLt, ↓reduceDIte]
  rfl

private theorem serializerStart_value (s : State Outer) (data : Array (Word bits))
    (size : data.size = cap) (j : Fin 7) :
    (image (serializerStart (hi := hi) (hw := hw) s data size)).reg
      ⟨j.val,Nat.lt_trans j.isLt (by decide : 7 < 15)⟩ = (reg s (argsReg j)).val := by
  let i : Fin 16 := ⟨j.val,Nat.lt_trans j.isLt (by decide : 7 < 16)⟩
  have eq := serializerStart_registers (hi := hi) (hw := hw) s data size i
  rw [Array.getElem?_eq_getElem (by rw [s.regs_size]; exact Nat.lt_succ_of_lt i.isLt),
    Array.getElem?_eq_getElem (by rw [(serializerStart (hi := hi) (hw := hw) s data size).regs_size]; exact i.isLt)] at eq
  exact congrArg Fin.val (Option.some.inj eq).symm

private theorem serializerStart_matches (physical : State Outer) (logical : State M)
    {base entry : Nat} (pc : physical.pc = entry)
    (data : ∀ j < cap, physical.data[base+j]? = logical.data[j]?) :
    SliceSim (regs := 16) rfl rfl base entry physical.data
      (Phase.initial (serializerStart (hi := hi) (hw := hw) physical logical.data logical.data_size)) physical := by
  refine ⟨?_,serializerStart_registers (hi := hi) (hw := hw) physical logical.data logical.data_size,data,fun _ _ => rfl⟩
  change physical.pc = entry+4*0
  simpa only [Nat.mul_zero,Nat.add_zero] using pc

private theorem add_owner_overhead {build retain buildLimit retainLimit : Nat}
    (first : build ≤ buildLimit) (last : retain ≤ retainLimit) :
    build+16+retain+1 ≤ buildLimit+17+retainLimit := by omega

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

/-- One fixed program constructs and retains an owner. Its two workers
share the same physical arena. The caller's argument cells are read once
and the execution preserves all work words outside the assigned slice. -/
theorem run_program {floor bases table dst argBase : Nat}
    (input : Input M) (raw : RawQuotientInput (RamQuotientSources.smallInput input) H)
    (s : State M) (forest : ForestColumns H rank (F) s.data)
    (number : RamCanonicalDrops.NumberedColumns (D) s.data)
    (R : Region bits s.data.size) (decoded : DecodedOccupied s.data R (F) B.ref B.wFit.tags B.live)
    (top : Word bits) (bounds : ∀ v : Occurrence.Site (F).size, RankBound top.val ((O).entering v).2)
    (baseRows : ∃ (width : Width bits top.val) (bound : BaseBound top.val B.bases.data)
      (view : BaseView B.bases.data.size s.data.size),
      ExitMap.SealedPriorBase.Placed width B.bases.data bound s.data view ∧ view.start = bases)
    (columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : R.base.val+18*(F).size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (arena : floor+extraWords (F).size ≤ table) (tableBefore : table+16 ≤ dst)
    (destinationFit : dst+extraWords (F).size+8*H.vertexCount+5*(F).size+19 ≤ cap)
    (word : cap < 2^bits) (wide : 5950 < 2^bits) (tableBelow : 33 ≤ floor)
    (metadata : RamOwnerLookupPlacement.Registers s (F).size floor R.base.val bases top.val)
    (mapsAbove : 33 ≤ R.base.val) (basesAbove : 33 ≤ bases)
    (depthAbove : ∀ v, 33 ≤ (R.depthAddr v).val)
    (outerInput : Input Outer) (outerStart : State Outer)
    {inPin workPin : Word bits} {inBase workBase : Nat}
    (slice : SliceConfig M Outer inPin workPin inBase workBase input outerStart.data)
    (entryState : SliceSim (regs := 16) rfl rfl workBase 0 outerStart.data
      (Phase.initial s) (Phase.initial outerStart))
    (argsFit : argBase+7 ≤ 2^bits)
    (argsOutside : argBase+7 ≤ workBase ∨ workBase+cap ≤ argBase)
    (stored : ∀ i : Fin 7, ∃ w : Word bits, outerStart.data[argBase+i.val]? = some w ∧
      w.val = argsValue table dst H.vertexCount H.arcCount (F).size floor bases i) :
    let X := fromFloor H (F) floor bases R.base.val large (D).positive forest.occupied
      columns maps baseLo baseHi (by omega) word
    let fitD : sliceWords (F).size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) word
    let fitO : sliceWords (4*(F).size+1) < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) word
    let words := payloadWords (lookupSpans X)
    let code := program (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin wide argsFit
    ∃ (t : State Outer) (built : State M) (work : Nat) (states : List (State Outer)),
      words ≤ 43950*H.vertexCount ∧
      work ≤ 4*(59+44401821*(H.vertexCount*OracleContract.L H.vertexCount)) + 17 + 4*(6*words+178) ∧
      run code outerInput work (Phase.initial outerStart) = some ⟨t,work⟩ ∧
      SuccessfulTrace code outerInput (Phase.initial outerStart) states ⟨t,work⟩ ∧
      tracePeakWords outerInput states = footprint Outer ∧
      (∀ j, j < workBase ∨ workBase+cap ≤ j → t.data[j]? = outerStart.data[j]?) ∧
      Prepared B X.C X.A X.L X.K (Nat.lt_trans (by decide : 16 < 5950) wide) fitD fitO top.val bases built ∧
      Descriptors t.data (workBase+table) (lookupSpans X) ∧
      RetainedView built.data t.data (workBase+dst) (lookupSpans X) := by
  intro X fitD fitO words code
  have capacity : floor+extraWords (F).size ≤ cap := by omega
  let buildWide := Nat.lt_trans (by decide : 2500 < 5950) wide
  let entry := retainEntry (hi := hi) (hw := hw) wide
  obtain ⟨buildBody,buildRoom,tailBody,tailRoom,terminal⟩ :=
    worker_placements (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin wide argsFit
  obtain ⟨afterBuild,_,buildWork,buildBound,buildTrace,buildPC,memory,buildFrame,built,eqBuilt,ready⟩ :=
    RamOwnerLookupComplete.run_inOwnerSlice B input raw s forest number R decoded top bounds baseRows
      columns maps baseLo baseHi capacity word buildWide tableBelow metadata mapsAbove basesAbove depthAbove
      outerInput (outerCode := code) (outerStart := Phase.initial outerStart) slice entryState buildBody
      (by simpa only [Nat.zero_add] using buildRoom)
  let values := argsValue table dst H.vertexCount H.arcCount (F).size floor bases
  have argsRetained (i : Fin 7) :
      ∃ w : Word bits, afterBuild.data[argBase+i.val]? = some w ∧ w.val = values i := by
    obtain ⟨w,read,value⟩ := stored i
    have outside : argBase+i.val < workBase ∨ workBase+cap ≤ argBase+i.val := by
      have := i.isLt
      omega
    exact ⟨w,(buildFrame _ outside).trans read,value⟩
  obtain ⟨next,bridge,atEntry,saved,loaded⟩ :=
    run_between_workers (hi := hi) (hw := hw) inPin workPin wide argsFit outerInput afterBuild
      (by simpa only [Nat.zero_add] using buildPC) values argsRetained
  have frame (j : Nat) (apart : j < workBase ∨ workBase+cap ≤ j) :
      next.data[j]? = outerStart.data[j]? := by
    rw [saved]
    exact buildFrame j apart
  have config := sliceConfig_preserved slice frame
  let localStart := serializerStart (hi := hi) (hw := hw) next built.data built.data_size
  have memAt (j : Nat) (inside : j < cap) : next.data[workBase+j]? = built.data[j]? := by
    rw [saved,eqBuilt]
    exact memory j inside
  have reentry := serializerStart_matches (base := workBase) next built atEntry memAt
  have arg (j : Fin 7) := (serializerStart_value (hi := hi) (hw := hw)
    next built.data built.data_size j).trans (loaded j)
  have parameters : RetentionRegisters localStart table dst H.vertexCount H.arcCount (F).size floor bases :=
    ⟨arg 0,arg 1,arg 2,arg 3,arg 4,arg 5,arg 6⟩
  obtain ⟨t,_,retainWork,linear,retainBound,retainTrace,exit,_,retainFrame,desc,packed,_⟩ :=
    run_retainInOwnerSlice (hi := hi) (hw := hw) (outerInFit := oi) (outerFit := ow)
      H (F) large (D).positive forest.occupied columns maps baseLo baseHi arena tableBefore word wide
      input localStart parameters destinationFit outerInput (outerCode := code) (outerStart := next)
      (entry := entry) config reentry tailBody tailRoom
  have halt : code[t.pc]? = some .halt := exit.symm ▸ terminal
  have ran := ((buildTrace.append bridge).append retainTrace).halts (step_halt_at halt)
  obtain ⟨states,trace⟩ := run_has_successfulTrace ran
  exact ⟨t,built,buildWork+16+retainWork+1,states,linear,add_owner_overhead buildBound retainBound,
    ran,trace,trace.peak_eq,fun j apart => (retainFrame j apart).trans (frame j apart),ready,desc,packed⟩

end PaperB.StaticLookup.RamOwnerBuildRetain
