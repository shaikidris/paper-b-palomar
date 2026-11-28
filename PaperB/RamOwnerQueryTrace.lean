module

public import PaperB.RamOwnerQueryCompile
public import PaperB.RamQuotientResident

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamOwnerRetention.QueryCompile

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamDagReach (putReg reg_putReg)
open WordOps (add sub band ltb)

variable {bits inputCap workCap logicalCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits} {hl : logicalCap ≤ 2^bits}

private abbrev logicalLayout (hi : inputCap ≤ 2^bits) (hl : logicalCap ≤ 2^bits) :
    RamProgram.Layout bits := ⟨16,inputCap,logicalCap,hi,hl⟩

local notation "Logical" => logicalLayout hi hl
local notation "Outer" => queryLayout bits inputCap workCap hi hw

structure QueryArena (workCap : Nat) where
  packedD : Nat
  packedV : Nat
  logStart : Nat
  limit : Nat
  rows : List Span
  eight : rows.length = 8
  descriptors_before : packedD+2*rows.length ≤ packedV
  packed_positive : 0 < packedV
  payload_before : packedV+payloadWords rows ≤ logStart
  capacity : logStart+3*limit ≤ workCap

def QueryArena.table (A : QueryArena workCap) (count : Nat) : Nat :=
  A.logStart+2*(A.limit-count)

def QueryArena.values (A : QueryArena workCap) (count : Nat) : Nat :=
  A.logStart+3*A.limit-count

structure QuerySim (A : QueryArena workCap) (wide : 16 < 2^bits)
    (inner : State Logical) (outer : State Outer)
    (patches : List (QueryPatch bits)) : Prop where
  position : outer.pc = stride (hi := hi) (hw := hw) wide*inner.pc
  registers : ∀ r : Fin 16, reg outer (queryReg r) = reg inner r
  table : (reg outer logTable).val = A.table patches.length
  limit : (reg outer logEnd).val = A.logStart+2*A.limit
  values : (reg outer logValues).val = A.values patches.length
  packedTableReg : (reg outer packedTable).val = A.packedD
  packedValuesReg : (reg outer packedValues).val = A.packedV
  log : QueryLogAt outer.data (A.table patches.length) (A.values patches.length) patches
  descriptors : Descriptors outer.data A.packedD A.rows
  logical : QueryMemoryView inner.data outer.data A.rows patches A.packedV


/-- The initial simulation uses the packed words and zero-filled virtual
workspace. The physical log is empty, so its unused cells are unrestricted. -/
theorem initialQuerySim (A : QueryArena workCap) (wide : 16 < 2^bits)
    (s : State Logical) (t : State Outer)
    (innerStart : s.pc = 0) (outerStart : t.pc = 0)
    (registers : ∀ r : Fin 16, reg t (queryReg r) = reg s r)
    (table : (reg t logTable).val = A.logStart+2*A.limit)
    (limit : (reg t logEnd).val = A.logStart+2*A.limit)
    (value : (reg t logValues).val = A.logStart+3*A.limit)
    (descriptor : (reg t packedTable).val = A.packedD)
    (packed : (reg t packedValues).val = A.packedV)
    (desc : Descriptors t.data A.packedD A.rows)
    (initial : s.data = initialQueryMemory t.data A.rows A.packedV logicalCap) :
    QuerySim A wide s t [] := by
  refine ⟨by rw [outerStart,innerStart,Nat.mul_zero],registers,?_,limit,?_,descriptor,packed,
    ⟨True.intro,True.intro⟩,desc,?_⟩
  · simpa [QueryArena.table] using table
  · simpa [QueryArena.values] using value
  · rw [initial]
    exact initialQueryMemory_view t.data A.rows A.packedV logicalCap

private theorem advance_next {L : RamProgram.Layout bits} {code : Program L}
    {u t : State L} {pc : Nat} (success : advance code u pc = some (.next t)) :
    pc < code.size ∧ { u with pc := pc } = t := by
  by_cases room : pc < code.size
  · exact ⟨room,by rw [advance,ite_eq_left room] at success; exact Transition.next.inj (Option.some.inj success)⟩
  · simp [advance,room] at success

private theorem pc_identity {L : RamProgram.Layout bits} (s : State L) :
    { s with pc := s.pc } = s := by cases s; rfl

private theorem position_fits (wide : 16 < 2^bits) {source : Program Logical}
    {pc : Nat} (room : pc ≤ source.size) :
    stride (hi := hi) (hw := hw) wide*pc <
      (compile (hi := hi) (hw := hw) wide source).size := by
  rw [compile_size]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ room)

private theorem QuerySim.move {A : QueryArena workCap} {wide : 16 < 2^bits}
    {s : State Logical} {t : State Outer} {patches : List (QueryPatch bits)}
    (sim : QuerySim A wide s t patches)
    {u : State Logical} {v : State Outer}
    (pc : v.pc = stride (hi := hi) (hw := hw) wide*u.pc)
    (regs : ∀ r : Fin 16, reg v (queryReg r) = reg u r)
    (pointers : ∀ r : Fin 37, 32 ≤ r.val → reg v r = reg t r)
    (logical : u.data = s.data) (physical : v.data = t.data) :
    QuerySim A wide u v patches := by
  refine ⟨pc,regs,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pointers logTable (by decide)]
    exact sim.table
  · rw [pointers logEnd (by decide)]
    exact sim.limit
  · rw [pointers logValues (by decide)]
    exact sim.values
  · rw [pointers packedTable (by decide)]
    exact sim.packedTableReg
  · rw [pointers packedValues (by decide)]
    exact sim.packedValuesReg
  · rw [physical]
    exact sim.log
  · rw [physical]
    exact sim.descriptors
  · rw [logical,physical]
    exact sim.logical

private def assignment {n : Nat} (op : Instr bits n) (regs : Fin n → Word bits)
    (input : Array (Word bits)) : Option (Fin n × Word bits) :=
  match op with
  | .imm d w => some (d,w)
  | .mov d x => some (d,regs x)
  | .add d x y => some (d,add (regs x) (regs y))
  | .sub d x y => some (d,sub (regs x) (regs y))
  | .band d x y => some (d,band (regs x) (regs y))
  | .shr1 d x => some (d,shr1Word (regs x))
  | .loadInput d x => input[(regs x).val]?.map (d,·)
  | _ => none

private theorem assignment_step {L : RamProgram.Layout bits} {source : Program L} {input : Input L}
    {s : State L} {op : Instr bits L.registerCount} {dst : Fin L.registerCount} {value : Word bits}
    (fetch : source[s.pc]? = some op)
    (computed : assignment op (reg s) input.words = some (dst,value)) :
    step source input s = advance source (putReg s dst value) (s.pc+1) := by
  cases op <;> simp only [assignment] at computed
  all_goals first
    | (exfalso; cases computed; done)
    | (obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj computed); unfold step; rw [fetch]; rfl)
    | skip
  case loadInput d x =>
    cases known : input.words[(reg s x).val]? with
    | none => simp [known] at computed
    | some w =>
      simp only [known,Option.map_some,Option.some.injEq,Prod.mk.injEq] at computed
      obtain ⟨rfl,rfl⟩ := computed
      unfold step
      rw [fetch]
      change (input.words[(reg s x).val]? >>= _) = _
      rw [known]
      rfl

private theorem assignment_lift {L : RamProgram.Layout bits} (op : Instr bits L.registerCount)
    (f : Fin L.registerCount → Fin 37) {s : State L} {t : State Outer}
    (regs : ∀ r, reg t (f r) = reg s r) (input : Array (Word bits)) :
    assignment (embedInstr (L := L) (A := Outer) f op) (reg t) input =
      (assignment op (reg s) input).map (fun pair => (f pair.1,pair.2)) := by
  cases op <;> simp [assignment,embedInstr,regs,Option.map_map,Function.comp_def]

private theorem slot_write (A : QueryArena workCap) (wide : 16 < 2^bits)
    (source : Program Logical) (logicalInput : Input Logical) (input : Input Outer)
    (inputSame : input.words = logicalInput.words)
    {s u : State Logical} {t : State Outer} {patches : List (QueryPatch bits)}
    (sim : QuerySim A wide s t patches) {op : Instr bits 16}
    (atPC : source[s.pc]? = some op) (ordinary : registerInstruction op = true)
    {d : Fin 16} {value : Word bits}
    (computedValue : assignment op (reg s) logicalInput.words = some (d,value))
    (next : step source logicalInput s = some (.next u)) :
    ∃ v, Steps (compile (hi := hi) (hw := hw) wide source) input 2 t v ∧ QuerySim A wide u v patches ∧ v.data = t.data := by
  let k := stride (hi := hi) (hw := hw) wide
  let code := compile (hi := hi) (hw := hw) wide source
  rw [assignment_step atPC computedValue] at next
  obtain ⟨room,eq⟩ := advance_next next
  subst u
  obtain ⟨first,second⟩ := fetch_registerSlot (hi := hi) (hw := hw) wide source atPC ordinary
  have atFirst : code[t.pc]? = some (embedInstr (L := Logical) (A := Outer) queryReg op) := by
    rw [sim.position]
    cases op <;> exact first
  have calcOut : assignment (embedInstr (L := Logical) (A := Outer) queryReg op) (reg t) input.words =
      some (queryReg d,value) := by
    rw [assignment_lift (L := Logical) (s := s) (t := t) op queryReg sim.registers,inputSame,computedValue]
    rfl
  let put := putReg t (queryReg d) value
  have mid : put.pc = t.pc+1 := rfl
  have atSecond : code[put.pc]? = some (.goto (k*(s.pc+1))) := by
    rw [mid,sim.position]
    exact second
  have ready : t.pc+1 < code.size := (Array.getElem?_eq_some_iff.mp atSecond).1
  have firstStep : step code input t = some (.next put) := by
    rw [assignment_step atFirst calcOut,advance,ite_eq_left ready]
    exact congrArg (fun w : State Outer => some (Transition.next w)) (pc_identity put)
  have dest : k*(s.pc+1) < code.size := position_fits wide (Nat.le_of_lt room)
  let v : State Outer := {put with pc := k*(s.pc+1)}
  have last : step code input put = some (.next v) := step_goto_at atSecond dest
  refine ⟨v,.cons firstStep (.cons last (.zero v)),sim.move rfl ?_ ?_ rfl rfl,rfl⟩
  · intro r
    change reg put (queryReg r) = reg (putReg s d value) r
    rw [reg_putReg,reg_putReg]
    by_cases eq : r = d
    · subst r; simp
    · have ne : queryReg r ≠ queryReg d := by
        intro same
        apply eq
        exact Fin.ext (congrArg (fun (r : Fin 37) => r.val) same)
      rw [ite_eq_right ne,ite_eq_right eq]
      exact sim.registers r
  · intro r high
    change reg put r = reg t r
    have ne : r ≠ queryReg d := by
      intro eq
      have value := congrArg (fun (r : Fin 37) => r.val) eq
      change r.val = d.val at value
      have hd := d.isLt
      omega
    rw [reg_putReg,ite_eq_right ne]


private theorem slot_jump (A : QueryArena workCap) (wide : 16 < 2^bits)
    (source : Program Logical) (logicalInput : Input Logical) (input : Input Outer)
    {s u : State Logical} {t : State Outer} {patches : List (QueryPatch bits)}
    (sim : QuerySim A wide s t patches) {dest : Nat}
    (atPC : source[s.pc]? = some (.goto dest))
    (next : step source logicalInput s = some (.next u)) :
    ∃ v, Steps (compile (hi := hi) (hw := hw) wide source) input 1 t v ∧ QuerySim A wide u v patches ∧ v.data = t.data := by
  let k := stride (hi := hi) (hw := hw) wide
  let code := compile (hi := hi) (hw := hw) wide source
  have found : code[t.pc]? = some (.goto (k*dest)) := by
    rw [sim.position]
    exact fetch_jumpSlot wide source atPC
  unfold step at next
  rw [atPC] at next
  change advance source s dest = _ at next
  obtain ⟨room,eq⟩ := advance_next next
  subst u
  let v : State Outer := {t with pc := k*dest}
  have trace : step code input t = some (.next v) := step_goto_at found (position_fits wide (Nat.le_of_lt room))
  exact ⟨v,.cons trace (.zero v),sim.move rfl sim.registers (fun _ _ => rfl) rfl rfl,rfl⟩

private theorem slot_branch (A : QueryArena workCap) (wide : 16 < 2^bits)
    (source : Program Logical) (logicalInput : Input Logical) (input : Input Outer)
    {s u : State Logical} {t : State Outer} {patches : List (QueryPatch bits)}
    (sim : QuerySim A wide s t patches) {a b : Fin 16} {yes no : Nat}
    (atPC : source[s.pc]? = some (.branchLt a b yes no))
    (next : step source logicalInput s = some (.next u)) :
    ∃ v, Steps (compile (hi := hi) (hw := hw) wide source) input 1 t v ∧ QuerySim A wide u v patches ∧ v.data = t.data := by
  let k := stride (hi := hi) (hw := hw) wide
  let code := compile (hi := hi) (hw := hw) wide source
  let dest := if ltb (reg s a) (reg s b) then yes else no
  unfold step at next
  rw [atPC] at next
  change advance source s dest = _ at next
  obtain ⟨room,eq⟩ := advance_next next
  subst u
  have found : code[t.pc]? = some (.branchLt (queryReg a) (queryReg b) (k*yes) (k*no)) := by
    rw [sim.position]
    exact fetch_branchSlot wide source atPC
  have target : (if ltb (reg t (queryReg a)) (reg t (queryReg b)) then k*yes else k*no) = k*dest := by
    rw [sim.registers a,sim.registers b]
    unfold dest
    split <;> rfl
  let v : State Outer := {t with pc := k*dest}
  have trace : step code input t = some (.next v) := by
    have taken := step_branchLt_at (input := input) found
      (by rw [target]; exact position_fits wide (Nat.le_of_lt room))
    rw [target] at taken
    exact taken
  exact ⟨v,.cons trace (.zero v),sim.move rfl sim.registers (fun _ _ => rfl) rfl rfl,rfl⟩

private theorem next_load {source : Program Logical} {input : Input Logical}
    {s u : State Logical} {d a : Fin 16}
    (atPC : source[s.pc]? = some (.loadData d a)) (next : step source input s = some (.next u)) :
    ∃ w, s.data[(reg s a).val]? = some w ∧ u = putReg s d w := by
  unfold step at next
  rw [atPC] at next
  change (s.data[(reg s a).val]? >>= _) = _ at next
  cases found : s.data[(reg s a).val]? with
  | none => simp [found] at next
  | some w =>
    rw [found] at next
    change advance source (writeReg s d w) (s.pc+1) = _ at next
    have state := (advance_next next).2
    exact ⟨w,rfl,state.symm⟩

private theorem next_store {source : Program Logical} {input : Input Logical}
    {s u : State Logical} {a d : Fin 16}
    (atPC : source[s.pc]? = some (.storeData a d)) (next : step source input s = some (.next u)) :
    ∃ fit : (reg s a).val < s.data.size, u.pc = s.pc+1 ∧
      u.regs = s.regs ∧ u.data = s.data.set (reg s a).val (reg s d) fit := by
  have fit : (reg s a).val < s.data.size := by
    by_cases valid : (reg s a).val < s.data.size
    · exact valid
    · unfold step at next
      rw [atPC] at next
      change (if h : (reg s a).val < s.data.size then _ else none) = _ at next
      rw [dite_eq_right valid] at next
      cases next
  have room : s.pc+1 < source.size := by
    by_cases valid : s.pc+1 < source.size
    · exact valid
    · unfold step at next
      rw [atPC] at next
      change (if h : (reg s a).val < s.data.size then _ else none) = _ at next
      rw [dite_eq_left fit] at next
      simp [advance,valid] at next
  obtain ⟨t,ran,pc,regs,stored⟩ := RamDagReach.step_storeData_at (input := input) atPC room fit
  have eq := Transition.next.inj (Option.some.inj (next.symm.trans ran))
  subst u
  exact ⟨fit,pc,regs,stored⟩

private theorem pc_update {L : RamProgram.Layout bits} (s : State L) (p : Nat) (position : s.pc = p) :
    {s with pc := p} = s := by
  subst p
  exact pc_identity s

private theorem slot_load (A : QueryArena workCap) (wide : 16 < 2^bits)
    (source : Program Logical) (logicalInput : Input Logical) (input : Input Outer)
    {s u : State Logical} {t : State Outer} {patches : List (QueryPatch bits)}
    (sim : QuerySim A wide s t patches) {dst addr : Fin 16}
    (atPC : source[s.pc]? = some (.loadData dst addr)) (next : step source logicalInput s = some (.next u))
    (logCount : patches.length ≤ A.limit) (word : workCap < 2^bits) :
    ∃ v work, work ≤ 10*A.limit+112 ∧
      Steps (compile (hi := hi) (hw := hw) wide source) input work t v ∧ QuerySim A wide u v patches ∧ v.data = t.data := by
  let k := stride (hi := hi) (hw := hw) wide
  obtain ⟨w,cell,eq⟩ := next_load atPC next
  subst u
  have tableEnd : A.table patches.length+2*patches.length = A.logStart+2*A.limit := by
    unfold QueryArena.table
    omega
  have tableFit : A.table patches.length+2*patches.length ≤ workCap := by
    rw [tableEnd]
    have := A.capacity
    omega
  have valueFit : A.values patches.length+patches.length ≤ workCap := by
    unfold QueryArena.values
    have := A.capacity
    omega
  have basePositive : 0 < A.values patches.length := by
    unfold QueryArena.values
    have := A.payload_before
    have := A.packed_positive
    omega
  have staticRoom : A.packedD+16 ≤ workCap := by
    have before := A.descriptors_before
    rw [A.eight] at before
    have := A.payload_before
    have := A.capacity
    omega
  have payloadRoom : A.packedV+payloadWords A.rows ≤ workCap :=
    Nat.le_trans A.payload_before (by have := A.capacity; omega)
  obtain ⟨done,work,bound,ran,memory,regs,ptr⟩ :=
    run_loadBlock wide input t dst addr A.rows A.eight patches sim.table sim.values
      (sim.limit.trans tableEnd.symm) sim.packedTableReg sim.packedValuesReg
      sim.log sim.descriptors tableFit basePositive valueFit staticRoom A.packed_positive payloadRoom word
  have answer : overlayQueryWord t.data A.rows patches A.packedV (reg t (queryReg addr)).val = w := by
    rw [sim.registers addr]
    exact Option.some.inj ((sim.logical _ (Array.getElem?_eq_some_iff.mp cell).1).symm.trans cell)
  let v : State Outer := {done with pc := k*(s.pc+1)}
  have trace := run_compiled_load wide source input dst addr atPC ran
  change Steps (compile (hi := hi) (hw := hw) wide source) input work {t with pc := k*s.pc} v at trace
  rw [pc_update t (k*s.pc) sim.position] at trace
  refine ⟨v,work,by omega,trace,sim.move rfl ?_ ptr rfl memory,memory⟩
  intro r
  change reg done (queryReg r) = reg (putReg s dst w) r
  rw [regs r,reg_putReg,answer,sim.registers r]

private theorem slot_store (A : QueryArena workCap) (wide : 16 < 2^bits)
    (source : Program Logical) (logicalInput : Input Logical) (input : Input Outer)
    {s u : State Logical} {t : State Outer} {patches : List (QueryPatch bits)}
    (sim : QuerySim A wide s t patches) {addr value : Fin 16}
    (atPC : source[s.pc]? = some (.storeData addr value)) (next : step source logicalInput s = some (.next u))
    (logCount : patches.length < A.limit) (word : workCap < 2^bits) :
    let patch : QueryPatch bits := ⟨reg s addr,reg s value⟩
    ∃ v, Steps (compile (hi := hi) (hw := hw) wide source) input 17 t v ∧
      QuerySim A wide u v (patch::patches) ∧
      (∀ j, j < A.logStart ∨ A.logStart+3*A.limit ≤ j → v.data[j]? = t.data[j]?) := by
  intro patch
  let k := stride (hi := hi) (hw := hw) wide
  obtain ⟨fit,uPC,uRegs,uData⟩ := next_store atPC next
  have fitT : (reg t (queryReg addr)).val < s.data.size := by rw [sim.registers addr]; exact fit
  obtain ⟨tableRoom,baseRoom,separate,afterPacked,cap,tableNext,baseNext⟩ :=
    queryLog_nextRoom (count := patches.length) logCount A.capacity
  change 2 ≤ A.table patches.length at tableRoom
  change 1 ≤ A.values patches.length at baseRoom
  change A.table patches.length+2*patches.length ≤ A.values patches.length-1 at separate
  change A.logStart ≤ A.table patches.length-2 at afterPacked
  change A.values patches.length+patches.length ≤ workCap at cap
  change A.table patches.length-2 = A.table (patches.length+1) at tableNext
  change A.values patches.length-1 = A.values (patches.length+1) at baseNext
  obtain ⟨done,ran,tableAfter,baseAfter,regs,log,packed,view,frame⟩ :=
    run_storeBlock wide input t addr value A.rows patches s.data sim.table sim.values sim.log
      sim.descriptors sim.logical fitT tableRoom baseRoom separate (Nat.le_trans A.payload_before afterPacked)
      A.descriptors_before cap word
  let v : State Outer := {done with pc := k*(s.pc+1)}
  have runSlot := run_compiled_store wide source input addr value atPC ran
  change Steps (compile (hi := hi) (hw := hw) wide source) input 17 {t with pc := k*s.pc} v at runSlot
  rw [pc_update t (k*s.pc) sim.position] at runSlot
  have samePatch : (⟨reg t (queryReg addr),reg t (queryReg value)⟩ : QueryPatch bits) = patch := by
    rw [sim.registers addr,sim.registers value]
  refine ⟨v,runSlot,?_,?_⟩
  · refine ⟨by change k*(s.pc+1) = _; rw [uPC],?_,?_,?_,?_,?_,?_,?_,packed,?_⟩
    · intro r
      have eq : reg u r = reg s r := by unfold reg readReg; simp only [uRegs]
      exact (regs (queryReg r) (.inl r.isLt)).trans ((sim.registers r).trans eq.symm)
    · exact tableAfter.trans tableNext
    · exact (congrArg Fin.val (regs logEnd (.inr (.inl rfl)))).trans sim.limit
    · exact baseAfter.trans baseNext
    · exact (congrArg Fin.val (regs packedTable (.inr (.inr (by decide))))).trans sim.packedTableReg
    · exact (congrArg Fin.val (regs packedValues (.inr (.inr (by decide))))).trans sim.packedValuesReg
    · change QueryLogAt done.data (A.table (patches.length+1)) (A.values (patches.length+1)) (patch::patches)
      rw [← tableNext,← baseNext,← samePatch]
      exact log
    · rw [uData]
      have transport (q : QueryPatch bits) (eq : q = patch) (h : q.address.val < s.data.size)
          (mem : QueryMemoryView (s.data.set q.address.val q.value h) done.data A.rows (q::patches) A.packedV) :
          QueryMemoryView (s.data.set (reg s addr).val (reg s value) fit) v.data A.rows (patch::patches) A.packedV := by
        subst q
        exact mem
      exact transport _ samePatch fitT view

  · intro j outside
    change done.data[j]? = t.data[j]?
    have high : A.values patches.length ≤ A.logStart+3*A.limit := by
      unfold QueryArena.values
      omega
    exact frame j (by omega) (by omega) (by omega)


private theorem assignment_available {source : Program Logical} {input : Input Logical}
    {s u : State Logical} {op : Instr bits 16}
    (atPC : source[s.pc]? = some op) (normal : registerInstruction op = true)
    (next : step source input s = some (.next u)) :
    ∃ d w, assignment op (reg s) input.words = some (d,w) := by
  cases op <;> first
    | exact ⟨_,_,rfl⟩
    | exact (Bool.noConfusion normal)
    | skip
  case loadInput d a =>
    cases found : input.words[(reg s a).val]? with
    | some w => exact ⟨d,w,by simp [assignment,found]⟩
    | none =>
      unfold step at next
      rw [atPC] at next
      change (input.words[(reg s a).val]? >>= _) = _ at next
      simp [found] at next

private theorem slot_next (A : QueryArena workCap) (wide : 16 < 2^bits)
    (source : Program Logical) (logicalInput : Input Logical) (input : Input Outer)
    (inputSame : input.words = logicalInput.words)
    {s u : State Logical} {t : State Outer} {patches : List (QueryPatch bits)}
    (sim : QuerySim A wide s t patches) (next : step source logicalInput s = some (.next u))
    (room : patches.length < A.limit) (word : workCap < 2^bits) :
    ∃ v log steps, log.length ≤ patches.length+1 ∧ steps ≤ 10*A.limit+112 ∧
      Steps (compile (hi := hi) (hw := hw) wide source) input steps t v ∧ QuerySim A wide u v log ∧
      (∀ j, j < A.logStart ∨ A.logStart+3*A.limit ≤ j → v.data[j]? = t.data[j]?) := by
  cases atPC : source[s.pc]? with
  | none => simp [step,atPC] at next
  | some op =>
    by_cases ordinary : registerInstruction op = true
    · obtain ⟨d,w,computedValue⟩ := assignment_available atPC ordinary next
      obtain ⟨v,path,related,eq⟩ := slot_write A wide source logicalInput input inputSame sim atPC ordinary computedValue next
      exact ⟨v,patches,2,by omega,by omega,path,related,fun j _ => congrArg (fun a : Array (Word bits) => a[j]?) eq⟩
    · cases op <;> try (exact (ordinary rfl).elim)
      case loadData dst addr =>
        obtain ⟨v,steps,bounded,path,related,saved⟩ :=
          slot_load A wide source logicalInput input sim atPC next (Nat.le_of_lt room) word
        exact ⟨v,patches,steps,by omega,bounded,path,related,fun j _ => congrArg (fun a : Array (Word bits) => a[j]?) saved⟩
      case storeData addr val =>
        obtain ⟨v,path,related,saved⟩ := slot_store A wide source logicalInput input sim atPC next room word
        exact ⟨v,_,17,by simp,by omega,path,related,saved⟩
      case branchLt lhs rhs yes no =>
        obtain ⟨v,path,related,saved⟩ := slot_branch A wide source logicalInput input sim atPC next
        exact ⟨v,patches,1,by omega,by omega,path,related,fun j _ => congrArg (fun a : Array (Word bits) => a[j]?) saved⟩
      case goto dest =>
        obtain ⟨v,path,related,saved⟩ := slot_jump A wide source logicalInput input sim atPC next
        exact ⟨v,patches,1,by omega,by omega,path,related,fun j _ => congrArg (fun a : Array (Word bits) => a[j]?) saved⟩
      case halt => simp [step,atPC] at next

/-- Refine the complete terminating query trace. At most one log row is
added per source instruction and all cells outside the log are preserved. -/
theorem run_compiled_trace (A : QueryArena workCap) (wide : 16 < 2^bits)
    (source : Program Logical) (logicalInput : Input Logical) (input : Input Outer)
    (inputSame : input.words = logicalInput.words)
    {s : State Logical} {states : List (State Logical)} {result : Result Logical}
    (trace : SuccessfulTrace source logicalInput s states result)
    {t : State Outer} {patches : List (QueryPatch bits)}
    (sim : QuerySim A wide s t patches) (budget : patches.length+result.executed ≤ A.limit)
    (word : workCap < 2^bits) :
    ∃ v log steps, steps ≤ result.executed*(10*A.limit+112) ∧ log.length ≤ A.limit ∧
      run (compile (hi := hi) (hw := hw) wide source) input steps t = some ⟨v,steps⟩ ∧
      QuerySim A wide result.finalState v log ∧
      (∀ j, j < A.logStart ∨ A.logStart+3*A.limit ≤ j → v.data[j]? = t.data[j]?) := by
  induction trace generalizing t patches with
  | halted halted =>
    obtain ⟨atPC,eq⟩ := halted_fetch_and_state halted
    subst_vars
    have found : (compile (hi := hi) (hw := hw) wide source)[t.pc]? = some .halt := by
      rw [sim.position]
      exact fetch_haltSlot wide source atPC
    have targetHalt := step_halt_at (input := input) found
    exact ⟨t,patches,1,by simp,by simpa using Nat.le_trans (Nat.le_add_right _ _) budget,
      (Steps.zero t).halts targetHalt,sim,fun _ _ => rfl⟩
  | @next s u states result next trace ih =>
    change patches.length+(result.executed+1) ≤ A.limit at budget
    obtain ⟨mid,patched,work,count,one,path,related,saved⟩ :=
      slot_next A wide source logicalInput input inputSame sim next (by omega) word
    obtain ⟨v,log,suffix,cost,space,ran,matchFinal,frame⟩ := ih related (by omega)
    refine ⟨v,log,work+suffix,?_,space,path.thenRun ran,matchFinal,?_⟩
    · change work+suffix ≤ (result.executed+1)*(10*A.limit+112)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro j outside
      exact (frame j outside).trans (saved j outside)

theorem run_compiled_query (A : QueryArena workCap) (wide : 16 < 2^bits)
    (source : Program Logical) (logicalInput : Input Logical) (input : Input Outer)
    (inputSame : input.words = logicalInput.words)
    {s u : State Logical} {t : State Outer} {steps : Nat}
    (original : run source logicalInput steps s = some ⟨u,steps⟩)
    (sim : QuerySim A wide s t []) (budget : steps ≤ A.limit) (word : workCap < 2^bits) :
    ∃ v log work states, work ≤ A.limit*(10*A.limit+112) ∧ log.length ≤ A.limit ∧
      run (compile (hi := hi) (hw := hw) wide source) input work t = some ⟨v,work⟩ ∧
      SuccessfulTrace (compile (hi := hi) (hw := hw) wide source) input t states ⟨v,work⟩ ∧
      tracePeakWords input states = footprint Outer ∧ QuerySim A wide u v log ∧
      (∀ j, j < A.logStart ∨ A.logStart+3*A.limit ≤ j → v.data[j]? = t.data[j]?) := by
  obtain ⟨_,trace⟩ := run_has_successfulTrace original
  obtain ⟨v,log,work,bounded,space,ran,related,saved⟩ :=
    run_compiled_trace A wide source logicalInput input inputSame trace sim (by simpa) word
  obtain ⟨states,executed⟩ := run_has_successfulTrace ran
  exact ⟨v,log,work,states,Nat.le_trans bounded (Nat.mul_le_mul_right _ budget),space,ran,
    executed,executed.peak_eq,related,saved⟩


open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open ExitMap.Retention (RankBound)
open RamWeightedSlices (sliceWords)
open RamQuotientWindows (Windows Addresses)
open RamEndpointRows (Banks)
open RamQuotientResident (Prepared)
open RamQuotientSeed (image)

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

/-- The resident quotient lookup runs directly against its packed owner bank
and returns the certified answer in the corresponding physical registers. -/
theorem run_compiled_lookup {C : Windows (F).size logicalCap} {A : Addresses bits}
    {L : RamQuotientReader.Layout (F) bits logicalCap} {K : Banks (F).size logicalCap}
    (Q : QueryArena workCap) (wide : 28 < 2^bits) (logicalWord : logicalCap < 2^bits)
    (fitD : sliceWords (F).size < 2^bits)
    (fitO : sliceWords (4*(F).size+1) < 2^bits) (logicalInput : Input Logical)
    {s : State Logical} {top bases : Nat}
    (ready : Prepared B C A L K (Nat.lt_trans (by decide : 16 < 28) wide) fitD fitO top bases s)
    (cut : CutPair H) (ordered : cut.fst < cut.snd) (y : Vertex H)
    (bounds : ∀ z, RankBound top ((O).entering z).2)
    (descriptorFit : L.recognition.descriptor.val+7 ≤ L.recognition.search.board.base.val)
    (dropKeyAt : L.read.dropKeys.val = K.descriptor)
    (keyFit : H.vertexCount < 2^bits) (sitesFit : 4*(F).size+1 ≤ 2^bits)
    (rankBase : (image s).reg 4 = L.recognition.ranks) (labelBase : (image s).reg 5 = L.recognition.labels)
    (left : (image s).reg 6 = cut.fst.val) (right : (image s).reg 7 = cut.snd.val)
    (rawRecords : (image s).reg 8 = L.recognition.search.records) (target : (image s).reg 11 = y.val)
    (input : Input Outer) (inputSame : input.words = logicalInput.words)
    {initial : State Outer}
    (sim : QuerySim Q (Nat.lt_trans (by decide : 16 < 28) wide) (Phase.initial s) initial [])
    (budget : Q.limit = 6489) (word : workCap < 2^bits) :
    let code := (RamPairQuerySetup.lookup (hi := hi) (hw := hl) L ⟨A.args,A.tree⟩ (D).positive wide logicalWord).code
    let compiled := compile (hi := hi) (hw := hw) (Nat.lt_trans (by decide : 16 < 28) wide) code
    ∃ (result : State Outer) (logical : State Logical) (log : List (QueryPatch bits))
      (work : Nat) (states : List (State Outer)),
      work ≤ 6489*(10*6489+112) ∧ log.length ≤ 6489 ∧
      run compiled input work initial = some ⟨result,work⟩ ∧
      SuccessfulTrace compiled input initial states ⟨result,work⟩ ∧
      tracePeakWords input states = footprint Outer ∧
      (∀ r : Fin 16, reg result (queryReg r) = reg logical r) ∧
      RamQuotientReader.Answer B cut y top logical ∧
      (∀ j, j < Q.logStart ∨ Q.logStart+3*Q.limit ≤ j → result.data[j]? = initial.data[j]?) := by
  intro code compiled
  obtain ⟨logical,work,_,bounded,original,_,_,_,answer⟩ :=
    Prepared.run_lookup B wide logicalWord fitD fitO logicalInput ready cut ordered y bounds
      descriptorFit dropKeyAt keyFit sitesFit rankBase labelBase left right rawRecords target
  obtain ⟨result,log,steps,states,time,space,ran,trace,peak,related,frame⟩ :=
    run_compiled_query Q (Nat.lt_trans (by decide : 16 < 28) wide) code logicalInput input
      inputSame (s := Phase.initial s) (u := logical) (steps := work) original sim
      (budget.symm ▸ bounded) word
  exact ⟨result,logical,log,steps,states,by simpa [budget] using time,by simpa [budget] using space,
    ran,trace,peak,related.registers,answer,frame⟩

end PaperB.StaticLookup.RamOwnerRetention.QueryCompile
