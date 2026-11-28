module

public import PaperB.RamOwnerQueryAccess

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamOwnerRetention.QueryCompile

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}

/-- Sixteen query registers, sixteen memory-worker registers, and five
shared pointers for the write log and the retained owner. -/
abbrev queryLayout (bits inputCap workCap : Nat)
    (hi : inputCap ≤ 2^bits) (hw : workCap ≤ 2^bits) : RamProgram.Layout bits :=
  ⟨37,inputCap,workCap,hi,hw⟩

local notation "Outer" => queryLayout bits inputCap workCap hi hw
local notation "Kernel" => outerLayout bits inputCap workCap hi hw

def queryReg (r : Fin 16) : Fin 37 := ⟨r.val,Nat.lt_trans r.isLt (by decide : 16 < 37)⟩
def workerReg (r : Fin 16) : Fin 37 := ⟨16+r.val,Nat.lt_trans (Nat.add_lt_add_left r.isLt 16) (by decide : 16+16 < 37)⟩

abbrev logTable : Fin 37 := 32
abbrev logEnd : Fin 37 := 33
abbrev logValues : Fin 37 := 34
abbrev packedTable : Fin 37 := 35
abbrev packedValues : Fin 37 := 36

theorem workerReg_injective {a b : Fin 16} : workerReg a = workerReg b → a = b := by
  intro eq
  apply Fin.ext
  have values := congrArg Fin.val eq
  change 16+a.val = 16+b.val at values
  exact Nat.add_left_cancel values

private def workerMap : ArenaMap Kernel Outer := workerReg

private def embedWorker (p : Phase Kernel) : Phase Outer where
  code := embedProgram workerMap p.code
  haltPC := p.haltPC
  haltFits := by rw [size_embedProgram]; exact p.haltFits
  haltAt := by rw [getElem?_embedProgram,p.haltAt]; rfl
  uniqueHalt := by
    intro j atJ
    rw [getElem?_embedProgram] at atJ
    cases h : p.code[j]? with
    | none => simp [h] at atJ
    | some instr =>
      rw [h,Option.map_some] at atJ
      have prev : instr = .halt := by cases instr <;> cases atJ <;> rfl
      exact p.uniqueHalt j (by rw [h,prev])

private inductive Transfer (bits : Nat) where
  | reg (dst src : Fin 37)
  | word (dst : Fin 37) (value : Word bits)

private def Transfer.instr : Transfer bits → Instr bits 37
  | .reg dst src => .mov dst src
  | .word dst value => .imm dst value

private def transferPhase (ops : List (Transfer bits)) : Phase Outer :=
  let body := ops.map Transfer.instr
  Phase.ofLast (body ++ [Instr.halt]).toArray body.length
    (by simp) (by simp) (by
      simp only [List.take_left, List.all_eq_true]
      intro instr member
      obtain ⟨op,_,rfl⟩ := List.mem_map.mp member
      cases op <;> rfl)


private def Transfer.eval (regs : Fin 37 → Word bits) : Transfer bits → Fin 37 → Word bits
  | .reg d src => fun r => if r = d then regs src else regs r
  | .word d value => fun r => if r = d then value else regs r

private theorem transfer_step (input : Input Outer) {code : Program Outer} {s : State Outer}
    (op : Transfer bits) (fetch : code[s.pc]? = some op.instr) (room : s.pc+1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc+1 ∧ t.data = s.data ∧
      (fun r => reg t r) = op.eval (fun r => reg s r) := by
  cases op with
  | reg d src =>
    obtain ⟨t,advance,pc,result,keep,mem⟩ := RamDagReach.step_mov_at (input := input) fetch room
    refine ⟨t,advance,pc,mem,?_⟩
    funext r
    by_cases same : r = d
    · subst r
      simp [Transfer.eval,result]
    · simp [Transfer.eval,same,keep r same]
  | word d value =>
    obtain ⟨t,advance,pc,result,keep,mem⟩ := RamDagReach.step_imm_at (input := input) fetch room
    refine ⟨t,advance,pc,mem,?_⟩
    funext r
    by_cases same : r = d
    · subst r
      simp [Transfer.eval,result]
    · simp [Transfer.eval,same,keep r same]

private theorem transfer_steps (input : Input Outer) {code : Program Outer} (s : State Outer)
    (ops : List (Transfer bits)) (placed : Placed code s.pc (ops.map Transfer.instr))
    (fit : s.pc+ops.length < code.size) :
    ∃ t, Steps code input ops.length s t ∧ t.pc = s.pc+ops.length ∧ t.data = s.data ∧
      (fun r => reg t r) = ops.foldl Transfer.eval (fun r => reg s r) := by
  induction ops generalizing s with
  | nil => exact ⟨s,.zero s,rfl,rfl,rfl⟩
  | cons head rest ih =>
    have found : code[s.pc]? = some head.instr := placed 0 head.instr (by simp)
    have next : s.pc+1 < code.size := by simp only [List.length_cons] at fit; omega
    obtain ⟨u,move,pcU,memU,regsU⟩ := transfer_step input head found next
    have suffix : Placed code u.pc (rest.map Transfer.instr) := by
      intro j instr atJ
      rw [pcU,Nat.add_assoc, Nat.add_comm 1 j, ← Nat.succ_eq_add_one]
      exact placed (Nat.succ j) instr atJ
    obtain ⟨t,trace,pcT,memT,regsT⟩ := ih u suffix
      (by simp only [List.length_cons] at fit; rw [pcU]; omega)
    refine ⟨t,.cons move trace,by rw [pcT,pcU]; simp only [List.length_cons]; omega,memT.trans memU,?_⟩
    rw [regsT,regsU]
    rfl

private theorem run_transferPhase (input : Input Outer) (s : State Outer) (ops : List (Transfer bits)) :
    ∃ t, run (transferPhase (hi := hi) (hw := hw) ops).code input (ops.length+1)
      (Phase.initial s) = some ⟨t,ops.length+1⟩ ∧ t.data = s.data ∧
      (fun r => reg t r) = ops.foldl Transfer.eval (fun r => reg s r) := by
  let p := transferPhase (hi := hi) (hw := hw) ops
  have stop : p.haltPC = ops.length := by simp [p,transferPhase,Phase.ofLast]
  have placed : Placed p.code 0 (ops.map Transfer.instr) := by
    intro j instr found
    rw [Nat.zero_add]
    change ((ops.map Transfer.instr ++ [Instr.halt]).toArray)[j]? = _
    rw [List.getElem?_toArray, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp found).1)]
    exact found
  obtain ⟨t,steps,position,dataT,regsT⟩ :=
    transfer_steps input (Phase.initial s) ops placed (by change 0+ops.length < p.code.size; rw [Nat.zero_add, ← stop]; exact p.haltFits)
  have halt := step_halt_at (code := p.code) (input := input) (s := t)
    (by rw [position]; change p.code[0+ops.length]? = _; rw [Nat.zero_add, ← stop]; exact p.haltAt)
  exact ⟨t,steps.halts halt,dataT,regsT⟩

private def workerState (s : State Outer) : State Kernel :=
  ⟨Array.ofFn fun r : Fin 16 => reg s (workerReg r), s.data, 0, by simp [outerLayout], s.data_size⟩

private def workerInput (i : Input Outer) : Input Kernel := ⟨i.words,i.size_eq⟩

private theorem workerState_reg (s : State Outer) (r : Fin 16) :
    reg (workerState s) r = reg s (workerReg r) := by
  unfold reg readReg
  simp [workerState]
  rfl

private theorem workerAgreement (s : State Outer) :
    ArenaAgreement workerMap (Phase.initial s) (workerState s) (Phase.initial s) :=
  ⟨rfl,rfl,workerState_reg s, fun _ _ => rfl⟩

private theorem run_embedWorker (input : Input Outer) (s : State Outer) (p : Phase Kernel)
    {t : State Kernel} {steps : Nat}
    (ran : run p.code (workerInput input) steps (workerState s) = some ⟨t,steps⟩) :
    ∃ u, run (embedWorker p).code input steps (Phase.initial s) = some ⟨u,steps⟩ ∧
      u.data = t.data ∧ (∀ r : Fin 16, reg u (workerReg r) = reg t r) ∧
      (∀ r : Fin 37, r.val < 16 ∨ 32 ≤ r.val → reg u r = reg s r) := by
  obtain ⟨k,halted,trace,halt,count⟩ := run_has_steps_then_halt ran
  obtain ⟨v,u,prefixTrace,stop,agrees⟩ :=
    trace.embedRegisterFramesWithStore_thenHalt (j := input) halt
      workerReg_injective rfl (workerAgreement s)
  refine ⟨u,?_,agrees.data_eq.symm,fun r => (agrees.reg_eq r).symm,?_⟩
  · change steps = k+1 at count
    rw [count]
    exact prefixTrace.halts stop
  · intro r outside
    apply agrees.frame
    intro i eq
    have e := congrArg Fin.val eq
    change 16+i.val = r.val at e
    have fit : i.val < 16 := i.isLt
    omega

private def readArgs (wide : 16 < 2^bits) (addr : Fin 16) : List (Transfer bits) :=
  [.reg (workerReg 0) (queryReg addr),
   .reg (workerReg 1) logTable, .reg (workerReg 2) logEnd, .reg (workerReg 3) logValues,
   .word (workerReg 4) ⟨1,Nat.lt_trans (by decide : 1 < 16) wide⟩,
   .word (workerReg 9) ⟨2,Nat.lt_trans (by decide : 2 < 16) wide⟩,
   .reg (workerReg 10) packedTable, .reg (workerReg 11) packedValues, .word (workerReg 12) 0]

private def writeArgs (addr value : Fin 16) : List (Transfer bits) :=
  [.reg (workerReg 0) (queryReg addr),
   .reg (workerReg 1) logTable, .reg (workerReg 3) logValues,
   .reg (workerReg 10) (queryReg value)]

private def readExit (dst : Fin 16) : List (Transfer bits) := [.reg (queryReg dst) (workerReg 8)]
private def writeExit : List (Transfer bits) := [.reg logTable (workerReg 1), .reg logValues (workerReg 3)]

def loadBlock (wide : 16 < 2^bits) (dst addr : Fin 16) : Phase Outer :=
  (transferPhase (readArgs wide addr)).link
    ((embedWorker (readQueryOverlay wide)).link (transferPhase (readExit dst)))

def storeBlock (wide : 16 < 2^bits) (addr value : Fin 16) : Phase Outer :=
  (transferPhase (writeArgs addr value)).link
    ((embedWorker (pushQueryPatch (Nat.lt_trans (by decide : 2 < 16) wide))).link
      (transferPhase writeExit))


private def Transfer.dst : Transfer bits → Fin 37
  | .reg d _ => d
  | .word d _ => d

private theorem transfer_keep {ops : List (Transfer bits)} {regs : Fin 37 → Word bits} {r : Fin 37}
    (safe : ∀ op ∈ ops, r ≠ op.dst) : ops.foldl Transfer.eval regs r = regs r := by
  induction ops generalizing regs with
  | nil => rfl
  | cons a rest ih =>
    change rest.foldl Transfer.eval (a.eval regs) r = _
    rw [ih (fun op mem => safe op (.tail _ mem))]
    have noWrite := safe a (.head _)
    cases a with
    | reg d src =>
      change (if r = d then regs src else regs r) = regs r
      exact ite_eq_right (show r ≠ d from noWrite)
    | word d value =>
      change (if r = d then value else regs r) = regs r
      exact ite_eq_right (show r ≠ d from noWrite)

private theorem readArgs_only_worker (wide : 16 < 2^bits) (a : Fin 16)
    {op : Transfer bits} (mem : op ∈ readArgs wide a) : ∃ r, op.dst = workerReg r := by
  simp only [readArgs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,rfl⟩

private theorem worker_away {r : Fin 37} (away : r.val < 16 ∨ 32 ≤ r.val) (w : Fin 16) :
    r ≠ workerReg w := by
  intro eq
  have d : r.val = 16+w.val := congrArg Fin.val eq
  have := w.isLt
  omega

private theorem queryReg_injective {x y : Fin 16} (eq : queryReg x = queryReg y) : x = y :=
  Fin.ext (congrArg (fun r : Fin 37 => r.val) eq)

private theorem regs_eq {s t : State Outer} (same : s.regs = t.regs) (r : Fin 37) :
    reg s r = reg t r := by
  unfold reg readReg
  simp only [same]

/-- The complete load block implements a logical memory read. Only its
destination among the original query registers changes. -/
theorem run_loadBlock (wide : 16 < 2^bits) (input : Input Outer) (s : State Outer)
    (dst addr : Fin 16) (rows : List Span) (count : rows.length = 8)
    (patches : List (QueryPatch bits)) {logD logV packedD packedV : Nat}
    (logDAt : (reg s logTable).val = logD) (logVAt : (reg s logValues).val = logV)
    (logEndAt : (reg s logEnd).val = logD+2*patches.length)
    (packedDAt : (reg s packedTable).val = packedD) (packedVAt : (reg s packedValues).val = packedV)
    (log : QueryLogAt s.data logD logV patches) (packed : Descriptors s.data packedD rows)
    (logDRoom : logD+2*patches.length ≤ workCap) (logPositive : 0 < logV)
    (logVRoom : logV+patches.length ≤ workCap)
    (packedDRoom : packedD+16 ≤ workCap) (packedPositive : 0 < packedV)
    (packedVRoom : packedV+payloadWords rows ≤ workCap) (word : workCap < 2^bits) :
    let answer := overlayQueryWord s.data rows patches packedV (reg s (queryReg addr)).val
    ∃ t steps, steps ≤ 10*patches.length+112 ∧
      run (loadBlock wide dst addr).code input steps (Phase.initial s) = some ⟨t,steps⟩ ∧
      t.data = s.data ∧
      (∀ r : Fin 16, reg t (queryReg r) = if r = dst then answer else reg s (queryReg r)) ∧
      (∀ r : Fin 37, 32 ≤ r.val → reg t r = reg s r) := by
  intro answer
  obtain ⟨a,setup,memA,regA⟩ := run_transferPhase input s (readArgs wide addr)
  have prepared (r : Fin 16) : reg (workerState a) r =
      (readArgs wide addr).foldl Transfer.eval (fun r => reg s r) (workerReg r) := by
    rw [workerState_reg]
    exact congrFun regA (workerReg r)
  have ready :
      (reg (workerState a) (0 : Fin 16)).val = (reg s (queryReg addr)).val ∧
      (reg (workerState a) (1 : Fin 16)).val = logD ∧
      (reg (workerState a) (2 : Fin 16)).val = logD+2*patches.length ∧
      (reg (workerState a) (3 : Fin 16)).val = logV ∧
      (reg (workerState a) (4 : Fin 16)).val = 1 ∧
      (reg (workerState a) (9 : Fin 16)).val = 2 ∧
      (reg (workerState a) (10 : Fin 16)).val = packedD ∧
      (reg (workerState a) (11 : Fin 16)).val = packedV ∧
      (reg (workerState a) (12 : Fin 16)).val = 0 := by
    simp only [prepared]
    simpa [readArgs,Transfer.eval,logTable,logEnd,logValues,packedTable,packedValues,
      show workerReg 0 = 16 by rfl, show workerReg 1 = 17 by rfl, show workerReg 2 = 18 by rfl,
      show workerReg 3 = 19 by rfl, show workerReg 4 = 20 by rfl, show workerReg 9 = 25 by rfl,
      show workerReg 10 = 26 by rfl, show workerReg 11 = 27 by rfl, show workerReg 12 = 28 by rfl] using
      (⟨rfl,logDAt,logEndAt,logVAt,rfl,rfl,packedDAt,packedVAt,rfl⟩ :
        (reg s (queryReg addr)).val = (reg s (queryReg addr)).val ∧
        (reg s logTable).val = logD ∧ (reg s logEnd).val = logD+2*patches.length ∧
        (reg s logValues).val = logV ∧ 1 = 1 ∧ 2 = 2 ∧
        (reg s packedTable).val = packedD ∧ (reg s packedValues).val = packedV ∧ 0 = 0)
  obtain ⟨query,logD',end',logV',one,two,packedD',packedV',zero⟩ := ready
  have dataKernel : (workerState a).data = s.data := memA
  obtain ⟨v,k,bounded,read,value,memV⟩ :=
    run_readQueryOverlay wide (workerInput input) (workerState a) rows count patches query
      logD' end' logV' one two packedD' packedV' zero
      (by rwa [dataKernel]) (by rwa [dataKernel])
      logDRoom logPositive logVRoom packedDRoom packedPositive packedVRoom word
  obtain ⟨b,worker,memB,result,keepB⟩ := run_embedWorker input a (readQueryOverlay wide) read
  have answerB : reg b (workerReg 8) = answer := by
    exact (result 8).trans (value.trans (congrArg
      (fun bytes => overlayQueryWord bytes rows patches packedV (reg s (queryReg addr)).val) dataKernel))
  have publicB (r : Fin 37) (away : r.val < 16 ∨ 32 ≤ r.val) : reg b r = reg s r := by
    rw [keepB r away, congrFun regA r]
    exact transfer_keep (fun op mem => by
      obtain ⟨w,eq⟩ := readArgs_only_worker wide addr mem
      rw [eq]
      exact worker_away away w)
  obtain ⟨c,finish,memC,regsC⟩ := run_transferPhase input b (readExit (bits := bits) dst)
  obtain ⟨u,_,regsU,dataU,second,_,_⟩ :=
    run_linked_pair (embedWorker (readQueryOverlay wide)) (transferPhase (hi := hi) (hw := hw)
      (readExit (bits := bits) dst)).code (by exact of_decide_eq_true rfl) worker finish
  obtain ⟨t,_,regsT,dataT,ran,_,_⟩ :=
    run_linked_pair (transferPhase (readArgs wide addr))
      ((embedWorker (readQueryOverlay wide)).link (transferPhase (readExit (bits := bits) dst))).code
      (Nat.zero_lt_of_lt ((embedWorker (readQueryOverlay wide)).link
        (transferPhase (readExit (bits := bits) dst))).haltFits) setup second
  refine ⟨t,10+(k+2),by omega,ran,dataT.trans (dataU.trans (memC.trans (memB.trans (memV.trans dataKernel)))),?_,?_⟩
  · intro r
    rw [regs_eq regsT,regs_eq regsU,congrFun regsC]
    change (if queryReg r = queryReg dst then reg b (workerReg 8) else reg b (queryReg r)) = _
    by_cases eq : r = dst
    · subst r
      simp [answerB]
    · rw [ite_eq_right (fun same => eq (queryReg_injective same)),ite_eq_right eq]
      exact publicB _ (.inl r.isLt)
  · intro r high
    rw [regs_eq regsT,regs_eq regsU,congrFun regsC]
    change (if r = queryReg dst then reg b (workerReg 8) else reg b r) = _
    rw [ite_eq_right]
    · exact publicB r (.inr high)
    · intro same
      have h : r.val = dst.val := congrArg Fin.val same
      have := dst.isLt
      omega


private theorem writeArgs_only_worker (a v : Fin 16)
    {op : Transfer bits} (mem : op ∈ writeArgs (bits := bits) a v) : ∃ r, op.dst = workerReg r := by
  simp only [writeArgs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨_,rfl⟩

set_option maxHeartbeats 1200000 in
/-- The complete store block updates the logical view and the two log cursors.
The original query registers and the remaining configuration are preserved. -/
theorem run_storeBlock (wide : 16 < 2^bits) (input : Input Outer) (s : State Outer)
    (addr value : Fin 16) (rows : List Span) (patches : List (QueryPatch bits)) (logical : Array (Word bits))
    {table base packedD packedV : Nat}
    (tableAt : (reg s logTable).val = table) (baseAt : (reg s logValues).val = base)
    (log : QueryLogAt s.data table base patches) (packed : Descriptors s.data packedD rows)
    (view : QueryMemoryView logical s.data rows patches packedV)
    (addressFit : (reg s (queryReg addr)).val < logical.size)
    (tableStart : 2 ≤ table) (baseStart : 1 ≤ base)
    (separate : table+2*patches.length ≤ base-1)
    (packedBefore : packedV+payloadWords rows ≤ table-2) (descBefore : packedD+2*rows.length ≤ packedV)
    (space : base+patches.length ≤ workCap) (word : workCap < 2^bits) :
    let patch : QueryPatch bits := ⟨reg s (queryReg addr),reg s (queryReg value)⟩
    ∃ t, run (storeBlock wide addr value).code input 17 (Phase.initial s) = some ⟨t,17⟩ ∧
      (reg t logTable).val = table-2 ∧ (reg t logValues).val = base-1 ∧
      (∀ r : Fin 37, r.val < 16 ∨ r = logEnd ∨ 35 ≤ r.val → reg t r = reg s r) ∧
      QueryLogAt t.data (table-2) (base-1) (patch::patches) ∧ Descriptors t.data packedD rows ∧
      QueryMemoryView (logical.set patch.address.val patch.value addressFit) t.data rows (patch::patches) packedV ∧
      (∀ j, j ≠ table-2 → j ≠ table-1 → j ≠ base-1 → t.data[j]? = s.data[j]?) := by
  intro patch
  let ops := writeArgs (bits := bits) addr value
  obtain ⟨a,setup,memA,regA⟩ := run_transferPhase input s ops
  have prepared (r : Fin 16) : reg (workerState a) r =
      ops.foldl Transfer.eval (fun r => reg s r) (workerReg r) := by
    rw [workerState_reg]
    exact congrFun regA (workerReg r)
  have addrA : reg (workerState a) (0 : Fin 16) = reg s (queryReg addr) := by
    rw [prepared]
    simp [ops,writeArgs,Transfer.eval,show workerReg 0 = 16 by rfl,show workerReg 1 = 17 by rfl,
      show workerReg 3 = 19 by rfl,show workerReg 10 = 26 by rfl]
  have valueA : reg (workerState a) (10 : Fin 16) = reg s (queryReg value) := by
    rw [prepared]
    have ne0 : queryReg value ≠ workerReg 0 := worker_away (.inl value.isLt) 0
    have ne1 : queryReg value ≠ workerReg 1 := worker_away (.inl value.isLt) 1
    have ne3 : queryReg value ≠ workerReg 3 := worker_away (.inl value.isLt) 3
    simp [ops,writeArgs,Transfer.eval,logTable,logValues,
      show workerReg 0 = 16 by rfl,show workerReg 1 = 17 by rfl,
      show workerReg 3 = 19 by rfl,show workerReg 10 = 26 by rfl,
      show queryReg value ≠ 16 from ne0,
      show queryReg value ≠ 17 from ne1,show queryReg value ≠ 19 from ne3]
  have cursors : (RamQuotientSeed.image (workerState a)).reg 1 = table ∧
      (RamQuotientSeed.image (workerState a)).reg 3 = base := by
    change (reg (workerState a) (1 : Fin 16)).val = table ∧ (reg (workerState a) (3 : Fin 16)).val = base
    simp only [prepared]
    simpa [ops,writeArgs,Transfer.eval,logTable,logValues,show workerReg 0 = 16 by rfl,show workerReg 1 = 17 by rfl,
      show workerReg 3 = 19 by rfl,show workerReg 10 = 26 by rfl] using And.intro tableAt baseAt
  have memKernel : (workerState a).data = s.data := memA
  have addrFitA : (reg (workerState a) (0 : Fin 16)).val < logical.size := by
    rw [addrA]
    exact addressFit
  let narrow := Nat.lt_trans (by decide : 2 < 16) wide
  obtain ⟨v,write,tableV,baseV,_,logV,packedAfter,viewV,frameV⟩ :=
    run_storeQueryMemory narrow (workerInput input) (workerState a) rows patches logical
      cursors.1 cursors.2 (by rwa [memKernel]) (by rwa [memKernel]) (by rwa [memKernel])
      addrFitA tableStart baseStart separate packedBefore descBefore space word
  obtain ⟨b,worker,memB,result,keepB⟩ := run_embedWorker input a (pushQueryPatch narrow) write
  have resultTable : (reg b (workerReg 1)).val = table-2 :=
    (congrArg Fin.val (result 1)).trans tableV
  have resultBase : (reg b (workerReg 3)).val = base-1 :=
    (congrArg Fin.val (result 3)).trans baseV
  have publicB (r : Fin 37) (away : r.val < 16 ∨ 32 ≤ r.val) : reg b r = reg s r := by
    rw [keepB r away, congrFun regA r]
    exact transfer_keep (fun op mem => by
      obtain ⟨w,eq⟩ := writeArgs_only_worker addr value mem
      rw [eq]
      exact worker_away away w)
  obtain ⟨c,finished,memC,regsC⟩ := run_transferPhase input b (writeExit (bits := bits))
  obtain ⟨u,_,regsU,dataU,second,_,_⟩ :=
    run_linked_pair (embedWorker (pushQueryPatch narrow)) (transferPhase (hi := hi) (hw := hw)
      (writeExit (bits := bits))).code (by exact of_decide_eq_true rfl) worker finished
  obtain ⟨t,_,regsT,dataT,ran,_,_⟩ :=
    run_linked_pair (transferPhase ops)
      ((embedWorker (pushQueryPatch narrow)).link (transferPhase (writeExit (bits := bits)))).code
      (Nat.zero_lt_of_lt ((embedWorker (pushQueryPatch narrow)).link
        (transferPhase (writeExit (bits := bits)))).haltFits) setup second
  have stored := dataT.trans (dataU.trans (memC.trans memB))
  refine ⟨t,ran,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [regs_eq regsT,regs_eq regsU,congrFun regsC]
    exact resultTable
  · rw [regs_eq regsT,regs_eq regsU,congrFun regsC]
    exact resultBase
  · intro r protectedReg
    rw [regs_eq regsT,regs_eq regsU,congrFun regsC]
    have numeric : r.val < 16 ∨ r.val = 33 ∨ 35 ≤ r.val := by
      rcases protectedReg with small | endEq | high
      · exact .inl small
      · exact .inr (.inl (congrArg Fin.val endEq))
      · exact .inr (.inr high)
    have neTable : r ≠ logTable := by
      intro eq
      have v : r.val = 32 := congrArg Fin.val eq
      omega
    have neBase : r ≠ logValues := by
      intro eq
      have v : r.val = 34 := congrArg Fin.val eq
      omega
    rw [transfer_keep (ops := writeExit (bits := bits))]
    · exact publicB r (by omega)
    · intro op member
      simp only [writeExit,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact neTable
      · exact neBase
  · rw [stored]
    have eq : (⟨reg (workerState a) (0 : Fin 16),reg (workerState a) (10 : Fin 16)⟩ : QueryPatch bits) = patch :=
      by rw [addrA,valueA]
    rw [← eq]
    exact logV
  · rw [stored]
    exact packedAfter
  · rw [stored]
    have transport (q : QueryPatch bits) (eq : q = patch) (fit : q.address.val < logical.size)
        (model : QueryMemoryView (logical.set q.address.val q.value fit) v.data rows (q::patches) packedV) :
        QueryMemoryView (logical.set patch.address.val patch.value addressFit) v.data rows
          (patch::patches) packedV := by
      subst q
      exact model
    let q : QueryPatch bits := ⟨reg (workerState a) (0 : Fin 16),reg (workerState a) (10 : Fin 16)⟩
    have same : q = patch := by
      change QueryPatch.mk (reg (workerState a) (0 : Fin 16)) (reg (workerState a) (10 : Fin 16)) = _
      rw [addrA,valueA]
    exact transport q same addrFitA viewV
  · rw [stored, ← memKernel]
    exact frameV

/-- Reserve the larger of the two memory instruction blocks at each logical
PC. The widths depend only on the fixed worker programs. -/
def stride (wide : 16 < 2^bits) : Nat :=
  max ((loadBlock (hi := hi) (hw := hw) wide 0 0).code.size)
      ((storeBlock (hi := hi) (hw := hw) wide 0 0).code.size)

private theorem load_size (wide : 16 < 2^bits) (d a : Fin 16) :
    (loadBlock (hi := hi) (hw := hw) wide d a).code.size =
      (loadBlock (hi := hi) (hw := hw) wide 0 0).code.size := by
  simp [loadBlock,Phase.link,join,transferPhase,Phase.ofLast,readArgs,readExit]

private theorem store_size (wide : 16 < 2^bits) (a v : Fin 16) :
    (storeBlock (hi := hi) (hw := hw) wide a v).code.size =
      (storeBlock (hi := hi) (hw := hw) wide 0 0).code.size := by
  simp [storeBlock,Phase.link,join,transferPhase,Phase.ofLast,writeArgs,writeExit]

theorem stride_positive (wide : 16 < 2^bits) : 0 < stride (hi := hi) (hw := hw) wide :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le
    (loadBlock (hi := hi) (hw := hw) wide 0 0).haltFits (Nat.le_max_left _ _))

private def returnInstr (start next : Nat) : Instr bits 37 → Instr bits 37
  | .halt => .goto next
  | op => relocateInstr start op

private def returned (code : Array (Instr bits 37)) (start next : Nat) : List (Instr bits 37) :=
  code.toList.map (returnInstr start next)

private def block (wide : 16 < 2^bits) (pc : Nat) (op : Instr bits 16) :
    List (Instr bits 37) :=
  let k := stride (hi := hi) (hw := hw) wide
  let next := k*(pc+1)
  match op with
  | .loadData d a => returned (loadBlock (hi := hi) (hw := hw) wide d a).code (k*pc) next
  | .storeData a v => returned (storeBlock (hi := hi) (hw := hw) wide a v).code (k*pc) next
  | .branchLt a b yes no => [.branchLt (queryReg a) (queryReg b) (k*yes) (k*no)]
  | .goto dest => [.goto (k*dest)]
  | .halt => [.halt]
  | op => [embedInstr (L := Kernel) (A := Outer) queryReg op,.goto next]

theorem stride_two (wide : 16 < 2^bits) : 2 ≤ stride (hi := hi) (hw := hw) wide := by
  have h : 2 ≤ (loadBlock (hi := hi) (hw := hw) wide 0 0).code.size := by
    simp [loadBlock,Phase.link,join,transferPhase,Phase.ofLast,readArgs] <;> omega
  exact Nat.le_trans h (Nat.le_max_left _ _)

theorem block_fits (wide : 16 < 2^bits) (pc : Nat) (op : Instr bits 16) :
    (block (hi := hi) (hw := hw) wide pc op).length ≤ stride (hi := hi) (hw := hw) wide := by
  cases op <;> simp [block,returned]
  all_goals first
    | exact stride_two wide
    | exact Nat.le_trans (by decide : 1 ≤ 2) (stride_two wide)
    | rw [load_size]; exact Nat.le_max_left _ _
    | rw [store_size]; exact Nat.le_max_right _ _

private def instructionAt (wide : 16 < 2^bits) (source : Array (Instr bits 16)) (p : Nat) :
    Instr bits 37 :=
  let k := stride (hi := hi) (hw := hw) wide
  if h : p < k*source.size then
    let logical := p/k
    have within : logical < source.size := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using h)
    ((block (hi := hi) (hw := hw) wide logical source[logical])[p%k]?).getD .halt
  else .halt

/-- Lower absolute logical branch targets to the corresponding slot. Work
memory instructions run the fixed access workers and return to the next slot. -/
def compile (wide : 16 < 2^bits) (source : Array (Instr bits 16)) : Program Outer :=
  Array.ofFn fun p : Fin (stride (hi := hi) (hw := hw) wide*source.size+1) =>
    instructionAt (hi := hi) (hw := hw) wide source p.val

@[simp] theorem compile_size (wide : 16 < 2^bits) (source : Array (Instr bits 16)) :
    (compile (hi := hi) (hw := hw) wide source).size = stride (hi := hi) (hw := hw) wide*source.size+1 := by
  simp [compile]

theorem fetch_compile (wide : 16 < 2^bits) (source : Array (Instr bits 16))
    {pc off : Nat} {op : Instr bits 16} {out : Instr bits 37}
    (atPC : source[pc]? = some op)
    (inside : (block (hi := hi) (hw := hw) wide pc op)[off]? = some out) :
    (compile (hi := hi) (hw := hw) wide source)[stride (hi := hi) (hw := hw) wide*pc+off]? = some out := by
  let k := stride (hi := hi) (hw := hw) wide
  have positive : 0 < k := stride_positive (hi := hi) (hw := hw) wide
  have fits := (List.getElem?_eq_some_iff.mp inside).1
  have limit := block_fits (hi := hi) (hw := hw) wide pc op
  have small : off < k := by omega
  have pcFit := (Array.getElem?_eq_some_iff.mp atPC).1
  have body : k*pc+off < k*source.size := by
    have next : k*(pc+1) ≤ k*source.size := Nat.mul_le_mul_left k (by omega)
    rw [Nat.mul_succ] at next
    omega
  have valid : k*pc+off < (compile (hi := hi) (hw := hw) wide source).size := by
    rw [compile_size]
    change k*pc+off < k*source.size+1
    omega
  have quotient : (k*pc+off)/k = pc := by
    rw [Nat.mul_add_div positive]
    simp [Nat.div_eq_of_lt small]
  have remainder : (k*pc+off)%k = off := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt small
  let code := Array.ofFn fun p : Fin (k*source.size+1) =>
    instructionAt (hi := hi) (hw := hw) wide source p.val
  change code[k*pc+off]? = _
  have insideCode : k*pc+off < code.size := by
    change k*pc+off < (Array.ofFn _).size
    rw [Array.size_ofFn]
    omega
  rw [Array.getElem?_eq_getElem insideCode]
  change some ((Array.ofFn _)[k*pc+off]'insideCode) = _
  rw [Array.getElem_ofFn]
  change some (instructionAt (hi := hi) (hw := hw) wide source (k*pc+off)) = _
  unfold instructionAt
  change some (if h : k*pc+off < k*source.size then _ else Instr.halt) = _
  rw [dite_eq_left body]
  have iFit : (k*pc+off)/k < source.size := by rwa [quotient]
  change some (((block (hi := hi) (hw := hw) wide ((k*pc+off)/k)
    (source[(k*pc+off)/k]'iFit))[(k*pc+off)%k]?).getD Instr.halt) = _
  rw [Array.getElem?_eq_getElem pcFit] at atPC
  have same := Option.some.inj atPC
  simp only [quotient,remainder,same,inside,Option.getD_some]


def registerInstruction : Instr bits 16 → Bool
  | .loadData .. | .storeData .. | .branchLt .. | .goto .. | .halt => false
  | _ => true

theorem fetch_registerSlot (wide : 16 < 2^bits) (source : Array (Instr bits 16))
    {pc : Nat} {op : Instr bits 16} (atPC : source[pc]? = some op)
    (regular : registerInstruction op = true) :
    let k := stride (hi := hi) (hw := hw) wide
    let code := compile (hi := hi) (hw := hw) wide source
    code[k*pc]? = some (embedInstr (L := Kernel) (A := Outer) queryReg op) ∧
    code[k*pc+1]? = some (.goto (k*(pc+1))) := by
  intro k code
  constructor
  · rw [← Nat.add_zero (k*pc)]
    apply fetch_compile wide source atPC
    cases op <;> first | rfl | cases regular
  · apply fetch_compile wide source atPC
    cases op <;> first | rfl | cases regular

theorem fetch_branchSlot (wide : 16 < 2^bits) (source : Array (Instr bits 16))
    {pc yes no : Nat} {a b : Fin 16} (atPC : source[pc]? = some (.branchLt a b yes no)) :
    let k := stride (hi := hi) (hw := hw) wide
    (compile (hi := hi) (hw := hw) wide source)[k*pc]? =
      some (.branchLt (queryReg a) (queryReg b) (k*yes) (k*no)) := by
  intro k
  rw [← Nat.add_zero (k*pc)]
  exact fetch_compile wide source atPC rfl

theorem fetch_jumpSlot (wide : 16 < 2^bits) (source : Array (Instr bits 16))
    {pc dest : Nat} (atPC : source[pc]? = some (.goto dest)) :
    let k := stride (hi := hi) (hw := hw) wide
    (compile (hi := hi) (hw := hw) wide source)[k*pc]? = some (.goto (k*dest)) := by
  intro k
  rw [← Nat.add_zero (k*pc)]
  exact fetch_compile wide source atPC rfl

theorem fetch_haltSlot (wide : 16 < 2^bits) (source : Array (Instr bits 16))
    {pc : Nat} (atPC : source[pc]? = some .halt) :
    let k := stride (hi := hi) (hw := hw) wide
    (compile (hi := hi) (hw := hw) wide source)[k*pc]? = some .halt := by
  intro k
  rw [← Nat.add_zero (k*pc)]
  exact fetch_compile wide source atPC rfl

private theorem fetch_returned (wide : 16 < 2^bits) (source : Array (Instr bits 16)) (pc : Nat)
    (phase : Phase Outer) (op : Instr bits 16)
    (sourceAt : source[pc]? = some op)
    (shape : block (hi := hi) (hw := hw) wide pc op =
      returned phase.code (stride (hi := hi) (hw := hw) wide*pc)
        (stride (hi := hi) (hw := hw) wide*(pc+1)))
    {i : Nat} {instr : Instr bits 37} (phaseAt : phase.code[i]? = some instr) :
    let k := stride (hi := hi) (hw := hw) wide
    (compile (hi := hi) (hw := hw) wide source)[k*pc+i]? = some (returnInstr (k*pc) (k*(pc+1)) instr) := by
  intro k
  apply fetch_compile wide source sourceAt
  rw [shape]
  simp [returned,Array.getElem?_toList,phaseAt,k]

/-- A successful memory worker run in a compiled slot returns to the
next logical instruction with exactly the worker's register and data effects. -/
theorem run_compiled_memory_slot (wide : 16 < 2^bits) (source : Array (Instr bits 16))
    (input : Input Outer) (pc : Nat) (op : Instr bits 16) (phase : Phase Outer)
    (atPC : source[pc]? = some op)
    (shape : block (hi := hi) (hw := hw) wide pc op =
      returned phase.code (stride (hi := hi) (hw := hw) wide*pc)
        (stride (hi := hi) (hw := hw) wide*(pc+1)))
    {s t : State Outer} {steps : Nat}
    (workerRun : run phase.code input steps (Phase.initial s) = some ⟨t,steps⟩) :
    let k := stride (hi := hi) (hw := hw) wide
    Steps (compile (hi := hi) (hw := hw) wide source) input steps {s with pc := k*pc} {t with pc := k*(pc+1)} := by
  intro k
  have fits := (Array.getElem?_eq_some_iff.mp atPC).1
  have next : k*(pc+1) < (compile (hi := hi) (hw := hw) wide source).size := by
    rw [compile_size]
    have h := Nat.mul_le_mul_left k (show pc+1 ≤ source.size by omega)
    change k*(pc+1) < k*source.size+1
    omega
  have initial : relocateStatePC (k*pc) (Phase.initial s) = {s with pc := k*pc} := by
    simp [relocateStatePC,Phase.initial]
  rw [← initial]
  apply linked_return_of_run_multi (ret := fun _ => k*(pc+1)) workerRun
  · intro i instr found nonhalt
    have placed := fetch_returned wide source pc phase op atPC shape found
    cases instr <;> first | exact (nonhalt rfl).elim | exact placed
  · intro i found
    exact ⟨fetch_returned wide source pc phase op atPC shape found,next⟩

theorem run_compiled_load (wide : 16 < 2^bits) (source : Array (Instr bits 16))
    (input : Input Outer) {pc : Nat} (dst addr : Fin 16)
    (atPC : source[pc]? = some (.loadData dst addr))
    {s t : State Outer} {steps : Nat}
    (ran : run (loadBlock wide dst addr).code input steps (Phase.initial s) = some ⟨t,steps⟩) :
    let k := stride (hi := hi) (hw := hw) wide
    Steps (compile (hi := hi) (hw := hw) wide source) input steps {s with pc := k*pc} {t with pc := k*(pc+1)} :=
  run_compiled_memory_slot wide source input pc (.loadData dst addr) (loadBlock wide dst addr) atPC rfl ran

theorem run_compiled_store (wide : 16 < 2^bits) (source : Array (Instr bits 16))
    (input : Input Outer) {pc : Nat} (addr value : Fin 16)
    (atPC : source[pc]? = some (.storeData addr value))
    {s t : State Outer} {steps : Nat}
    (ran : run (storeBlock wide addr value).code input steps (Phase.initial s) = some ⟨t,steps⟩) :
    let k := stride (hi := hi) (hw := hw) wide
    Steps (compile (hi := hi) (hw := hw) wide source) input steps {s with pc := k*pc} {t with pc := k*(pc+1)} :=
  run_compiled_memory_slot wide source input pc (.storeData addr value) (storeBlock wide addr value) atPC rfl ran

end PaperB.StaticLookup.RamOwnerRetention.QueryCompile
