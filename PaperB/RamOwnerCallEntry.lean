module

public import PaperB.RamOwnerReturn

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace PaperB.StaticLookup.RamOwnerCallEntry

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamDagReach (step_imm_at step_storeData_at reg_eq_of_regs_eq)
open RamDataSliceAdapter (liftReg liftReg_ne_scratch scratchReg SliceConfig SliceSim)
open RamProgram.ExitSummaryBuild (Placed_append_left Placed_append_right)
open RamLadder (atCell)

variable {bits outerIn outerCap : Nat}
variable {oi : outerIn ≤ 2^bits} {ow : outerCap ≤ 2^bits}
private abbrev callerLayout (oi : outerIn ≤ 2^bits) (ow : outerCap ≤ 2^bits) : Layout bits :=
  ⟨17,outerIn,outerCap,oi,ow⟩
local notation "Outer" => callerLayout oi ow

private def writeOps (x : Word bits × Fin 16) : List (Instr bits 17) :=
  [.imm scratchReg x.1, .storeData scratchReg (liftReg x.2)]

private def readOps (x : Fin 16 × Word bits) : List (Instr bits 17) :=
  [.imm scratchReg x.2, .loadData (liftReg x.1) scratchReg]

private theorem writeWord {code : Program Outer} (input : Input Outer)
    {s : State Outer} {entry : Nat}
    (x : Word bits × Fin 16) (placed : Placed code entry (writeOps x))
    (pc : s.pc = entry) (exit : entry+2 < code.size) (fit : x.1.val < outerCap) :
    ∃ t, Steps code input 2 s t ∧ t.pc = entry+2 ∧
      (∀ i : Fin 16, reg t (liftReg i) = reg s (liftReg i)) ∧
      (∀ j, t.data[j]? = if x.1.val = j then some (reg s (liftReg x.2)) else s.data[j]?) := by
  have first : code[s.pc]? = some (.imm scratchReg x.1) := pc.symm ▸ placed 0 _ rfl
  obtain ⟨u,head,mid,addr,saved,mem⟩ := step_imm_at (input := input) first (by omega)
  have second : code[u.pc]? = some (.storeData scratchReg (liftReg x.2)) := by
    rw [mid,pc]
    exact placed 1 _ rfl
  have inside : (reg u scratchReg).val < u.data.size := by
    rw [addr,u.data_size]
    exact fit
  obtain ⟨t,tail,endPC,regs,out⟩ := step_storeData_at (input := input) second (by omega) inside
  refine ⟨t,Steps.cons head (Steps.cons tail (Steps.zero _)),by omega,?_,?_⟩
  · intro i
    exact (reg_eq_of_regs_eq regs _).trans (saved _ (liftReg_ne_scratch i))
  · intro j
    rw [out,Array.getElem?_set,addr,mem,saved _ (liftReg_ne_scratch x.2)]

private theorem readWord {code : Program Outer} (input : Input Outer)
    {s : State Outer} {entry : Nat} {word : Word bits}
    (x : Fin 16 × Word bits) (placed : Placed code entry (readOps x))
    (pc : s.pc = entry) (exit : entry+2 < code.size) (stored : s.data[x.2.val]? = some word) :
    ∃ t, Steps code input 2 s t ∧ t.pc = entry+2 ∧ t.data = s.data ∧
      reg t (liftReg x.1) = word ∧
      ∀ i : Fin 16, i ≠ x.1 → reg t (liftReg i) = reg s (liftReg i) := by
  have first : code[s.pc]? = some (.imm scratchReg x.2) := pc.symm ▸ placed 0 _ rfl
  obtain ⟨u,head,mid,addr,saved,mem⟩ := step_imm_at (input := input) first (by omega)
  have second : code[u.pc]? = some (.loadData (liftReg x.1) scratchReg) := by
    rw [mid,pc]
    exact placed 1 _ rfl
  have fetch : u.data[(reg u scratchReg).val]? = some word := by rwa [addr,mem]
  obtain ⟨t,tail,endPC,value,regs,out⟩ := step_loadData_at (input := input) second fetch (by omega)
  refine ⟨t,Steps.cons head (Steps.cons tail (Steps.zero _)),by omega,out.trans mem,value,?_⟩
  intro i ne
  exact (regs _ (fun e => ne (RamDataSliceAdapter.liftReg_inj e))).trans
    (saved _ (liftReg_ne_scratch i))

private theorem writes {code : Program Outer} (input : Input Outer)
    (spec : List (Word bits × Fin 16)) {s : State Outer} {entry : Nat}
    (placed : Placed code entry (spec.flatMap writeOps))
    (pc : s.pc = entry) (exit : entry+2*spec.length < code.size)
    (fits : ∀ x ∈ spec, x.1.val < outerCap)
    (distinct : (spec.map (fun x => x.1.val)).Nodup) :
    ∃ t, Steps code input (2*spec.length) s t ∧ t.pc = entry+2*spec.length ∧
      (∀ i : Fin 16, reg t (liftReg i) = reg s (liftReg i)) ∧
      (∀ x ∈ spec, t.data[x.1.val]? = some (reg s (liftReg x.2))) ∧
      (∀ j, j ∉ spec.map (fun x => x.1.val) → t.data[j]? = s.data[j]?) := by
  induction spec generalizing s entry with
  | nil =>
    exact ⟨s,Steps.zero _,by simpa using pc,fun _ => rfl,by simp,fun _ _ => rfl⟩
  | cons x rest ih =>
    change Placed code entry (writeOps x ++ rest.flatMap writeOps) at placed
    have exit' : entry+2+2*rest.length < code.size := by
      simp only [List.length_cons] at exit
      omega
    obtain ⟨u,first,mid,keep,cell⟩ :=
      writeWord input x (Placed_append_left placed) pc (by omega) (fits x (by simp))
    obtain ⟨last,second,lastPC,regs,values,frame⟩ :=
      ih (Placed_append_right placed) mid exit' (fun p h => fits p (by simp [h])) (List.nodup_cons.mp distinct).2
    have diff : x.1.val ∉ rest.map (fun p => p.1.val) := (List.nodup_cons.mp distinct).1
    have count : 2*(x::rest).length = 2+2*rest.length := by simp only [List.length_cons]; omega
    change _ = entry+2+2*rest.length at lastPC
    refine ⟨last,by rw [count]; exact first.append second,by rw [count]; omega,
      fun i => (regs i).trans (keep i),?_,?_⟩
    · intro p h
      rcases List.mem_cons.mp h with rfl | remain
      · rw [frame _ diff,cell,ite_eq_left rfl]
      · rw [values p remain,keep]
    · intro j outside
      have later : j ∉ rest.map (fun p => p.1.val) := fun h => outside (by simp [h])
      have first : x.1.val ≠ j := fun h => outside (by simp [h])
      rw [frame j later,cell,ite_eq_right first]

private theorem reads {code : Program Outer} (input : Input Outer)
    (spec : List (Fin 16 × Word bits)) {s : State Outer} {entry : Nat}
    (placed : Placed code entry (spec.flatMap readOps))
    (pc : s.pc = entry) (exit : entry+2*spec.length < code.size)
    (present : ∀ x ∈ spec, ∃ word : Word bits, s.data[x.2.val]? = some word)
    (distinct : (spec.map Prod.fst).Nodup) :
    ∃ t, Steps code input (2*spec.length) s t ∧ t.pc = entry+2*spec.length ∧ t.data = s.data ∧
      (∀ x ∈ spec, some (reg t (liftReg x.1)) = s.data[x.2.val]?) ∧
      (∀ i : Fin 16, i ∉ spec.map Prod.fst → reg t (liftReg i) = reg s (liftReg i)) := by
  induction spec generalizing s entry with
  | nil =>
    exact ⟨s,Steps.zero _,by simpa using pc,rfl,by simp,fun _ _ => rfl⟩
  | cons x rest ih =>
    change Placed code entry (readOps x ++ rest.flatMap readOps) at placed
    have exit' : entry+2+2*rest.length < code.size := by
      simp only [List.length_cons] at exit
      omega
    obtain ⟨word,stored⟩ := present x (by simp)
    obtain ⟨u,first,mid,data,value,keep⟩ :=
      readWord input x (Placed_append_left placed) pc (by omega) stored
    have remains (q : Fin 16 × Word bits) (member : q ∈ rest) : ∃ w, u.data[q.2.val]? = some w := by
      rw [data]
      exact present q (by simp [member])
    obtain ⟨t,second,lastPC,newData,values,frame⟩ :=
      ih (Placed_append_right placed) mid exit' remains (List.nodup_cons.mp distinct).2
    have diff : x.1 ∉ rest.map Prod.fst := (List.nodup_cons.mp distinct).1
    have count : 2*(x::rest).length = 2+2*rest.length := by simp only [List.length_cons]; omega
    change _ = entry+2+2*rest.length at lastPC
    refine ⟨t,by rw [count]; exact first.append second,by rw [count]; omega,newData.trans data,?_,?_⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl | later
      · rw [frame _ diff,value,stored]
      · rw [values q later,data]
    · intro i outside
      have later : i ∉ rest.map Prod.fst := fun h => outside (by simp [h])
      have first : i ≠ x.1 := fun h => outside (by simp [h])
      exact (frame i later).trans (keep i first)

/-- Fixed caller addresses. The metadata row sits above both pointer
cells and outside the owner's temporary slice. -/
structure Slots (bits cap : Nat) where
  inputPin : Word bits
  workPin : Word bits
  args : Nat
  pins : inputPin.val < workPin.val
  before : workPin.val < args
  fits : args+11 ≤ cap

theorem Slots.argFits (slots : Slots bits outerCap) (word : outerCap ≤ 2^bits) :
    slots.args+7 ≤ 2^bits :=
  Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (by decide : 7 ≤ 11) _) slots.fits) word

private def Slots.cell (slots : Slots bits outerCap) (i : Fin 11) : Word bits :=
  ⟨slots.args+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _)
    (Nat.le_trans slots.fits ow)⟩

/-- The dimensions and local coordinates supplied by the forest and
exit-bank producers. The worker reads these from the saved caller row. -/
structure Metadata where
  vertices : Nat
  arcs : Nat
  nodes : Nat
  floor : Nat
  bases : Nat
  maps : Nat
  top : Nat

structure MetadataAt (mem : Array (Word bits)) (args : Nat) (m : Metadata) : Prop where
  vertices : atCell mem (args+1) m.vertices
  arcs : atCell mem (args+3) m.arcs
  nodes : atCell mem (args+4) m.nodes
  floor : atCell mem (args+5) m.floor
  bases : atCell mem (args+6) m.bases
  maps : atCell mem (args+7) m.maps
  top : atCell mem (args+8) m.top

private def stores (slots : Slots bits outerCap) : List (Word bits × Fin 16) :=
  [(slots.inputPin,13), (slots.workPin,4), (slots.cell (ow := ow) 0,6),
    (slots.cell (ow := ow) 2,5), (slots.cell (ow := ow) 9,7), (slots.cell (ow := ow) 10,9)]

private def loads (slots : Slots bits outerCap) : List (Fin 16 × Word bits) :=
  [(0,slots.cell (ow := ow) 4), (1,slots.cell (ow := ow) 5), (2,slots.cell (ow := ow) 7),
    (3,slots.cell (ow := ow) 6), (4,slots.cell (ow := ow) 8)]

/-- Store the allocated addresses and loop state, then load the five
constructor operands. The two groups are straight-line RAM code. -/
def setup (slots : Slots bits outerCap) : List (Instr bits 17) :=
  (stores (ow := ow) slots).flatMap writeOps ++ (loads (ow := ow) slots).flatMap readOps

structure Prepared (slots : Slots bits outerCap) (m : Metadata) (s : State Outer)
    (inBase workBase table dst next owner : Nat) : Prop where
  input : atCell s.data slots.inputPin.val inBase
  work : atCell s.data slots.workPin.val workBase
  args : ∀ i : Fin 7, ∃ w : Word bits, s.data[slots.args+i.val]? = some w ∧
    w.val = RamOwnerBuildRetain.argsValue table dst m.vertices m.arcs m.nodes m.floor m.bases i
  cursor : atCell s.data (slots.args+9) next
  owner : atCell s.data (slots.args+10) owner
  nodes : (reg s 0).val = m.nodes
  floor : (reg s 1).val = m.floor
  maps : (reg s 2).val = m.maps
  bases : (reg s 3).val = m.bases
  top : (reg s 4).val = m.top

private theorem stores_fit (slots : Slots bits outerCap) (p : Word bits × Fin 16)
    (member : p ∈ stores (ow := ow) slots) : p.1.val < outerCap := by
  have first := slots.pins
  have second := slots.before
  have room := slots.fits
  simp only [stores,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Slots.cell] <;> omega

private theorem stores_distinct (slots : Slots bits outerCap) :
    ((stores (ow := ow) slots).map (fun p => p.1.val)).Nodup := by
  have first := slots.pins
  have second := slots.before
  simp only [stores,List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,or_false,not_or,List.nodup_nil,Slots.cell,Fin.val_zero,Nat.add_zero]
  repeat' apply And.intro
  all_goals first | trivial | omega

/-- A caller which has run the allocator can now enter the owner
constructor. This trace charges all writes and reloads, and preserves
the input, forest and exit-bank words outside the call slots. -/
theorem run_setup (slots : Slots bits outerCap) {code : Program Outer} (input : Input Outer)
    {s : State Outer} {entry inBase workBase table dst next owner : Nat} (m : Metadata)
    (placed : Placed code entry (setup (ow := ow) slots))
    (pc : s.pc = entry) (exit : entry+22 < code.size)
    (before : MetadataAt s.data slots.args m)
    (inputAt : (reg s 13).val = inBase) (workAt : (reg s 4).val = workBase)
    (tableAt : (reg s 6).val = table) (dstAt : (reg s 5).val = dst)
    (nextAt : (reg s 7).val = next) (ownerAt : (reg s 9).val = owner) :
    ∃ t, Steps code input 22 s t ∧ t.pc = entry+22 ∧
      Prepared slots m t inBase workBase table dst next owner ∧
      (∀ j, j ≠ slots.inputPin.val → j ≠ slots.workPin.val →
        (j < slots.args ∨ slots.args+11 ≤ j) → t.data[j]? = s.data[j]?) := by
  let w := stores (ow := ow) slots
  let r := loads (ow := ow) slots
  have wLen : w.length = 6 := rfl
  have rLen : r.length = 5 := rfl
  have wInstr : (w.flatMap writeOps).length = 12 := rfl
  change Placed code entry (w.flatMap writeOps ++ r.flatMap readOps) at placed
  obtain ⟨a,writeTrace,writePC,_,written,frame⟩ :=
    writes input w (Placed_append_left placed) pc (by omega)
      (stores_fit (ow := ow) slots) (stores_distinct (ow := ow) slots)
  have keep (j : Fin 11) (h₀ : j.val ≠ 0) (h₂ : j.val ≠ 2)
      (h₉ : j.val ≠ 9) (h₁₀ : j.val ≠ 10) :
      a.data[slots.args+j.val]? = s.data[slots.args+j.val]? := by
    have first := slots.pins
    have second := slots.before
    apply frame
    simp only [w,stores,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Slots.cell,
      Fin.val_zero,Nat.add_zero,not_or]
    repeat' apply And.intro
    all_goals first | trivial | omega
  have old (j : Fin 11) {value : Nat} (stored : atCell s.data (slots.args+j.val) value)
      (h₀ : j.val ≠ 0) (h₂ : j.val ≠ 2) (h₉ : j.val ≠ 9) (h₁₀ : j.val ≠ 10) :
      atCell a.data (slots.args+j.val) value :=
    Occurrence.RamPairTape.cell_eq (keep j h₀ h₂ h₉ h₁₀) stored
  have unchanged : MetadataAt a.data slots.args m :=
    ⟨old 1 before.vertices (by decide) (by decide) (by decide) (by decide),
      old 3 before.arcs (by decide) (by decide) (by decide) (by decide),
      old 4 before.nodes (by decide) (by decide) (by decide) (by decide),
      old 5 before.floor (by decide) (by decide) (by decide) (by decide),
      old 6 before.bases (by decide) (by decide) (by decide) (by decide),
      old 7 before.maps (by decide) (by decide) (by decide) (by decide),
      old 8 before.top (by decide) (by decide) (by decide) (by decide)⟩
  have recover {j v : Nat} (h : atCell a.data j v) : ∃ w : Word bits, a.data[j]? = some w ∧ w.val = v :=
    Option.map_eq_some_iff.mp h
  have present (x : Fin 16 × Word bits) (member : x ∈ r) : ∃ w : Word bits, a.data[x.2.val]? = some w := by
    simp only [r,loads,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (recover unchanged.nodes).imp (fun _ p => p.1)
    · exact (recover unchanged.floor).imp (fun _ p => p.1)
    · exact (recover unchanged.maps).imp (fun _ p => p.1)
    · exact (recover unchanged.bases).imp (fun _ p => p.1)
    · exact (recover unchanged.top).imp (fun _ p => p.1)
  have noDup : (r.map Prod.fst).Nodup := by
    change ([0,1,2,3,4] : List (Fin 16)).Nodup
    decide
  obtain ⟨t,readTrace,readPC,mem,loaded,_⟩ :=
    reads input r (Placed_append_right placed) (by omega) (by omega) present noDup
  have register (x : Fin 16 × Word bits) (member : x ∈ r) {v : Nat}
      (cell : atCell a.data x.2.val v) : (reg t (liftReg x.1)).val = v := by
    have eq := (congrArg (Option.map Fin.val) (loaded x member)).trans cell
    exact Option.some.inj eq
  have cell (x : Word bits × Fin 16) (member : x ∈ w) {v : Nat}
      (regAt : (reg s (liftReg x.2)).val = v) : atCell t.data x.1.val v := by
    have eq := congrArg (Option.map Fin.val) (written x member)
    unfold atCell
    rw [mem,eq]
    exact congrArg some regAt
  have newTable : atCell t.data slots.args table :=
    cell (slots.cell (ow := ow) 0,6) (by simp [w,stores]) tableAt
  have newDst : atCell t.data (slots.args+2) dst :=
    cell (slots.cell (ow := ow) 2,5) (by simp [w,stores]) dstAt
  have metadata (i : Fin 7) : atCell t.data (slots.args+i.val)
      (RamOwnerBuildRetain.argsValue table dst m.vertices m.arcs m.nodes m.floor m.bases i) := by
    match i with
    | 0 => exact newTable
    | 1 => rw [mem]; exact unchanged.vertices
    | 2 => exact newDst
    | 3 => rw [mem]; exact unchanged.arcs
    | 4 => rw [mem]; exact unchanged.nodes
    | 5 => rw [mem]; exact unchanged.floor
    | 6 => rw [mem]; exact unchanged.bases
  have staged : Prepared slots m t inBase workBase table dst next owner := by
    refine ⟨cell (slots.inputPin,13) (by simp [w,stores]) inputAt,
      cell (slots.workPin,4) (by simp [w,stores]) workAt,fun i => Option.map_eq_some_iff.mp (metadata i),
      cell (slots.cell (ow := ow) 9,7) (by simp [w,stores]) nextAt,
      cell (slots.cell (ow := ow) 10,9) (by simp [w,stores]) ownerAt,?_,?_,?_,?_,?_⟩
    · exact register (0,slots.cell (ow := ow) 4) (by simp [r,loads]) unchanged.nodes
    · exact register (1,slots.cell (ow := ow) 5) (by simp [r,loads]) unchanged.floor
    · exact register (2,slots.cell (ow := ow) 7) (by simp [r,loads]) unchanged.maps
    · exact register (3,slots.cell (ow := ow) 6) (by simp [r,loads]) unchanged.bases
    · exact register (4,slots.cell (ow := ow) 8) (by simp [r,loads]) unchanged.top
  have path := writeTrace.append readTrace
  rw [wLen,rLen] at path
  refine ⟨t,path,by omega,staged,?_⟩
  intro j ih wh apart
  rw [mem]
  apply frame
  simp only [w,stores,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Slots.cell,
    Fin.val_zero,Nat.add_zero,not_or]
  repeat' apply And.intro
  all_goals first | trivial | omega


open LabelledQuotient
open ExitActualContract
open ForestHead (Vertex)
open ExitMap.Retention (Width RankBound)
open ExitMap.JumpMapRoute.StoredExit (Region DecodedOccupied)
open ExitMap.SealedPriorBase (BaseBound BaseView)
open RamForestProgram.RawBuild
open RamQuotientArena (fromFloor extraWords)
open RamWeightedSlices (sliceWords)
open RamOwnerRetention (lookupSpans payloadWords Descriptors RetainedView)

variable {inputCap cap : Nat} {hi : inputCap ≤ 2^bits} {hw : cap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap cap hi hw

/-- A proof view of the worker state in the caller’s arena. -/
def enter (physical : State Outer) (logical : State M) : State M :=
  ⟨Array.ofFn fun i : Fin 16 => reg physical (liftReg i),logical.data,0,
    Array.size_ofFn,logical.data_size⟩

private theorem enter_register (physical : State Outer) (logical : State M) (i : Fin 16) :
    physical.regs[i.val]? = (enter physical logical).regs[i.val]? := by
  rw [Array.getElem?_eq_getElem (by rw [physical.regs_size]; exact Nat.lt_succ_of_lt i.isLt)]
  simp only [enter, Array.getElem?_ofFn, i.isLt, ↓reduceDIte]
  rfl

private theorem enter_metadata (physical : State Outer) (logical : State M)
    {slots : Slots bits outerCap} {m : Metadata} {inBase workBase table dst next owner : Nat}
    (prepared : Prepared slots m physical inBase workBase table dst next owner) :
    RamOwnerLookupPlacement.Registers (enter physical logical) m.nodes m.floor m.maps m.bases m.top := by
  have value (i : Fin 15) :
      (RamQuotientSeed.image (enter physical logical)).reg i =
        (reg physical (liftReg (liftReg i))).val := by
    let j := liftReg i
    have eq := enter_register physical logical j
    rw [Array.getElem?_eq_getElem (by rw [physical.regs_size]; exact Nat.lt_succ_of_lt j.isLt),
      Array.getElem?_eq_getElem (by rw [(enter physical logical).regs_size]; exact j.isLt)] at eq
    exact congrArg Fin.val (Option.some.inj eq).symm
  exact ⟨(value 0).trans prepared.nodes,(value 1).trans prepared.floor,
    (value 2).trans prepared.maps,(value 3).trans prepared.bases,(value 4).trans prepared.top⟩

private theorem pointer_word {mem : Array (Word bits)} {addr value : Nat}
    (fit : value < 2^bits) (cell : atCell mem addr value) :
    mem[addr]? = some ⟨value,fit⟩ := by
  obtain ⟨w,stored,eq⟩ := Option.map_eq_some_iff.mp cell
  exact stored.trans (congrArg some (Fin.ext eq))

private theorem localCapacity {start table dst a b c cap : Nat}
    (first : start ≤ table) (next : table+16 ≤ dst) (last : dst+a+b+c+19 ≤ cap) :
    start ≤ cap := by omega

private theorem call_bound {setupWork workerWork budget : Nat}
    (hSetup : setupWork = 22) (hWorker : workerWork ≤ budget) :
    setupWork+workerWork ≤ budget+22 := by omega

/-- Build the worker’s slice and register invariants from the placed setup. -/
theorem ready_entry (slots : Slots bits outerCap)
    {loop : Program Outer} (outerInput : Input Outer) (outerStart : State Outer)
    (input : Input M) (s : State M)
    {entry inBase workBase table dst cursor owner : Nat} (m : Metadata)
    (placed : Placed loop entry (setup (ow := ow) slots)) (atSetup : outerStart.pc = entry)
    (room : entry+22 < loop.size)
    (inputFits : inBase+inputCap ≤ outerCap) (workspaceFits : workBase+cap ≤ outerCap)
    (apart : inBase+inputCap ≤ workBase ∨ workBase+cap ≤ inBase)
    (slotsBelowInput : slots.args+11 ≤ inBase) (slotsBelowWork : slots.args+11 ≤ workBase)
    (inputSlice : ∀ j < inputCap, outerStart.data[inBase+j]? = input.words[j]?)
    (workSlice : ∀ j < cap, outerStart.data[workBase+j]? = s.data[j]?)
    (stored : MetadataAt outerStart.data slots.args m)
    (inputAt : (reg outerStart 13).val = inBase) (workAt : (reg outerStart 4).val = workBase)
    (tableAt : (reg outerStart 6).val = table) (dstAt : (reg outerStart 5).val = dst)
    (nextAt : (reg outerStart 7).val = cursor) (ownerAt : (reg outerStart 9).val = owner) :
    ∃ next, Steps loop outerInput 22 outerStart next ∧
      SliceConfig M Outer slots.inputPin slots.workPin inBase workBase input next.data ∧
      SliceSim (regs := 16) rfl rfl workBase (entry+22) next.data (Phase.initial (enter next s)) next ∧
      RamOwnerLookupPlacement.Registers (enter next s) m.nodes m.floor m.maps m.bases m.top ∧
      Prepared slots m next inBase workBase table dst cursor owner ∧
      (∀ j, j ≠ slots.inputPin.val → j ≠ slots.workPin.val →
        (j < slots.args ∨ slots.args+11 ≤ j) → next.data[j]? = outerStart.data[j]?) := by
  obtain ⟨next,setupTrace,setupPC,prepared,setupFrame⟩ :=
    run_setup slots outerInput m placed atSetup room stored inputAt workAt tableAt dstAt nextAt ownerAt
  have lowInput : slots.inputPin.val < slots.args := Nat.lt_trans slots.pins slots.before
  have lowWork := slots.before
  have inputBaseFit : inBase < 2^bits := by rw [← inputAt]; exact (reg outerStart 13).isLt
  have workBaseFit : workBase < 2^bits := by rw [← workAt]; exact (reg outerStart 4).isLt
  have config : SliceConfig M Outer slots.inputPin slots.workPin inBase workBase input next.data := by
    refine ⟨inputBaseFit,workBaseFit,?_,?_,
      inputFits,workspaceFits,pointer_word inputBaseFit prepared.input,
      pointer_word workBaseFit prepared.work,.inl (by omega),.inl (by omega),apart,?_⟩
    · change slots.inputPin.val < outerCap
      have := slots.fits
      omega
    · change slots.workPin.val < outerCap
      have := slots.fits
      omega
    · intro j inside
      exact (setupFrame _ (by omega) (by omega) (.inr (by omega))).trans (inputSlice j inside)
  let localStart := enter next s
  have sim : SliceSim (regs := 16) rfl rfl workBase (entry+22) next.data
      (Phase.initial localStart) next := by
    refine ⟨by simpa only [localStart,enter,Phase.initial,Nat.mul_zero,Nat.add_zero] using setupPC,
      enter_register next s,?_,fun _ _ => rfl⟩
    intro j inside
    exact (setupFrame _ (by omega) (by omega) (.inr (by omega))).trans (workSlice j inside)
  exact ⟨next,setupTrace,config,sim,enter_metadata next s prepared,prepared,setupFrame⟩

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

attribute [local irreducible] RamOwnerBuildRetain.program RamOwnerReturn.Installed

/-- Execute a complete placed owner call. The prelude installs the
pointers, dispatches to the fixed worker, and saves the loop cursor
and owner ID in caller memory for use at the continuation. -/
theorem run_call (slots : Slots bits outerCap) {floor bases table dst : Nat}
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
    (mapsAbove : 33 ≤ R.base.val) (basesAbove : 33 ≤ bases)
    (depthAbove : ∀ v, 33 ≤ (R.depthAddr v).val)
    (outerInput : Input Outer) (outerStart : State Outer)
    {inBase workBase cursor owner : Nat}
    {loop : Program Outer} {entry continuation : Nat}
    (placed : Placed loop entry (setup (ow := ow) slots))
    (atSetup : outerStart.pc = entry)
    (room : entry+22 < loop.size)
    (inputFits : inBase+inputCap ≤ outerCap)
    (workspaceFits : workBase+cap ≤ outerCap)
    (apart : inBase+inputCap ≤ workBase ∨ workBase+cap ≤ inBase)
    (slotsBelowInput : slots.args+11 ≤ inBase)
    (slotsBelowWork : slots.args+11 ≤ workBase)
    (inputSlice : ∀ j < inputCap, outerStart.data[inBase+j]? = input.words[j]?)
    (workSlice : ∀ j < cap, outerStart.data[workBase+j]? = s.data[j]?)
    (stored : MetadataAt outerStart.data slots.args
      ⟨H.vertexCount,H.arcCount,(F).size,floor,bases,R.base.val,top.val⟩)
    (inputAt : (reg outerStart 13).val = inBase) (workAt : (reg outerStart 4).val = workBase)
    (tableAt : (reg outerStart 6).val = table) (dstAt : (reg outerStart 5).val = dst)
    (nextAt : (reg outerStart 7).val = cursor) (ownerAt : (reg outerStart 9).val = owner)
    (installed : RamOwnerReturn.Installed (L := Outer)
      (RamOwnerBuildRetain.program (hi := hi) (hw := hw) (oi := oi) (ow := ow) slots.inputPin slots.workPin wide
        (argBase := slots.args) (slots.argFits ow)) loop (entry+22) continuation) :
    let X := fromFloor H (F) floor bases R.base.val large (D).positive forest.occupied
      columns maps baseLo baseHi (localCapacity arena tableBefore destinationFit) word
    let fitD : sliceWords (F).size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) word
    let fitO : sliceWords (4*(F).size+1) < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) word
    let words := payloadWords (lookupSpans X)
    ∃ (t : State Outer) (built : State M) (work : Nat),
      words ≤ 43950*H.vertexCount ∧
      work ≤ 4*(59+44401821*(H.vertexCount*OracleContract.L H.vertexCount)) + 17 + 4*(6*words+178)+22 ∧
      Steps loop outerInput work outerStart t ∧ t.pc = continuation ∧
      (∀ j, j ≠ slots.inputPin.val → j ≠ slots.workPin.val →
        (j < slots.args ∨ slots.args+11 ≤ j) →
        (j < workBase ∨ workBase+cap ≤ j) → t.data[j]? = outerStart.data[j]?) ∧
      atCell t.data (slots.args+9) cursor ∧ atCell t.data (slots.args+10) owner ∧
      RamQuotientResident.Prepared B X.C X.A X.L X.K (Nat.lt_trans (by decide : 16 < 5950) wide) fitD fitO top.val bases built ∧
      Descriptors t.data (workBase+table) (lookupSpans X) ∧
      RetainedView built.data t.data (workBase+dst) (lookupSpans X) := by
  intro X fitD fitO words
  let m : Metadata := ⟨H.vertexCount,H.arcCount,(F).size,floor,bases,R.base.val,top.val⟩
  obtain ⟨next,setupTrace,config,sim,operands,prepared,setupFrame⟩ :=
    ready_entry slots outerInput outerStart input s m placed atSetup room inputFits workspaceFits
      apart slotsBelowInput slotsBelowWork inputSlice workSlice stored inputAt workAt tableAt dstAt nextAt ownerAt
  let localStart := enter next s
  have argsOutside : slots.args+7 ≤ workBase ∨ workBase+cap ≤ slots.args :=
    .inl (Nat.le_trans (Nat.add_le_add_left (by decide : 7 ≤ 11) _) slotsBelowWork)
  have cursorOutside : slots.args+9 < workBase :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 9 < 11) _) slotsBelowWork
  have ownerOutside : slots.args+10 < workBase :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 10 < 11) _) slotsBelowWork
  have worker := RamOwnerReturn.run_worker (hi := hi) (hw := hw) (oi := oi) (ow := ow)
    B (floor := floor) (bases := bases) (table := table) (dst := dst) (argBase := slots.args)
    input raw localStart forest number R decoded top bounds baseRows columns maps baseLo baseHi arena
    tableBefore destinationFit word wide tableBelow operands mapsAbove basesAbove depthAbove outerInput next
    (inPin := slots.inputPin) (workPin := slots.workPin) (inBase := inBase) (workBase := workBase)
    (loop := loop) (base := entry+22) (continuation := continuation) config sim
    (slots.argFits ow) argsOutside prepared.args installed
  obtain ⟨t,built,work,linear,bounded,trace,returned,workerFrame,ready,desc,view⟩ := worker
  have savedCursor := Occurrence.RamPairTape.cell_eq
    (workerFrame (slots.args+9) (.inl cursorOutside)) prepared.cursor
  have savedOwner := Occurrence.RamPairTape.cell_eq
    (workerFrame (slots.args+10) (.inl ownerOutside)) prepared.owner
  exact ⟨t,built,22+work,linear,call_bound (setupWork := 22) rfl bounded,setupTrace.append trace,returned,
    fun j inPin workPin row apart => (workerFrame j apart).trans (setupFrame j inPin workPin row),
    savedCursor,savedOwner,ready,desc,view⟩

private def resumeReads (slots : Slots bits outerCap) : List (Fin 16 × Word bits) :=
  [(7,slots.cell (ow := ow) 9),(9,slots.cell (ow := ow) 10)]

/-- Reload the two caller values that the owner worker can overwrite
in registers. The saved values stay in the shared metadata row. -/
def resumeBlock (slots : Slots bits outerCap) : List (Instr bits 17) :=
  (resumeReads (ow := ow) slots).flatMap readOps

theorem run_resume (slots : Slots bits outerCap) {loop : Program Outer} (input : Input Outer)
    {s : State Outer} {entry cursor owner : Nat}
    (placed : Placed loop entry (resumeBlock (ow := ow) slots)) (pc : s.pc = entry)
    (exit : entry+4 < loop.size)
    (savedCursor : atCell s.data (slots.args+9) cursor)
    (savedOwner : atCell s.data (slots.args+10) owner) :
    ∃ t, Steps loop input 4 s t ∧ t.pc = entry+4 ∧ t.data = s.data ∧
      (reg t 7).val = cursor ∧ (reg t 9).val = owner := by
  let r := resumeReads (ow := ow) slots
  have present (p : Fin 16 × Word bits) (member : p ∈ r) : ∃ w : Word bits, s.data[p.2.val]? = some w := by
    simp only [r,resumeReads,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact (Option.map_eq_some_iff.mp savedCursor).imp (fun _ h => h.1)
    · exact (Option.map_eq_some_iff.mp savedOwner).imp (fun _ h => h.1)
  obtain ⟨t,ran,next,mem,loaded,_⟩ :=
    reads input r placed pc exit present (by change ([7,9] : List (Fin 16)).Nodup; decide)
  have value (p : Fin 16 × Word bits) (member : p ∈ r) {v : Nat}
      (cell : atCell s.data p.2.val v) : (reg t (liftReg p.1)).val = v :=
    Option.some.inj ((congrArg (Option.map Fin.val) (loaded p member)).trans cell)
  exact ⟨t,ran,next,mem,
    value (7,slots.cell (ow := ow) 9) (by simp [r,resumeReads]) savedCursor,
    value (9,slots.cell (ow := ow) 10) (by simp [r,resumeReads]) savedOwner⟩

/-- The six live caller values that the exit worker may clobber. -/
structure LookupResumeRow (cap : Nat) where
  base : Nat
  fits : base+6 ≤ cap

private def LookupResumeRow.cell (row : LookupResumeRow outerCap) (i : Fin 6) : Word bits :=
  ⟨row.base+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _)
    (Nat.le_trans row.fits ow)⟩

/-- Register order for the saved lookup caller row. -/
def lookupResumeReg (i : Fin 6) : Fin 16 :=
  ([0,1,2,9,10,13] : List (Fin 16))[i.val]'(i.isLt)

private def lookupResumeReads (row : LookupResumeRow outerCap) : List (Fin 16 × Word bits) :=
  List.ofFn fun i : Fin 6 => (lookupResumeReg i,row.cell (ow := ow) i)

/-- Reload the lookup caller's saved operands and install its descriptor width. -/
def lookupReload (row : LookupResumeRow outerCap) (width : Word bits) : List (Instr bits 17) :=
  (lookupResumeReads (ow := ow) row).flatMap readOps ++ [.imm (liftReg 3) width]

/-- The reload reads exactly six saved words and leaves all memory intact. -/
theorem run_lookupReload (row : LookupResumeRow outerCap) {loop : Program Outer}
    (input : Input Outer) {s : State Outer} {entry : Nat} (width : Word bits)
    (placed : Placed loop entry (lookupReload (ow := ow) row width))
    (pc : s.pc = entry) (room : entry+13 < loop.size)
    (saved : Fin 6 → Nat)
    (stored : ∀ i, atCell s.data (row.base+i.val) (saved i)) :
    ∃ t, Steps loop input 13 s t ∧ t.pc = entry+13 ∧ t.data = s.data ∧
      reg t (liftReg 3) = width ∧
      ∀ i, (reg t (liftReg (lookupResumeReg i))).val = saved i := by
  let spec := lookupResumeReads (ow := ow) row
  have length : spec.length = 6 := List.length_ofFn
  have codeLength : (spec.flatMap readOps).length = 12 := by
    simp [spec,lookupResumeReads,List.ofFn_succ,readOps]
  have present (x : Fin 16 × Word bits) (member : x ∈ spec) :
      ∃ w : Word bits, s.data[x.2.val]? = some w := by
    change x ∈ List.ofFn _ at member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
    exact (Option.map_eq_some_iff.mp (stored i)).imp (fun _ h => h.1)
  have distinct : (spec.map Prod.fst).Nodup := by
    simp only [spec,lookupResumeReads,List.map_ofFn]
    change (List.ofFn lookupResumeReg).Nodup
    decide
  change Placed loop entry (spec.flatMap readOps ++ _) at placed
  obtain ⟨u,trace,after,mem,loaded,_⟩ :=
    reads input spec (Placed_append_left placed) pc (by omega) present distinct
  have next : loop[u.pc]? = some (.imm (liftReg 3) width) := by
    rw [after,length]
    have ins := (Placed_append_right placed) 0 (.imm (liftReg 3) width) rfl
    simpa [codeLength] using ins
  obtain ⟨t,final,endPC,setWidth,keep,out⟩ := RamDagReach.step_imm_at (input := input) next (by omega)
  have total : 2*spec.length+1 = 13 := by omega
  refine ⟨t,total ▸ trace.append (Steps.cons final (Steps.zero _)),by omega,
    out.trans mem,setWidth,?_⟩
  intro i
  have different : liftReg (lookupResumeReg i) ≠ liftReg 3 := by
    have excludesWidth : ∀ j : Fin 6, lookupResumeReg j ≠ 3 := by decide
    exact fun eq => excludesWidth i (RamDataSliceAdapter.liftReg_inj eq)
  rw [keep _ different]
  let x := (lookupResumeReg i,row.cell (ow := ow) i)
  have member : x ∈ spec := List.mem_ofFn.mpr ⟨i,rfl⟩
  exact Option.some.inj ((congrArg (Option.map Fin.val) (loaded x member)).trans (stored i))

/-- Registers holding the local metadata at the caller checkpoint. -/
structure LookupMetadataRegisters (s : State Outer) (m : Metadata) : Prop where
  vertices : (reg s 4).val = m.vertices
  arcs : (reg s 5).val = m.arcs
  nodes : (reg s 6).val = m.nodes
  floor : (reg s 7).val = m.floor
  bases : (reg s 8).val = m.bases
  maps : (reg s 11).val = m.maps
  top : (reg s 12).val = m.top

private def lookupSavedWrites (row : LookupResumeRow outerCap) : List (Word bits × Fin 16) :=
  List.ofFn fun i : Fin 6 => (row.cell (ow := ow) i,lookupResumeReg i)

private def lookupMetadataWrites (slots : Slots bits outerCap) : List (Word bits × Fin 16) :=
  [(slots.cell (ow := ow) 1,4), (slots.cell (ow := ow) 3,5), (slots.cell (ow := ow) 4,6),
    (slots.cell (ow := ow) 5,7), (slots.cell (ow := ow) 6,8), (slots.cell (ow := ow) 7,11),
    (slots.cell (ow := ow) 8,12)]

/-- Save the live graph registers and publish the metadata consumed by
the lookup worker. The two rows live below the exit workspace. -/
def writeLookupArgs (row : LookupResumeRow outerCap) (slots : Slots bits outerCap) :
    List (Instr bits 17) :=
  (lookupSavedWrites (ow := ow) row ++ lookupMetadataWrites (ow := ow) slots).flatMap writeOps

theorem writeLookupArgs_length (row : LookupResumeRow outerCap) (slots : Slots bits outerCap) :
    (writeLookupArgs (ow := ow) row slots).length = 26 := by
  simp [writeLookupArgs,lookupSavedWrites,lookupMetadataWrites,List.ofFn_succ,writeOps]

private theorem lookupWrites_fit (row : LookupResumeRow outerCap) (slots : Slots bits outerCap)
    (p : Word bits × Fin 16)
    (member : p ∈ lookupSavedWrites (ow := ow) row ++ lookupMetadataWrites (ow := ow) slots) :
    p.1.val < outerCap := by
  rcases List.mem_append.mp member with saved | metadataCell
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp saved
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) row.fits
  · simp only [lookupMetadataWrites,List.mem_cons,List.not_mem_nil,or_false] at metadataCell
    rcases metadataCell with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Slots.cell] <;> have fit := slots.fits <;> omega

private theorem lookupWrites_distinct (row : LookupResumeRow outerCap) (slots : Slots bits outerCap)
    (apart : row.base+6 ≤ slots.args) :
    ((lookupSavedWrites (ow := ow) row ++ lookupMetadataWrites (ow := ow) slots).map
      (fun p => p.1.val)).Nodup := by
  change ([row.base+0,row.base+1,row.base+2,row.base+3,row.base+4,row.base+5,
    slots.args+1,slots.args+3,slots.args+4,slots.args+5,slots.args+6,slots.args+7,
    slots.args+8] : List Nat).Nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil]
  repeat' apply And.intro
  all_goals first | omega | trivial

/-- Charge both rows to the actual caller trace and preserve all other words. -/
theorem run_writeLookupArgs (row : LookupResumeRow outerCap) (slots : Slots bits outerCap)
    {loop : Program Outer} (input : Input Outer) {s : State Outer} {entry : Nat}
    (m : Metadata) (operands : LookupMetadataRegisters s m)
    (apart : row.base+6 ≤ slots.args)
    (placed : Placed loop entry (writeLookupArgs (ow := ow) row slots))
    (pc : s.pc = entry) (room : entry+26 < loop.size) :
    ∃ t, Steps loop input 26 s t ∧ t.pc = entry+26 ∧
      MetadataAt t.data slots.args m ∧
      (∀ i, atCell t.data (row.base+i.val) (reg s (liftReg (lookupResumeReg i))).val) ∧
      (∀ i : Fin 16, reg t (liftReg i) = reg s (liftReg i)) ∧
      (∀ j, (j < row.base ∨ row.base+6 ≤ j) → (j < slots.args ∨ slots.args+11 ≤ j) →
        t.data[j]? = s.data[j]?) := by
  let spec := lookupSavedWrites (ow := ow) row ++ lookupMetadataWrites (ow := ow) slots
  have length : 2*spec.length = 26 := rfl
  obtain ⟨t,trace,next,keep,written,frame⟩ := writes input spec placed pc
    (by rwa [length]) (lookupWrites_fit (ow := ow) row slots)
    (lookupWrites_distinct (ow := ow) row slots apart)
  rw [length] at trace next
  have cell (p : Word bits × Fin 16) (member : p ∈ spec) {v : Nat}
      (value : (reg s (liftReg p.2)).val = v) : atCell t.data p.1.val v := by
    unfold atCell
    rw [written p member]
    exact congrArg some value
  have metadataCell (off : Fin 11) (r : Fin 16) {v : Nat}
      (member : (slots.cell (ow := ow) off,r) ∈ lookupMetadataWrites (ow := ow) slots)
      (value : (reg s (liftReg r)).val = v) : atCell t.data (slots.args+off.val) v :=
    cell (slots.cell (ow := ow) off,r) (List.mem_append.mpr (.inr member)) value
  refine ⟨t,trace,next,⟨metadataCell 1 4 (by simp [lookupMetadataWrites]) operands.vertices,
    metadataCell 3 5 (by simp [lookupMetadataWrites]) operands.arcs,
    metadataCell 4 6 (by simp [lookupMetadataWrites]) operands.nodes,
    metadataCell 5 7 (by simp [lookupMetadataWrites]) operands.floor,
    metadataCell 6 8 (by simp [lookupMetadataWrites]) operands.bases,
    metadataCell 7 11 (by simp [lookupMetadataWrites]) operands.maps,
    metadataCell 8 12 (by simp [lookupMetadataWrites]) operands.top⟩,?_,keep,?_⟩
  · intro i
    let p := (row.cell (ow := ow) i,lookupResumeReg i)
    exact cell p (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))) rfl
  · intro j outsideRow outsideMeta
    apply frame j
    intro bad
    obtain ⟨p,inSpec,address⟩ := List.mem_map.mp bad
    subst j
    rcases List.mem_append.mp inSpec with saved | metadataCell
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp saved
      change row.base+i.val < row.base ∨ row.base+6 ≤ row.base+i.val at outsideRow
      have bound := i.isLt
      omega
    · simp only [lookupMetadataWrites,List.mem_cons,List.not_mem_nil,or_false] at metadataCell
      rcases metadataCell with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Slots.cell] at outsideMeta <;> omega

end PaperB.StaticLookup.RamOwnerCallEntry
