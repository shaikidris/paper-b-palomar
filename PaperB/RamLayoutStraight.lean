module

public import PaperB.RamForestSweepBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamLayoutStraight

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The straight-line address setup uses a fixed set of RAM instructions.
    Literals are already certified word values. -/
inductive Op (bits : Nat) where
  | constant (dst : Fin 15) (word : Word bits)
  | copy (dst src : Fin 15)
  | add (dst left right : Fin 15)
  | subtract (dst left right : Fin 15)
  | read (dst address : Fin 15)
  | store (address src : Fin 15)

def Op.instr : Op bits → Instr bits 15
  | .constant dst word => .imm dst word
  | .copy dst src => .mov dst src
  | .add dst left right => .add dst left right
  | .subtract dst left right => .sub dst left right
  | .read dst address => .loadData dst address
  | .store address src => .storeData address src

structure Image where
  reg : Fin 15 → Nat
  cell : Nat → Option Nat

def Image.setReg (I : Image) (r : Fin 15) (value : Nat) : Image :=
  {I with reg := fun j => if j = r then value else I.reg j}

def Image.setCell (I : Image) (a value : Nat) : Image :=
  {I with cell := fun j => if j = a then some value else I.cell j}

def Op.eval (I : Image) : Op bits → Image
  | .constant dst word => I.setReg dst word.val
  | .copy dst src => I.setReg dst (I.reg src)
  | .add dst left right => I.setReg dst (I.reg left + I.reg right)
  | .subtract dst left right => I.setReg dst (I.reg left - I.reg right)
  | .read dst address => I.setReg dst ((I.cell (I.reg address)).getD 0)
  | .store address src => I.setCell (I.reg address) (I.reg src)

def Op.destination : Op bits → Option (Fin 15)
  | .constant dst _ | .copy dst _ | .add dst _ _ | .subtract dst _ _ | .read dst _ => some dst
  | .store .. => none

def Op.readFree : Op bits → Bool
  | .read .. => false
  | _ => true

def Op.fits (workCap : Nat) (I : Image) : Op bits → Prop
  | .constant .. | .copy .. => True
  | .add _ left right => I.reg left + I.reg right < 2 ^ bits
  | .subtract _ left right => I.reg right ≤ I.reg left
  | .read _ address => I.reg address < workCap ∧ (I.cell (I.reg address)).isSome = true
  | .store address _ => I.reg address < workCap

def Fits (workCap : Nat) : List (Op bits) → Image → Prop
  | [], _ => True
  | op :: ops, I => op.fits workCap I ∧ Fits workCap ops (op.eval I)

def eval (ops : List (Op bits)) (I : Image) : Image :=
  ops.foldl Op.eval I

theorem eval_reg_eq (ops : List (Op bits)) (I : Image) (r : Fin 15)
    (kept : some r ∉ ops.map Op.destination) : (eval ops I).reg r = I.reg r := by
  induction ops generalizing I with
  | nil => rfl
  | cons op rest ih =>
    have old : op.destination ≠ some r := fun bad =>
      kept (List.mem_cons.mpr (Or.inl bad.symm))
    have others : some r ∉ rest.map Op.destination := fun bad =>
      kept (List.mem_cons.mpr (Or.inr bad))
    change (eval rest (op.eval I)).reg r = _
    rw [ih _ others]
    have stable (dst : Fin 15) (value : Nat) (h : some dst ≠ some r) :
        (I.setReg dst value).reg r = I.reg r := by
      have different : r ≠ dst := fun same => h (congrArg some same.symm)
      exact ite_eq_right different
    cases op with
    | store => rfl
    | constant dst value => exact stable dst _ old
    | copy dst src => exact stable dst _ old
    | add dst left right => exact stable dst _ old
    | subtract dst left right => exact stable dst _ old
    | read dst address => exact stable dst _ old

def Represents (s : State M) (I : Image) : Prop :=
  (∀ r, (reg s r).val = I.reg r) ∧ (∀ a : Nat, (s.data[a]?).map Fin.val = I.cell a)

private theorem body_nonhalt (ops : List (Op bits)) :
    (ops.map Op.instr).all (@nonHalt bits M) = true := by
  apply List.all_eq_true.mpr
  intro op mem
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
  cases a <;> rfl

def phase (ops : List (Op bits)) : Phase M :=
  mkPhase (ops.map Op.instr) (body_nonhalt ops)

private theorem Represents.setReg {s t : State M} {I : Image} (before : Represents s I)
    {dst : Fin 15} {value : Nat} (res : (reg t dst).val = value)
    (keep : ∀ r, r ≠ dst → reg t r = reg s r) (data : t.data = s.data) :
    Represents t (I.setReg dst value) := by
  constructor
  · intro r
    by_cases same : r = dst
    · subst r
      simpa [Image.setReg] using res
    · simpa only [Image.setReg, ite_eq_right same, keep r same] using before.1 r
  · intro j
    rw [data]
    exact before.2 j

private theorem step_op (input : Input M) {rom : Program M} {s : State M} {I : Image}
    (op : Op bits) (fetch : rom[s.pc]? = some op.instr) (next : s.pc + 1 < rom.size)
    (before : Represents s I) (fit : op.fits workCap I) :
    ∃ t, step rom input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ Represents t (op.eval I) := by
  cases op with
  | constant dst word =>
    obtain ⟨t, adv, pc, out, keep, data⟩ := step_imm_at (input := input) fetch next
    exact ⟨t, adv, pc, before.setReg (congrArg Fin.val out) keep data⟩
  | copy dst src =>
    obtain ⟨t, adv, pc, out, keep, data⟩ := step_mov_at (input := input) fetch next
    exact ⟨t, adv, pc, before.setReg (by rw [out, before.1 src]) keep data⟩
  | add dst left right =>
    obtain ⟨t, adv, pc, out, keep, data⟩ := step_add15_at (input := input) fetch next
    have within : (reg s left).val + (reg s right).val < 2 ^ bits := by
      rw [before.1 left, before.1 right]
      exact fit
    exact ⟨t, adv, pc, before.setReg
      (by rw [out, WordOps.add_no_wrap _ _ within, before.1 left, before.1 right]) keep data⟩
  | subtract dst left right =>
    obtain ⟨t, adv, pc, out, keep, data⟩ := step_sub15_at (input := input) fetch next
    have within : (reg s right).val ≤ (reg s left).val := by
      rw [before.1 right, before.1 left]
      exact fit
    exact ⟨t, adv, pc, before.setReg
      (by rw [out, sub_val_exact within, before.1 left, before.1 right]) keep data⟩
  | read dst address =>
    have safe : I.reg address < workCap ∧ (I.cell (I.reg address)).isSome = true := fit
    obtain ⟨value, got⟩ := Option.isSome_iff_exists.mp safe.2
    have within : (reg s address).val < workCap := by rw [before.1 address]; exact safe.1
    have exactRead : (s.data[(reg s address).val]?).map Fin.val = some value := by
      rw [before.1 address, before.2, got]
    obtain ⟨t, adv, pc, out, keep, data⟩ := step_loadData_reg (input := input) fetch next within exactRead
    exact ⟨t, adv, pc, before.setReg (by rw [out, got]; rfl) keep data⟩
  | store address src =>
    have within : (reg s address).val < workCap := by rw [before.1 address]; exact fit
    obtain ⟨t, adv, pc, out, keep, regs⟩ := step_storeData_val (input := input) fetch next within
    refine ⟨t, adv, pc, ⟨fun r => by rw [regs]; exact before.1 r, ?_⟩⟩
    intro j
    change _ = if j = I.reg address then some (I.reg src) else I.cell j
    by_cases same : j = I.reg address
    · rw [ite_eq_left same, same, ← before.1 address, out, before.1 src]
    · rw [ite_eq_right same, keep j (by rwa [before.1 address])]
      exact before.2 j

private theorem run_body (input : Input M) {rom : Program M} (ops : List (Op bits)) :
    ∀ {s : State M} {I : Image} {entry : Nat},
      Placed rom entry (ops.map Op.instr) → s.pc = entry → entry + ops.length < rom.size →
      Represents s I → Fits workCap ops I →
      ∃ t, Steps rom input ops.length s t ∧ t.pc = entry + ops.length ∧ Represents t (eval ops I) := by
  induction ops with
  | nil =>
    intro s I entry _ pc _ before _
    exact ⟨s, .zero s, pc, before⟩
  | cons op ops ih =>
    intro s I entry place pc after before safe
    change Placed rom entry ([op.instr] ++ ops.map Op.instr) at place
    have fetch := (placed_append_left place) 0 op.instr rfl
    obtain ⟨u, adv, upc, image⟩ := step_op input op (by rw [pc, ← Nat.add_zero entry]; exact fetch)
      (by rw [pc]; simp only [List.length_cons] at after; omega) before safe.1
    have tail : Placed rom (entry + 1) (ops.map Op.instr) := placed_append_right place
    have tailRoom : entry + 1 + ops.length < rom.size := by simp only [List.length_cons] at after; omega
    obtain ⟨t, rest, tpc, result⟩ := ih tail (by rw [upc, pc]) tailRoom image safe.2
    exact ⟨t, .cons adv rest, by simp only [List.length_cons]; omega, result⟩

/-- Connect the symbolic address calculation and its bounds to the
    executable straight-line RAM program. One operation costs one word
    instruction, and the only additional instruction is halt. -/
theorem run_phase (input : Input M) (s : State M) (ops : List (Op bits)) {I : Image}
    (before : Represents s I) (safe : Fits workCap ops I) :
    ∃ t states, run (phase (hi := hi) (hw := hw) ops).code input
        (ops.length + 1) (Phase.initial s) = some ⟨t, ops.length + 1⟩ ∧
      SuccessfulTrace (phase (hi := hi) (hw := hw) ops).code input (Phase.initial s) states
        ⟨t, ops.length + 1⟩ ∧ tracePeakWords input states = footprint M ∧
      Represents t (eval ops I) := by
  let p := phase (hi := hi) (hw := hw) ops
  have endPC : p.haltPC = ops.length := by change (ops.map Op.instr).length = _; simp
  obtain ⟨t, path, loc, image⟩ := run_body input (rom := p.code) ops (s := Phase.initial s)
    (placed_of_phase_body _ (body_nonhalt ops)) rfl
    (by rw [Nat.zero_add, ← endPC]; exact p.haltFits) before safe
  have halt := step_halt_at (code := p.code) (input := input) (s := t)
    (by rw [loc, Nat.zero_add, ← endPC]; exact p.haltAt)
  have execute := path.halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace execute
  exact ⟨t, states, execute, trace, trace.peak_eq, image⟩

end PaperB.StaticLookup.RamLayoutStraight
