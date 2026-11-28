module

public import PaperB.RamLadderPacked

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

namespace PaperB.StaticLookup.RamLevelDescriptor

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (mkPhase placed_of_phase_body placed_append_left placed_append_right step_imm_at)
open RamLadder (atCell placedTwo index_cell_read)
open Machine (Word)

/-- The descriptor stores addresses from one shared level-ancestor index.
    A field selection names its slot and destination register. -/
abbrev Field := Fin 12 × Fin 15

def Retained {bits : Nat} (words : Array (Word bits)) (base : Nat) (fields : Fin 12 → Nat) : Prop :=
  ∀ i : Fin 12, atCell words (base + i.val) (fields i)

def fieldBody {bits : Nat} (wide : 11 < 2 ^ bits) (f : Field) : List (Instr bits 15) :=
  .imm f.2 ⟨f.1.val, by have := f.1.isLt; omega⟩ :: indexedInputRead f.2 13 f.2

def body {bits : Nat} (wide : 11 < 2 ^ bits) (reads : List Field) : List (Instr bits 15) :=
  reads.flatMap (fieldBody wide)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private theorem body_length (wide : 11 < 2 ^ bits) (reads : List Field) :
    (body wide reads).length = 3 * reads.length := by
  induction reads with
  | nil => rfl
  | cons f rest ih =>
    change ((fieldBody wide f) ++ body wide rest).length = 3 * (f :: rest).length
    rw [List.length_append, ih, List.length_cons]
    change 3 + 3 * rest.length = 3 * (rest.length + 1)
    omega

private theorem nonhalt_body (wide : 11 < 2 ^ bits) (reads : List Field) :
    (body wide reads).all (@nonHalt bits M) = true := by
  induction reads with
  | nil => rfl
  | cons f rest ih =>
    change ((fieldBody wide f) ++ body wide rest).all (@nonHalt bits M) = true
    rw [List.all_append, ih]
    rfl

def loadPhase (wide : 11 < 2 ^ bits) (reads : List Field) : Phase M :=
  mkPhase (body wide reads) (nonhalt_body (hi := hi) (hw := hw) wide reads)

private theorem load_one (wide : 11 < 2 ^ bits) (input : Input M)
    {code : Program M} {entry base : Nat} {fields : Fin 12 → Nat} {s : State M}
    (f : Field) (place : Placed code entry (fieldBody wide f)) (pc : s.pc = entry)
    (next : entry + 3 < code.size) (sep : f.2 ≠ 13)
    (baseReg : (reg s 13).val = base) (retained : Retained input.words base fields) :
    ∃ t, Steps code input 3 s t ∧ t.pc = entry + 3 ∧ (reg t f.2).val = fields f.1 ∧
      (∀ r : Fin 15, r ≠ f.2 → reg t r = reg s r) ∧ t.data = s.data := by
  let i : Word bits := ⟨f.1.val, by have := f.1.isLt; omega⟩
  have op : code[s.pc]? = some (.imm f.2 i) := by
    rw [pc, ← Nat.add_zero entry]
    exact place 0 _ rfl
  obtain ⟨a, imm, apc, offset, keepA, dataA⟩ :=
    step_imm_at (input := input) op (by rw [pc]; omega)
  have read : Placed code (entry + 1) (indexedInputRead f.2 13 f.2) :=
    placedTwo (place 1 _ rfl) (by rw [Nat.add_assoc]; exact place 2 _ rfl)
  obtain ⟨t, load, loc, value, keepT, dataT⟩ :=
    index_cell_read input read (by rw [apc, pc]) (by omega)
      (by rw [keepA 13 sep.symm, baseReg]) (congrArg Fin.val offset) (retained f.1)
  exact ⟨t, .cons imm load, by omega, value, fun r h => (keepT r h).trans (keepA r h), dataT.trans dataA⟩

private theorem load_body (wide : 11 < 2 ^ bits) (input : Input M)
    {code : Program M} {base : Nat} {fields : Fin 12 → Nat}
    (reads : List Field) (distinct : (reads.map Prod.snd).Nodup)
    (apart : ∀ f ∈ reads, f.2 ≠ 13) (retained : Retained input.words base fields)
    {s : State M} {entry : Nat} (place : Placed code entry (body wide reads))
    (pc : s.pc = entry) (next : entry + 3 * reads.length < code.size)
    (baseReg : (reg s 13).val = base) :
    ∃ t, Steps code input (3 * reads.length) s t ∧ t.pc = entry + 3 * reads.length ∧
      (∀ f ∈ reads, (reg t f.2).val = fields f.1) ∧
      (∀ r : Fin 15, r ∉ reads.map Prod.snd → reg t r = reg s r) ∧ t.data = s.data := by
  induction reads generalizing s entry with
  | nil =>
    refine ⟨s, .zero s, ?_, ?_, fun _ _ => rfl, rfl⟩
    · simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using pc
    · intro f h
      exact False.elim (List.not_mem_nil h)
  | cons f rest ih =>
    have firstSep := apart f List.mem_cons_self
    have more (g : Field) (inside : g ∈ rest) : g.2 ≠ 13 :=
      apart g (List.mem_cons.mpr (Or.inr inside))
    have nodup : f.2 ∉ rest.map Prod.snd ∧ (rest.map Prod.snd).Nodup := List.nodup_cons.mp distinct
    change Placed code entry (fieldBody wide f ++ body wide rest) at place
    have firstNext : entry + 3 < code.size := by simp only [List.length_cons] at next; omega
    obtain ⟨a, loaded, apc, exactF, frameA, dataA⟩ :=
      load_one wide input f (placed_append_left place) pc firstNext firstSep baseReg retained
    have moreNext : (entry + 3) + 3 * rest.length < code.size := by
      simp only [List.length_cons] at next
      omega
    obtain ⟨t, tail, loc, exactRest, stable, dataT⟩ :=
      ih nodup.2 more (placed_append_right place) apc moreNext (by rw [frameA 13 firstSep.symm, baseReg])
    have total : 3 + 3 * rest.length = 3 * (f :: rest).length := by simp only [List.length_cons]; omega
    refine ⟨t, total ▸ loaded.append tail, ?_, ?_, ?_, dataT.trans dataA⟩
    · change t.pc = entry + 3 * (f :: rest).length
      change t.pc = entry + 3 + 3 * rest.length at loc
      rw [loc, Nat.add_assoc, total]
    · intro g inside
      rcases List.mem_cons.mp inside with eq | later
      · subst g
        rw [stable f.2 nodup.1, exactF]
      · exact exactRest g later
    · intro r untouched
      have headNe : r ≠ f.2 := fun eq => untouched (List.mem_cons.mpr (Or.inl eq))
      have tailNe : r ∉ rest.map Prod.snd := fun mem => untouched (List.mem_cons.mpr (Or.inr mem))
      rw [stable r tailNe, frameA r headNe]

theorem load (wide : 11 < 2 ^ bits) (input : Input M) (s : State M)
    {base : Nat} {fields : Fin 12 → Nat} (reads : List Field)
    (distinct : (reads.map Prod.snd).Nodup) (apart : ∀ f ∈ reads, f.2 ≠ 13)
    (regBase : (reg s 13).val = base) (retained : Retained input.words base fields) :
    ∃ t, run (loadPhase (hi := hi) (hw := hw) wide reads).code input (3 * reads.length + 1)
        (Phase.initial s) = some ⟨t, 3 * reads.length + 1⟩ ∧
      (∀ f ∈ reads, (reg t f.2).val = fields f.1) ∧
      (∀ r : Fin 15, r ∉ reads.map Prod.snd → reg t r = reg s r) ∧ t.data = s.data := by
  let phase := loadPhase (hi := hi) (hw := hw) wide reads
  have haltPC : phase.haltPC = 3 * reads.length := body_length wide reads
  obtain ⟨t, path, pc, result, regs, data⟩ :=
    load_body wide input (s := Phase.initial s) reads distinct apart retained
      (placed_of_phase_body (body wide reads) (nonhalt_body wide reads)) rfl
      (by rw [Nat.zero_add, ← haltPC]; exact phase.haltFits) regBase
  have halt : step phase.code input t = some (.halted t) := step_halt_at (by
    rw [pc, Nat.zero_add, ← haltPC]; exact phase.haltAt)
  exact ⟨t, path.halts halt, result, regs, data⟩

end PaperB.StaticLookup.RamLevelDescriptor
