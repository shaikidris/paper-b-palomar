module

public import PaperB.RamLevelDescriptor
public import PaperB.RamBoundaryLevel

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamLevelSetup

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_mov_at)
open RamLadder (atCell placedTwo index_cell_read)
open Machine (Word)
open RamLevelDescriptor (Field Retained)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

theorem agree_regs {s t : State M} (same : s.regs = t.regs) (r : Fin 15) : reg s r = reg t r := by
  change s.regs[r.val]'(by rw [s.regs_size]; exact r.isLt) =
    t.regs[r.val]'(by rw [t.regs_size]; exact r.isLt)
  simp only [same]

private def localFields : List Field := [(0, 1), (1, 0), (2, 9), (3, 10), (4, 11), (5, 12)]
private def missFields : List Field := [(6, 8), (7, 0), (8, 1), (9, 2), (10, 10), (11, 9)]
def hitFields : List Field := [(6, 1)]

private theorem localFields_keep13 (f : Field) (mem : f ∈ localFields) : f.2 ≠ 13 := by
  simp only [localFields, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with eq | eq | eq | eq | eq | eq <;> subst f <;> decide

private theorem missFields_keep13 (f : Field) (mem : f ∈ missFields) : f.2 ≠ 13 := by
  simp only [missFields, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with eq | eq | eq | eq | eq | eq <;> subst f <;> decide

private def firstCode : Program M := #[.add 1 1 3, .loadInput 1 1, .halt]

private def firstPhase : Phase M :=
  Phase.ofLast (firstCode (hi := hi) (hw := hw)) 2 rfl rfl rfl

private theorem read_first (input : Input M) (s : State M) {base vertex position : Nat}
    (baseReg : (reg s 1).val = base) (vertexReg : (reg s 3).val = vertex)
    (cell : atCell input.words (base + vertex) position) :
    ∃ t, run (firstPhase (hi := hi) (hw := hw)).code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      (reg t 1).val = position ∧ (∀ r : Fin 15, r ≠ 1 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := firstCode (hi := hi) (hw := hw)
  have p : Placed code 0 (indexedInputRead 1 1 3) := placedTwo rfl rfl
  obtain ⟨t, steps, pc, read, keep, data⟩ := index_cell_read input (s := Phase.initial s) p rfl
    (by change 2 < 3; decide) baseReg vertexReg cell
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [pc]; rfl)
  exact ⟨t, steps.halts halt, read, keep, data⟩

/-- The first six descriptor slots supply the local probe, including the
    Euler first-visit index. Register 13 remains the descriptor address. -/
def localSetup (wide : 11 < 2 ^ bits) : Phase M :=
  (RamLevelDescriptor.loadPhase (hi := hi) (hw := hw) wide localFields).link
    (firstPhase (hi := hi) (hw := hw))

theorem run_localSetup (wide : 11 < 2 ^ bits) (input : Input M) (s : State M)
    {header vertex position : Nat} {fields : Fin 12 → Nat}
    (base : (reg s 13).val = header) (vertexReg : (reg s 3).val = vertex)
    (retained : Retained input.words header fields)
    (cell : atCell input.words (fields 0 + vertex) position) :
    ∃ t, run (localSetup (hi := hi) (hw := hw) wide).code input 22 (Phase.initial s) = some ⟨t, 22⟩ ∧
      (reg t 0).val = fields 1 ∧ (reg t 1).val = position ∧
      (reg t 9).val = fields 2 ∧ (reg t 10).val = fields 3 ∧
      (reg t 11).val = fields 4 ∧ (reg t 12).val = fields 5 ∧
      reg t 13 = reg s 13 ∧ reg t 14 = reg s 14 ∧ t.data = s.data := by
  obtain ⟨a, read, fieldsA, frameA, dataA⟩ := RamLevelDescriptor.load wide input s localFields
    (by decide) localFields_keep13 base retained
  obtain ⟨b, first, found, frameB, dataB⟩ :=
    read_first input a (fieldsA (0, 1) (by decide))
      (by rw [frameA 3 (by decide), vertexReg]) cell
  let tail := firstPhase (hi := hi) (hw := hw)
  obtain ⟨t, _, regs, data, ran, _, _⟩ :=
    run_linked_pair (RamLevelDescriptor.loadPhase (hi := hi) (hw := hw) wide localFields) tail.code
      (Nat.zero_lt_of_lt tail.haltFits) read first
  refine ⟨t, ran, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, data.trans (dataB.trans dataA)⟩
  · rw [agree_regs regs 0, frameB 0 (by decide)]
    exact fieldsA (1, 0) (by decide)
  · rw [agree_regs regs 1, found]
  · rw [agree_regs regs 9, frameB 9 (by decide)]
    exact fieldsA (2, 9) (by decide)
  · rw [agree_regs regs 10, frameB 10 (by decide)]
    exact fieldsA (3, 10) (by decide)
  · rw [agree_regs regs 11, frameB 11 (by decide)]
    exact fieldsA (4, 11) (by decide)
  · rw [agree_regs regs 12, frameB 12 (by decide)]
    exact fieldsA (5, 12) (by decide)
  · rw [agree_regs regs 13, frameB 13 (by decide), frameA 13 (by decide)]
  · rw [agree_regs regs 14, frameB 14 (by decide), frameA 14 (by decide)]

private def moveCode : Program M := #[.mov 11 10, .mov 4 14, .halt]

private def movePhase : Phase M :=
  Phase.ofLast (moveCode (hi := hi) (hw := hw)) 2 rfl rfl rfl

private theorem copy_coordinates (input : Input M) (s : State M) :
    ∃ t, run (movePhase (hi := hi) (hw := hw)).code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      reg t 11 = reg s 10 ∧ reg t 4 = reg s 14 ∧
      (∀ r : Fin 15, r ≠ 11 → r ≠ 4 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := moveCode (hi := hi) (hw := hw)
  obtain ⟨a, start, apc, startCopy, keepA, dataA⟩ := step_mov_at (input := input)
    (code := code) (s := Phase.initial s) (d := 11) (src := 10) rfl (by change 1 < 3; decide)
  change a.pc = 1 at apc
  obtain ⟨t, level, tpc, levelCopy, keepT, dataT⟩ := step_mov_at (input := input)
    (code := code) (s := a) (d := 4) (src := 14) (by rw [apc]; rfl) (by rw [apc]; change 2 < 3; decide)
  have finish : step code input t = some (.halted t) := step_halt_at (by rw [tpc, apc]; rfl)
  exact ⟨t, (Steps.cons start (.cons level (.zero t))).halts finish,
    (keepT 11 (by decide)).trans startCopy, levelCopy.trans (keepA 14 (by decide)),
    fun r first second => (keepT r second).trans (keepA r first), dataT.trans dataA⟩

/-- On a miss, load the boundary addresses after saving the block start
    and target in the register convention of the sampled reader. -/
def missSetup (wide : 11 < 2 ^ bits) : Phase M :=
  (movePhase (hi := hi) (hw := hw)).link (RamLevelDescriptor.loadPhase (hi := hi) (hw := hw) wide missFields)

theorem run_missSetup (wide : 11 < 2 ^ bits) (input : Input M) (s : State M)
    {header lo k h : Nat} {fields : Fin 12 → Nat}
    (base : (reg s 13).val = header) (start : (reg s 10).val = lo)
    (block : (reg s 12).val = k) (level : (reg s 14).val = h)
    (retained : Retained input.words header fields) :
    ∃ t, run (missSetup (hi := hi) (hw := hw) wide).code input 22 (Phase.initial s) = some ⟨t, 22⟩ ∧
      RamBoundaryLevel.BoundaryArgs (fields 6) (fields 8) (fields 10) (fields 11) lo k h t ∧
      (reg t 0).val = fields 7 ∧ (reg t 2).val = fields 9 ∧ t.data = s.data := by
  obtain ⟨a, move, loA, hA, frameA, dataA⟩ := copy_coordinates input s
  obtain ⟨b, loaded, values, frame, dataB⟩ := RamLevelDescriptor.load wide input a missFields
    (by decide) missFields_keep13 (by rw [frameA 13 (by decide) (by decide), base]) retained
  let tail := RamLevelDescriptor.loadPhase (hi := hi) (hw := hw) wide missFields
  obtain ⟨t, _, regs, data, ran, _, _⟩ :=
    run_linked_pair (movePhase (hi := hi) (hw := hw)) tail.code
      (Nat.zero_lt_of_lt tail.haltFits) move loaded
  refine ⟨t, ran, ?_, ?_, ?_, data.trans (dataB.trans dataA)⟩
  · constructor
    · rw [agree_regs regs 8]; exact values (6, 8) (by decide)
    · rw [agree_regs regs 1]; exact values (8, 1) (by decide)
    · rw [agree_regs regs 10]; exact values (10, 10) (by decide)
    · rw [agree_regs regs 9]; exact values (11, 9) (by decide)
    · rw [agree_regs regs 11, frame 11 (by decide), loA, start]
    · rw [agree_regs regs 12, frame 12 (by decide), frameA 12 (by decide) (by decide), block]
    · rw [agree_regs regs 4, frame 4 (by decide), hA, level]
  · rw [agree_regs regs 0]; exact values (7, 0) (by decide)
  · rw [agree_regs regs 2]; exact values (9, 2) (by decide)

def hitSetup (wide : 11 < 2 ^ bits) : Phase M :=
  RamLevelDescriptor.loadPhase (hi := hi) (hw := hw) wide hitFields

theorem run_hitSetup (wide : 11 < 2 ^ bits) (input : Input M) (s : State M)
    {header : Nat} {fields : Fin 12 → Nat}
    (base : (reg s 13).val = header) (retained : Retained input.words header fields) :
    ∃ t, run (hitSetup (hi := hi) (hw := hw) wide).code input 4 (Phase.initial s) = some ⟨t, 4⟩ ∧
      (reg t 1).val = fields 6 ∧ reg t 0 = reg s 0 ∧ reg t 10 = reg s 10 ∧ t.data = s.data := by
  obtain ⟨t, ran, values, frame, data⟩ :=
    RamLevelDescriptor.load wide input s hitFields (by decide) (by
      intro f mem
      have eq : f = (6, 1) := List.mem_singleton.mp mem
      subst f
      decide) base retained
  exact ⟨t, ran, values (6, 1) (by decide), frame 0 (by decide), frame 10 (by decide), data⟩

end PaperB.StaticLookup.RamLevelSetup
