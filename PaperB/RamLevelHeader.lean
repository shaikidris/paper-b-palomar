module

public import PaperB.RamLevelDescriptor
public import PaperB.RamExitSummarySetup

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamLevelDescriptor

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (mkPhase placed_of_phase_body)
open RamProgram.ExitSummaryBuild (storeSeqInstrs nonHalt_storeSeqInstrs run_storeSeq)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The builder supplies the twelve fields in registers 0–11,
    the header address in register 13, and one in register 14. -/
def fieldReg (i : Fin 12) : Fin 15 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

private def sources : List (Fin 15) := (List.finRange 12).map fieldReg

private theorem sources_length : sources.length = 12 := by
  simp [sources]

private theorem sources_get (i : Fin 12) :
    sources[i.val]'(by rw [sources_length]; exact i.isLt) = fieldReg i := by
  simp [sources]

private def writeBody {bits : Nat} : List (Instr bits 15) :=
  storeSeqInstrs 13 14 sources

private theorem writeBody_length : (writeBody (bits := bits)).length = 23 := by
  rfl

def writePhase : Phase M :=
  mkPhase writeBody (nonHalt_storeSeqInstrs 13 14 sources)

theorem run_write (input : Input M) (s : State M) {base : Nat} {fields : Fin 12 → Nat}
    (room : base + 12 ≤ workCap) (wide : base + 12 < 2 ^ bits)
    (address : (reg s 13).val = base) (one : (reg s 14).val = 1)
    (ready : ∀ i : Fin 12, (reg s (fieldReg i)).val = fields i) :
    ∃ t states,
      run (writePhase (hi := hi) (hw := hw)).code input 24 (Phase.initial s) = some ⟨t, 24⟩ ∧
      SuccessfulTrace (writePhase (hi := hi) (hw := hw)).code input (Phase.initial s) states ⟨t, 24⟩ ∧
      tracePeakWords input states = footprint M ∧
      Retained t.data base fields ∧
      (∀ a, a < base ∨ base + 12 ≤ a → t.data[a]? = s.data[a]?) ∧
      (∀ r, r ≠ 13 → reg t r = reg s r) := by
  let phase := writePhase (hi := hi) (hw := hw)
  have haltPC : phase.haltPC = 23 := writeBody_length
  obtain ⟨t, steps, pc, _, regs, frame, wrote⟩ := run_storeSeq (input := input)
    (code := phase.code) 13 14 (by change (13 : Fin 15) ≠ 14; decide) sources 0 base (Phase.initial s)
    (by change ∀ (v : Fin 15), v ∈ sources → v ≠ 13; decide)
    (placed_of_phase_body writeBody (nonHalt_storeSeqInstrs 13 14 sources))
    (by change 0 + phase.haltPC < phase.code.size; simpa only [Nat.zero_add] using phase.haltFits)
    rfl address one (by rw [sources_length]; simpa only [State.data_size] using room)
    (by rwa [sources_length])
  change Steps phase.code input (writeBody (bits := bits)).length (Phase.initial s) t at steps
  rw [writeBody_length] at steps
  have stop : t.pc = phase.haltPC := by
    change t.pc = 0 + (writeBody (bits := bits)).length at pc
    rw [pc, Nat.zero_add, writeBody_length, haltPC]
  have halted := step_halt_at (code := phase.code) (input := input) (s := t)
    (by rw [stop]; exact phase.haltAt)
  have runExact := steps.halts halted
  obtain ⟨states, trace⟩ := run_has_successfulTrace runExact
  refine ⟨t, states, runExact, trace, trace.peak_eq, ?_, ?_, regs⟩
  · intro i
    have proof := wrote i.val (by rw [sources_length]; exact i.isLt)
    rw [sources_get i] at proof
    unfold atCell
    rw [proof]
    exact congrArg some (ready i)
  · intro a outside
    exact frame a (by rwa [sources_length])

end PaperB.StaticLookup.RamLevelDescriptor
