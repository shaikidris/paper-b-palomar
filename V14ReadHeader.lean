module

public import PaperB.RamDagReachSetup
public import PaperB.RamForestPhaseLink

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14ReadHeader

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamDagReach (layout16 RawDagInput step_imm16 step_loadInput16)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout16 bits inputCap workCap hi hw

/-- This literal five-instruction program reads the two array dimensions
from the immutable outgoing-CSR header. -/
def code (wide : 1 < 2 ^ bits) : Program L :=
  #[.imm 2 ⟨0, Nat.zero_lt_of_lt wide⟩, .loadInput 0 2,
    .imm 2 ⟨1, wide⟩, .loadInput 1 2, .halt]

private theorem wordAt_of_val {entry : Option (Word bits)} {value : Nat}
    (found : entry.map Fin.val = some value) :
    ∃ w, entry = some w ∧ w.val = value := by
  cases entry with
  | none => cases found
  | some w => exact ⟨w, rfl, Option.some.inj found⟩

/-- The trace charges both header reads and preserves the entire work arena. -/
theorem run_header (wide : 1 < 2 ^ bits)
    (input : Input L) {g : Digraph} {r : Fin g.vertexCount} (raw : RawDagInput input g r)
    (s : State L) :
    ∃ t states, run (code wide) input 5 (Phase.initial s) = some ⟨t, 5⟩ ∧
      SuccessfulTrace (code wide) input (Phase.initial s) states ⟨t, 5⟩ ∧
      tracePeakWords input states = footprint L ∧
      (reg t 0).val = g.vertexCount ∧ (reg t 1).val = g.arcCount ∧ t.data = s.data := by
  let program : Program L := code wide
  let zero : Word bits := ⟨0, Nat.zero_lt_of_lt wide⟩
  let one : Word bits := ⟨1, wide⟩
  obtain ⟨nWord, nAt, hn⟩ := wordAt_of_val raw.hdr_n
  obtain ⟨mWord, mAt, hm⟩ := wordAt_of_val raw.hdr_m
  obtain ⟨a, sa, pa, va, _, ma⟩ := step_imm16 (code := program) (input := input)
    (s := Phase.initial s) (d := 2) (w := zero) rfl (by change 1 < 5; decide)
  change a.pc = 1 at pa
  have loadN : program[a.pc]? = some (.loadInput 0 2) := by rw [pa]; rfl
  obtain ⟨b, ab, pb, vb, _, mb⟩ := step_loadInput16 (code := program) (input := input)
    (s := a) (d := 0) (a := 2) loadN
    (by rw [pa]; change 2 < 5; decide) (by rw [va]; exact nAt)
  have pb2 : b.pc = 2 := by rw [pb, pa]
  have setOne : program[b.pc]? = some (.imm 2 one) := by rw [pb2]; rfl
  obtain ⟨c, bc, pc, vc, carryN, mc⟩ := step_imm16 (code := program) (input := input)
    (s := b) (d := 2) (w := one) setOne (by rw [pb2]; change 3 < 5; decide)
  have pc3 : c.pc = 3 := by rw [pc, pb2]
  have loadM : program[c.pc]? = some (.loadInput 1 2) := by rw [pc3]; rfl
  obtain ⟨t, ct, pt, vt, keepN, mt⟩ := step_loadInput16 (code := program) (input := input)
    (s := c) (d := 1) (a := 2) loadM
    (by rw [pc3]; change 4 < 5; decide) (by rw [vc]; exact mAt)
  have pt4 : t.pc = 4 := by rw [pt, pc3]
  have stop : step program input t = some (.halted t) := by simp only [step, pt4]; rfl
  have ran := (Steps.cons sa (Steps.cons ab (Steps.cons bc (Steps.cons ct (Steps.zero t))))).halts stop
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  have readN : reg t 0 = nWord := (keepN 0 (by decide)).trans ((carryN 0 (by decide)).trans vb)
  exact ⟨t, states, ran, trace, trace.peak_eq, (congrArg Fin.val readN).trans hn,
    (congrArg Fin.val vt).trans hm, mt.trans (mc.trans (mb.trans ma))⟩

end PaperB.RamV14ReadHeader

#print axioms PaperB.RamV14ReadHeader.run_header
