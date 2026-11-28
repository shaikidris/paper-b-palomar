module

public import PaperB.RamEulerMiddleQuery

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerMiddleGuard

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def scratchCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 7 0, .loadData 7 7, .imm 8 ⟨1, wide⟩, .add 7 7 8, .halt]

def scratchPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (scratchCode (hi := hi) (hw := hw) wide) 4 rfl rfl rfl

/-- Turn the saved left position-cell address into the first possible
middle cell. The right endpoint address and incumbent are preserved. -/
theorem run_scratchPhase (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (leftCell : Nat) (scratch : 0 < workCap)
    (saved : (s.data[0]?).map Fin.val = some leftCell) (fits : leftCell + 1 < 2 ^ bits) :
    ∃ t, run (scratchPhase (hi := hi) (hw := hw) wide).code input 5 (Phase.initial s) = some ⟨t, 5⟩ ∧
      (reg t 7).val = leftCell + 1 ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 7 → r ≠ 8 → reg t r = reg s r) := by
  let code := scratchCode (hi := hi) (hw := hw) wide
  obtain ⟨a, ini, apc, zero, keepA, dataA⟩ := step_imm_at (input := input)
    (code := code) (s := Phase.initial s) (d := 7) (w := 0) rfl (by change 1 < 5; decide)
  have addr : (reg a 7).val = 0 := by rw [zero]; rfl
  obtain ⟨b, read, bpc, cell, keepB, dataB⟩ := step_loadData_reg (input := input)
    (code := code) (s := a) (dst := 7) (addrReg := 7) (by rw [apc]; rfl) (by rw [apc]; change 2 < 5; decide)
    (by rw [addr]; exact scratch) (by rw [addr, dataA]; exact saved)
  obtain ⟨c, imm, cpc, one, keepC, dataC⟩ := step_imm_at (input := input)
    (code := code) (s := b) (d := 8) (w := ⟨1, wide⟩)
    (by rw [bpc, apc]; rfl) (by rw [bpc, apc]; change 3 < 5; decide)
  obtain ⟨t, add, tpc, sum, keepT, dataT⟩ := step_add15_at (input := input)
    (code := code) (s := c) (d := 7) (lhs := 7) (rhs := 8)
    (by rw [cpc, bpc, apc]; rfl) (by rw [cpc, bpc, apc]; change 4 < 5; decide)
  have fit : (reg c 7).val + (reg c 8).val < 2 ^ bits := by
    rw [keepC 7 (by decide), cell, one]
    exact fits
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc, cpc, bpc, apc]; rfl)
  exact ⟨t, (Steps.cons ini (.cons read (.cons imm (.cons add (.zero t))))).halts halt,
    by rw [sum, WordOps.add_no_wrap _ _ fit, keepC 7 (by decide), cell, one],
    dataT.trans (dataC.trans (dataB.trans dataA)), fun r h₇ h₈ =>
      (keepT r h₇).trans ((keepC r h₈).trans ((keepB r h₇).trans (keepA r h₇)))⟩

private def exitPC (wide : 1 < 2 ^ bits) : Nat :=
  1 + (RamEulerMiddleQuery.middlePhase (hi := hi) (hw := hw) wide).code.size

private def guardCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.branchLt 7 6 1 (exitPC (hi := hi) (hw := hw) wide)] ++
    (RamEulerMiddleQuery.middlePhase (hi := hi) (hw := hw) wide).code.map
      (mapHaltToGoto 1 (exitPC (hi := hi) (hw := hw) wide)) ++ #[.halt]

private theorem preExit_size (wide : 1 < 2 ^ bits) :
    ((#[.branchLt 7 6 1 (exitPC (hi := hi) (hw := hw) wide)] : Program M) ++
      (RamEulerMiddleQuery.middlePhase (hi := hi) (hw := hw) wide).code.map
        (mapHaltToGoto 1 (exitPC (hi := hi) (hw := hw) wide))).size =
    exitPC (hi := hi) (hw := hw) wide := by simp [exitPC]

private theorem guard_size (wide : 1 < 2 ^ bits) :
    (guardCode (hi := hi) (hw := hw) wide).size = exitPC (hi := hi) (hw := hw) wide + 1 := by
  unfold guardCode
  rw [Array.size_append, preExit_size]
  rfl

private theorem fetchGuard (wide : 1 < 2 ^ bits) :
    (guardCode (hi := hi) (hw := hw) wide)[0]? = some (.branchLt 7 6 1 (exitPC (hi := hi) (hw := hw) wide)) := by
  unfold guardCode
  rw [Array.getElem?_append_left (by rw [preExit_size]; unfold exitPC; omega), Array.getElem?_append_left (by change 0 < 1; decide)]
  rfl

private theorem fetchExit (wide : 1 < 2 ^ bits) :
    (guardCode (hi := hi) (hw := hw) wide)[exitPC (hi := hi) (hw := hw) wide]? = some .halt := by
  unfold guardCode
  rw [Array.getElem?_append_right (by rw [preExit_size]; exact Nat.le_refl _), preExit_size, Nat.sub_self]
  rfl

private theorem fetchWorker (wide : 1 < 2 ^ bits) (j : Nat) (op : Instr bits 15)
    (fetch : (RamEulerMiddleQuery.middlePhase (hi := hi) (hw := hw) wide).code[j]? = some op) :
    (guardCode (hi := hi) (hw := hw) wide)[1 + j]? =
      some (mapHaltToGoto 1 (exitPC (hi := hi) (hw := hw) wide) op) := by
  have fit := (Array.getElem?_eq_some_iff.mp fetch).1
  unfold guardCode
  rw [Array.getElem?_append_left (by rw [preExit_size]; unfold exitPC; omega),
    Array.getElem?_append_right (by change 1 ≤ 1 + j; omega)]
  rw [show 1 + j - (#[.branchLt 7 6 1 (exitPC (hi := hi) (hw := hw) wide)] : Program M).size = j by
    change 1 + j - 1 = j
    omega]
  rw [Array.getElem?_map, fetch]
  rfl

/-- The empty middle goes directly to the only actual halt. The
nonempty middle calls the macro worker before reaching that halt. -/
def guardPhase (wide : 1 < 2 ^ bits) : Phase M where
  code := guardCode wide
  haltPC := exitPC wide
  haltFits := by rw [guard_size wide]; omega
  haltAt := fetchExit wide
  uniqueHalt := by
    intro j got
    have fit := (Array.getElem?_eq_some_iff.mp got).1
    rw [guard_size wide] at fit
    by_cases final : j = exitPC (hi := hi) (hw := hw) wide
    · exact final
    by_cases zero : j = 0
    · rw [zero, fetchGuard wide] at got
      cases got
    · let worker := RamEulerMiddleQuery.middlePhase (hi := hi) (hw := hw) wide
      have inside : j - 1 < worker.code.size := by
        change j - 1 < (RamEulerMiddleQuery.middlePhase (hi := hi) (hw := hw) wide).code.size
        unfold exitPC at fit final
        omega
      have read : worker.code[j - 1]? = some worker.code[j - 1] := Array.getElem?_eq_getElem inside
      have relocated := fetchWorker wide (j - 1) worker.code[j - 1] read
      rw [show 1 + (j - 1) = j by omega, got] at relocated
      have impossible := Option.some.inj relocated
      generalize worker.code[j - 1] = op at impossible
      cases op <;> cases impossible

theorem run_empty (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (empty : (reg s 6).val ≤ (reg s 7).val) :
    ∃ t, run (guardPhase (hi := hi) (hw := hw) wide).code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      (∀ r : Fin 15, reg t r = reg s r) ∧ t.data = s.data := by
  let code := guardCode (hi := hi) (hw := hw) wide
  obtain ⟨t, skip, tpc, keep, data⟩ := step_branchLt_false (input := input) (code := code)
    (s := Phase.initial s) (x := 7) (y := 6) (yesPC := 1) (noPC := exitPC wide)
    (fetchGuard wide) empty (by rw [guard_size wide]; omega)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; exact fetchExit wide)
  exact ⟨t, (Steps.cons skip (.zero t)).halts halt, keep, data⟩

theorem run_nonempty (wide : 1 < 2 ^ bits) (input : Input M) {s u : State M} {work : Nat}
    (nonempty : (reg s 7).val < (reg s 6).val)
    (middle : run (RamEulerMiddleQuery.middlePhase (hi := hi) (hw := hw) wide).code input work
      (Phase.initial s) = some ⟨u, work⟩) :
    ∃ t, run (guardPhase (hi := hi) (hw := hw) wide).code input (work + 2) (Phase.initial s) =
      some ⟨t, work + 2⟩ ∧ t.regs = u.regs ∧ t.data = u.data := by
  let code := guardCode (hi := hi) (hw := hw) wide
  let exit := exitPC (hi := hi) (hw := hw) wide
  let start := Phase.initial s
  have inside : 1 < code.size := by
    rw [guard_size wide]
    unfold exitPC
    omega
  have test : WordOps.ltb (reg start 7) (reg start 6) = true :=
    (WordOps.ltb_eq_true _ _).mpr nonempty
  have enter : step code input start = some (.next (relocateStatePC 1 start)) := by
    have possible : (if WordOps.ltb (reg start 7) (reg start 6) then 1 else exit) < code.size := by
      rw [test]
      exact inside
    have jump := step_branchLt_at (input := input) (s := start) (x := 7) (y := 6)
      (fetchGuard wide) possible
    rw [test, ite_eq_left (rfl : true = true)] at jump
    exact jump
  let t : State M := {u with pc := exit}
  have body : Steps code input work (relocateStatePC 1 start) t :=
    linked_return_of_halt_map (entry := 1) (ret := exit) middle (fetchWorker wide)
      (by rw [guard_size wide]; omega)
  have halt : step code input t = some (.halted t) := step_halt_at (fetchExit wide)
  exact ⟨t, (Steps.cons enter body).halts halt, rfl, rfl⟩

end PaperB.StaticLookup.RamEulerMiddleGuard
