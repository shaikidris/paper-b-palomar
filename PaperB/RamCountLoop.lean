module

public import PaperB.RamForestSweepBase
public import PaperB.RamForestPhaseLink

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.CountLoop

open PaperB.RamProgram PaperB.RamProgram.FixedROM
open Sweep (mapHaltToGoto linked_return_of_halt_map step_branchLt_true step_branchLt_false)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def exitPc (body : Phase M) : Nat := 1 + body.code.size

private def front (body : Phase M) (x y : Fin 15) : Program M :=
  #[.branchLt x y 1 (exitPc body)] ++ body.code.map (mapHaltToGoto 1 0)

def code (body : Phase M) (x y : Fin 15) : Program M :=
  front body x y ++ #[.halt]

private theorem frontSize (body : Phase M) (x y : Fin 15) :
    (front body x y).size = exitPc body := by simp [front, exitPc]

private theorem codeSize (body : Phase M) (x y : Fin 15) :
    (code body x y).size = exitPc body + 1 := by
  rw [code, Array.size_append, frontSize]
  rfl

private theorem guardAt (body : Phase M) (x y : Fin 15) :
    (code body x y)[0]? = some (.branchLt x y 1 (exitPc body)) := by
  unfold code front
  rw [Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by change 0 < 1; decide)]
  rfl

private theorem haltAt (body : Phase M) (x y : Fin 15) :
    (code body x y)[exitPc body]? = some .halt := by
  unfold code
  rw [Array.getElem?_append_right (by rw [frontSize]; omega), frontSize, Nat.sub_self]
  rfl

private theorem fetch (body : Phase M) (x y : Fin 15) (j : Nat) (op : Instr bits 15)
    (atJ : body.code[j]? = some op) :
    (code body x y)[1 + j]? = some (mapHaltToGoto 1 0 op) := by
  have fit := (Array.getElem?_eq_some_iff.mp atJ).1
  unfold code
  rw [Array.getElem?_append_left (by rw [frontSize]; unfold exitPc; omega)]
  unfold front
  rw [Array.getElem?_append_right (by change 1 ≤ 1+j; omega)]
  change (body.code.map (mapHaltToGoto 1 0))[1+j-1]? = _
  rw [Nat.add_sub_cancel_left, Array.getElem?_map, atJ]
  rfl

/-- Run a returning body while the guard holds. The only additional
work is one guard per iteration and the final guard and halt. -/
def phase (body : Phase M) (x y : Fin 15) : Phase M :=
  Phase.ofLast (code body x y) (exitPc body) (codeSize body x y) (haltAt body x y) (by
    have take : (front body x y).toList.length = exitPc body := by
      rw [Array.length_toList, frontSize]
    change ((front body x y ++ #[Instr.halt]).toList.take _).all _ = true
    rw [Array.toList_append, ← take, List.take_left]
    unfold front
    rw [Array.toList_append, List.all_append]
    change (true && _) = true
    rw [Bool.true_and]
    apply List.all_eq_true.mpr
    intro op mem
    rw [Array.toList_map] at mem
    obtain ⟨raw, _, rfl⟩ := List.mem_map.mp mem
    cases raw <;> rfl)

structure Invariant (body : Phase M) (x y : Fin 15) (input : Input M)
    (limit budget : Nat) (P : Nat → State M → Prop) : Prop where
  frame : ∀ {i s t}, (∀ r, reg t r = reg s r) → t.data = s.data → P i s → P i t
  enter : ∀ {i s}, i < limit → P i s → (reg s x).val < (reg s y).val
  done : ∀ {s}, P limit s → (reg s y).val ≤ (reg s x).val
  worker : ∀ {i s}, i < limit → P i s →
    ∃ t work, work ≤ budget ∧
      run body.code input work (Phase.initial s) = some ⟨t, work⟩ ∧ P (i+1) t

private theorem run_remaining {body : Phase M} {x y : Fin 15} {input : Input M}
    {limit budget : Nat} {P : Nat → State M → Prop}
    (I : Invariant body x y input limit budget P)
    (remaining : Nat) {i : Nat} {s : State M} (ends : i + remaining = limit)
    (pc : s.pc = 0) (inv : P i s) :
    ∃ t work, work ≤ (budget + 1) * remaining + 2 ∧
      run (code body x y) input work s = some ⟨t, work⟩ ∧ P limit t := by
  induction remaining generalizing i s with
  | zero =>
    have done : i = limit := by omega
    subst i
    obtain ⟨t, took, atHalt, regs, mem⟩ :=
      step_branchLt_false (input := input) (code := code body x y)
        (s := s) (x := x) (y := y) (yesPC := 1) (noPC := exitPc body)
        (by rw [pc]; exact guardAt body x y) (I.done inv) (by rw [codeSize]; omega)
    have halt := step_halt_at (input := input) (s := t) (by rw [atHalt]; exact haltAt body x y)
    exact ⟨t, 2, by simp, (Steps.cons took (.zero t)).halts halt, I.frame regs mem inv⟩
  | succ rem ih =>
    have inside : i < limit := by omega
    obtain ⟨a, took, atBody, regs, mem⟩ :=
      step_branchLt_true (input := input) (code := code body x y)
        (s := s) (x := x) (y := y) (yesPC := 1) (noPC := exitPc body)
        (by rw [pc]; exact guardAt body x y) (I.enter inside inv)
        (by rw [codeSize]; have := body.haltFits; unfold exitPc; omega)
    obtain ⟨b, w, cw, ran, state⟩ := I.worker inside (I.frame regs mem inv)
    let next : State M := {b with pc := 0}
    have bodySteps : Steps (code body x y) input w (relocateStatePC 1 (Phase.initial a)) next :=
      linked_return_of_halt_map ran (fetch body x y) (by rw [codeSize]; omega)
    have atStart : relocateStatePC 1 (Phase.initial a) = a := by
      change {a with pc := 1} = a
      rw [← atBody]
    rw [atStart] at bodySteps
    have nextInv : P (i+1) next := I.frame (s := b) (t := next) (fun _ => rfl) rfl state
    obtain ⟨t, tail, cTail, ranTail, finished⟩ :=
      ih (s := next) (i := i+1) (by omega) rfl nextInv
    refine ⟨t, 1+w+tail, ?_, ((Steps.cons took (.zero _)).append bodySteps).thenRun ranTail, finished⟩
    rw [Nat.mul_succ]
    omega

theorem run_phase {body : Phase M} {x y : Fin 15} {input : Input M}
    {limit budget : Nat} {P : Nat → State M → Prop}
    (I : Invariant body x y input limit budget P) (s : State M) (ready : P 0 s) :
    ∃ t work states, work ≤ (budget + 1) * limit + 2 ∧
      run (phase body x y).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (phase body x y).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ P limit t := by
  have entry : P 0 (Phase.initial s) := I.frame (s := s) (t := Phase.initial s) (fun _ => rfl) rfl ready
  obtain ⟨t, work, charge, ran, final⟩ :=
    run_remaining I limit (s := Phase.initial s) (i := 0) (by simp) rfl entry
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  exact ⟨t, work, states, charge, ran, trace, trace.peak_eq, final⟩

end PaperB.RamForestProgram.CountLoop
