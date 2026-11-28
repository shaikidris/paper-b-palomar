module

public import PaperB.StaticSparseMinimum
public import PaperB.RamForestSweepBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerSelectMinimum

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Select a smaller Euler depth from the incumbent in register 9 and
the candidate in register 0. Equal depths keep the incumbent. -/
private def selectCode : Program M :=
  #[.add 3 14 9, .loadInput 3 3, .add 4 14 0, .loadInput 4 4, .branchLt 4 3 6 5, .mov 0 9, .halt]

def selectPhase : Phase M :=
  Phase.ofLast (selectCode (hi := hi) (hw := hw)) 6 rfl rfl rfl

private theorem depthRead (input : Input M) {pc source pos value : Nat} {dst idx : Fin 15}
    {s : State M} (codeAt : s.pc = pc)
    (atCode : Placed (selectCode (hi := hi) (hw := hw)) pc (indexedInputRead dst 14 idx))
    (next : pc + 2 < 7) (base : (reg s 14).val = source) (index : (reg s idx).val = pos)
    (cell : (input.words[source + pos]?).map Fin.val = some value) :
    ∃ t, Steps (selectCode (hi := hi) (hw := hw)) input 2 s t ∧ t.pc = pc + 2 ∧
      (reg t dst).val = value ∧ (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  have fit : source + pos < inputCap := by
    obtain ⟨w, read, _⟩ := word_mem_eq_of_map_val cell
    have f := (Array.getElem?_eq_some_iff.mp read).1
    rwa [input.size_eq] at f
  obtain ⟨t, path, tpc, result, keep, data⟩ :=
    indexedInputRead_steps (input := input) atCode codeAt next (by
      change (reg s 14).val + (reg s idx).val < inputCap
      rw [base, index]
      exact fit)
  rw [base, index] at result
  exact ⟨t, path, tpc, Option.some.inj ((congrArg (Option.map Fin.val) result).trans cell), keep, data⟩

abbrev callerRegister (r : Fin 15) : Prop := r ≠ 0 ∧ r ≠ 3 ∧ r ≠ 4

theorem run_selectPhase (input : Input M) {n : Nat} (values : Fin n → Nat)
    (left right : Fin n) (source : Nat) (s : State M)
    (depthBase : (reg s 14).val = source) (prior : (reg s 9).val = left.val)
    (candidate : (reg s 0).val = right.val)
    (depths : ∀ i : Fin n, (input.words[source + i.val]?).map Fin.val = some (values i)) :
    ∃ t work, work ≤ 7 ∧ run (selectPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t 0).val = (smallerIndex values left right).val ∧
      t.data = s.data ∧ (∀ r, callerRegister r → reg t r = reg s r) := by
  let code := selectCode (hi := hi) (hw := hw)
  have first : Placed code 0 (indexedInputRead 3 14 9) := by
    intro j op found
    have fits := (List.getElem?_eq_some_iff.mp found).1
    change j < 2 at fits
    have two : j = 0 ∨ j = 1 := by omega
    rcases two with rfl | rfl <;> exact found
  have second : Placed code 2 (indexedInputRead 4 14 0) := by
    intro j op found
    have fits := (List.getElem?_eq_some_iff.mp found).1
    change j < 2 at fits
    have two : j = 0 ∨ j = 1 := by omega
    rcases two with rfl | rfl <;> exact found
  obtain ⟨a, readLeft, apc, lv, keepA, dataA⟩ :=
    depthRead input (s := Phase.initial s) (pc := 0) (dst := 3) (idx := 9) rfl first (by decide) depthBase prior (depths left)
  obtain ⟨b, readRight, bpc, rv, keepB, dataB⟩ :=
    depthRead input (pc := 2) (dst := 4) (idx := 0) apc second (by decide) (by rw [keepA 14 (show (14 : Fin 15) ≠ 3 by decide)]; exact depthBase)
      (by rw [keepA 0 (show (0 : Fin 15) ≠ 3 by decide)]; exact candidate) (depths right)
  have leftB : (reg b 3).val = values left := by rw [keepB 3 (show (3 : Fin 15) ≠ 4 by decide), lv]
  have keepRead (r : Fin 15) (not3 : r ≠ 3) (not4 : r ≠ 4) : reg b r = reg s r :=
    (keepB r not4).trans (keepA r not3)
  have leftPointer : (reg b 9).val = left.val := by rw [keepRead 9 (by decide) (by decide), prior]
  have rightPointer : (reg b 0).val = right.val := by rw [keepRead 0 (by decide) (by decide), candidate]
  obtain ⟨t, selectWork, tail, bound, pc, out, data, kept⟩ :
      ∃ t work, Steps code input work b t ∧ work ≤ 2 ∧ t.pc = 6 ∧
        (reg t 0).val = (smallerIndex values left right).val ∧ t.data = b.data ∧
        (∀ r : Fin 15, r ≠ 0 → reg t r = reg b r) := by
    by_cases takeRight : values right < values left
    · obtain ⟨t, go, loc, keep, frame⟩ := step_branchLt_true (input := input) (code := code)
        (s := b) (x := 4) (y := 3) (yesPC := 6) (noPC := 5)
        (by rw [bpc]; rfl) (by rw [rv, leftB]; exact takeRight) (by change 6 < 7; decide)
      exact ⟨t, 1, .cons go (.zero t), by decide, loc,
        by rw [keep 0, rightPointer, smallerIndex, ite_eq_right (Nat.not_le_of_gt takeRight)],
        frame, fun r _ => keep r⟩
    · obtain ⟨c, go, cpc, keepC, frameC⟩ := step_branchLt_false (input := input) (code := code)
        (s := b) (x := 4) (y := 3) (yesPC := 6) (noPC := 5)
        (by rw [bpc]; rfl) (by rw [rv, leftB]; exact Nat.le_of_not_gt takeRight) (by change 5 < 7; decide)
      obtain ⟨t, move, tpc, picked, keep, frame⟩ := step_mov_at (input := input) (code := code)
        (s := c) (d := 0) (src := 9) (by rw [cpc]; rfl) (by rw [cpc]; change 6 < 7; decide)
      exact ⟨t, 2, .cons go (.cons move (.zero t)), Nat.le_refl _, by rw [tpc, cpc],
        by rw [picked, keepC 9, leftPointer, smallerIndex, ite_eq_left (Nat.le_of_not_gt takeRight)],
        frame.trans frameC, fun r h => (keep r h).trans (keepC r)⟩
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [pc]; rfl)
  exact ⟨t, 2 + 2 + selectWork + 1, by omega, ((readLeft.append readRight).append tail).halts halt,
    out, data.trans (dataB.trans dataA), fun r h => (kept r h.1).trans (keepRead r h.2.1 h.2.2)⟩

end PaperB.StaticLookup.RamEulerSelectMinimum
