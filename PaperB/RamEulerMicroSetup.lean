module

public import PaperB.RamEulerOwnerLookup

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerMicroSetup

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Clip the query range to the current block, then put the resulting
offsets, shape and block start in the micro reader's argument registers.
Registers 10–12 hold the query endpoints and the microtable base. -/
private def setupCode : Program M :=
  #[.mov 0 12, .branchLt 10 3 2 4, .imm 2 0, .goto 5, .sub 2 10 3,
    .branchLt 4 11 6 8, .sub 7 4 3, .goto 9, .sub 7 11 3,
    .mov 1 5, .mov 4 3, .mov 3 7, .halt]

def setupPhase : Phase M :=
  Phase.ofLast (setupCode (hi := hi) (hw := hw)) 12 rfl rfl rfl

private theorem subSetup (input : Input M) {s : State M}
    {pc x y : Nat} {d a b : Fin 15} (loc : s.pc = pc)
    (fetch : (setupCode (hi := hi) (hw := hw))[pc]? = some (.sub d a b))
    (next : pc + 1 < 13) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (le : y ≤ x) :
    ∃ t, step (setupCode (hi := hi) (hw := hw)) input s = some (.next t) ∧
      t.pc = pc + 1 ∧ (reg t d).val = x - y ∧
      (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, op, tpc, diff, keep, data⟩ := step_sub15_at (input := input)
    (code := setupCode (hi := hi) (hw := hw)) (s := s) (d := d) (lhs := a) (rhs := b)
    (loc.symm ▸ fetch) (by rw [loc]; exact next)
  have cap : (reg s b).val ≤ (reg s a).val := by rwa [left, right]
  exact ⟨t, op, tpc.trans (congrArg (· + 1) loc), by rw [diff, sub_val_exact cap, left, right], keep, data⟩

private theorem clipLeft (input : Input M) {s : State M} {start lo : Nat}
    (pc : s.pc = 1) (startReg : (reg s 3).val = start) (leftReg : (reg s 10).val = lo) :
    ∃ t work, work ≤ 3 ∧ Steps (setupCode (hi := hi) (hw := hw)) input work s t ∧
      t.pc = 5 ∧ (reg t 2).val = max lo start - start ∧
      (∀ r : Fin 15, r ≠ 2 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := setupCode (hi := hi) (hw := hw)
  have size : code.size = 13 := rfl
  by_cases below : lo < start
  · obtain ⟨u, branch, upc, keepU, frameU⟩ := step_branchLt_true (input := input) (code := code)
      (s := s) (x := 10) (y := 3) (yesPC := 2) (noPC := 4)
      (by rw [pc]; rfl) (by rw [leftReg, startReg]; exact below) (by rw [size]; decide)
    obtain ⟨v, zero, vpc, offset, keepV, frameV⟩ :=
      step_imm_at (input := input) (code := code) (s := u) (d := 2) (w := 0)
        (by rw [upc]; rfl) (by rw [upc, size]; decide)
    let t : State M := {v with pc := 5}
    have jump : step code input v = some (.next t) :=
      step_goto_at (by rw [vpc, upc]; rfl) (by rw [size]; decide)
    exact ⟨t, 3, Nat.le_refl _, .cons branch (.cons zero (.cons jump (.zero t))), rfl,
      by change (reg v 2).val = _; rw [offset, Nat.max_eq_right (Nat.le_of_lt below), Nat.sub_self]; rfl,
      fun r h => (keepV r h).trans (keepU r), frameV.trans frameU⟩
  · have le : start ≤ lo := Nat.le_of_not_gt below
    obtain ⟨u, branch, upc, keepU, frameU⟩ := step_branchLt_false (input := input) (code := code)
      (s := s) (x := 10) (y := 3) (yesPC := 2) (noPC := 4)
      (by rw [pc]; rfl) (by rw [leftReg, startReg]; exact le) (by rw [size]; decide)
    obtain ⟨t, subtract, tpc, offset, keepT, frameT⟩ :=
      subSetup input upc rfl (by decide) (by rw [keepU 10, leftReg]) (by rw [keepU 3, startReg]) le
    exact ⟨t, 2, by decide, .cons branch (.cons subtract (.zero t)), tpc,
      by rw [offset, Nat.max_eq_left le], fun r h => (keepT r h).trans (keepU r), frameT.trans frameU⟩

private theorem clipRight (input : Input M) {s : State M} {start last hiPos : Nat}
    (pc : s.pc = 5) (startReg : (reg s 3).val = start) (stopReg : (reg s 4).val = last)
    (rightReg : (reg s 11).val = hiPos) (fitsLast : start ≤ last) (fitsRight : start ≤ hiPos) :
    ∃ t work, work ≤ 3 ∧ Steps (setupCode (hi := hi) (hw := hw)) input work s t ∧
      t.pc = 9 ∧ (reg t 7).val = min hiPos last - start ∧
      (∀ r : Fin 15, r ≠ 7 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := setupCode (hi := hi) (hw := hw)
  have size : code.size = 13 := rfl
  by_cases beyond : last < hiPos
  · obtain ⟨u, branch, upc, keepU, frameU⟩ := step_branchLt_true (input := input) (code := code)
      (s := s) (x := 4) (y := 11) (yesPC := 6) (noPC := 8)
      (by rw [pc]; rfl) (by rw [stopReg, rightReg]; exact beyond) (by rw [size]; decide)
    obtain ⟨v, sub, vpc, offset, keepV, frameV⟩ :=
      subSetup input upc rfl (by decide) (by rw [keepU 4, stopReg]) (by rw [keepU 3, startReg]) fitsLast
    let t : State M := {v with pc := 9}
    have jump : step code input v = some (.next t) :=
      step_goto_at (by rw [vpc]; rfl) (by rw [size]; decide)
    exact ⟨t, 3, Nat.le_refl _, .cons branch (.cons sub (.cons jump (.zero t))), rfl,
      by change (reg v 7).val = _; rw [offset, Nat.min_eq_right (Nat.le_of_lt beyond)],
      fun r h => (keepV r h).trans (keepU r), frameV.trans frameU⟩
  · have le : hiPos ≤ last := Nat.le_of_not_gt beyond
    obtain ⟨u, branch, upc, keepU, frameU⟩ := step_branchLt_false (input := input) (code := code)
      (s := s) (x := 4) (y := 11) (yesPC := 6) (noPC := 8)
      (by rw [pc]; rfl) (by rw [stopReg, rightReg]; exact le) (by rw [size]; decide)
    obtain ⟨t, sub, tpc, offset, keepT, frameT⟩ :=
      subSetup input upc rfl (by decide) (by rw [keepU 11, rightReg]) (by rw [keepU 3, startReg]) fitsRight
    exact ⟨t, 2, by decide, .cons branch (.cons sub (.zero t)), tpc,
      by rw [offset, Nat.min_eq_left le], fun r h => (keepT r h).trans (keepU r), frameT.trans frameU⟩

/-- The clipping setup uses at most eleven instructions and preserves
the query arena and caller registers. -/
theorem run_setupPhase (input : Input M) (s : State M) (lo hiPos start last shape base : Nat)
    (leftReg : (reg s 10).val = lo) (rightReg : (reg s 11).val = hiPos)
    (startReg : (reg s 3).val = start) (stopReg : (reg s 4).val = last)
    (shapeReg : (reg s 5).val = shape) (baseReg : (reg s 12).val = base)
    (fitsLast : start ≤ last) (fitsRight : start ≤ hiPos) :
    ∃ t work, work ≤ 11 ∧
      run (setupPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t 0).val = base ∧ (reg t 1).val = shape ∧ (reg t 2).val = max lo start - start ∧
      (reg t 3).val = min hiPos last - start ∧ (reg t 4).val = start ∧
      t.data = s.data ∧ (∀ r : Fin 15, r.val = 6 ∨ 8 ≤ r.val → reg t r = reg s r) := by
  let code := setupCode (hi := hi) (hw := hw)
  obtain ⟨a, baseCopy, apc, directory, keepA, dataA⟩ := step_mov_at (input := input)
    (code := code) (s := Phase.initial s) (d := 0) (src := 12) rfl (by change 1 < 13; decide)
  obtain ⟨b, leftWork, leftCost, leftSetup, bpc, left, keepB, dataB⟩ :=
    clipLeft input (start := start) (lo := lo) apc
      ((congrArg Fin.val (keepA 3 (by decide))).trans startReg)
      ((congrArg Fin.val (keepA 10 (by decide))).trans leftReg)
  obtain ⟨c, rightWork, rightCost, rightSetup, cpc, right, keepC, dataC⟩ :=
    clipRight input bpc (by rw [keepB 3 (by decide), keepA 3 (by decide)]; exact startReg)
      (by rw [keepB 4 (by decide), keepA 4 (by decide)]; exact stopReg)
      (by rw [keepB 11 (by decide), keepA 11 (by decide)]; exact rightReg) fitsLast fitsRight
  obtain ⟨d, shapeCopy, dpc, shapeD, keepD, dataD⟩ :=
    step_mov_at (input := input) (code := code) (s := c) (d := 1) (src := 5)
      (by rw [cpc]; rfl) (by rw [cpc]; change 10 < 13; decide)
  obtain ⟨e, startCopy, epc, startE, keepE, dataE⟩ :=
    step_mov_at (input := input) (code := code) (s := d) (d := 4) (src := 3)
      (by rw [dpc, cpc]; rfl) (by rw [dpc, cpc]; change 11 < 13; decide)
  obtain ⟨t, rightCopy, tpc, rightT, keepT, dataT⟩ :=
    step_mov_at (input := input) (code := code) (s := e) (d := 3) (src := 7)
      (by rw [epc, dpc, cpc]; rfl) (by rw [epc, dpc, cpc]; change 12 < 13; decide)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc, epc, dpc, cpc]; rfl)
  have path : Steps code input (leftWork + 1 + rightWork + 3) (Phase.initial s) t :=
    ((Steps.cons baseCopy leftSetup).append rightSetup).append
      (.cons shapeCopy (.cons startCopy (.cons rightCopy (.zero t))))
  refine ⟨t, leftWork + 1 + rightWork + 3 + 1, by omega, path.halts halt, ?_, ?_, ?_, ?_, ?_,
    dataT.trans (dataE.trans (dataD.trans (dataC.trans (dataB.trans dataA)))), ?_⟩
  · rw [keepT 0 (by decide), keepE 0 (by decide), keepD 0 (by decide),
      keepC 0 (by decide), keepB 0 (by decide), directory]
    exact baseReg
  · rw [keepT 1 (by decide), keepE 1 (by decide), shapeD, keepC 5 (by decide), keepB 5 (by decide), keepA 5 (by decide)]
    exact shapeReg
  · rw [keepT 2 (by decide), keepE 2 (by decide), keepD 2 (by decide), keepC 2 (by decide), left]
  · rw [rightT, keepE 7 (by decide), keepD 7 (by decide), right]
  · rw [keepT 4 (by decide), startE, keepD 3 (by decide), keepC 3 (by decide), keepB 3 (by decide), keepA 3 (by decide)]
    exact startReg
  · intro r protectedReg
    have notWritten (d : Fin 15) (notSix : d.val ≠ 6) (below : d.val < 8) : r ≠ d := by
      intro same
      subst r
      omega
    exact (keepT r (notWritten 3 (by decide) (by decide))).trans ((keepE r (notWritten 4 (by decide) (by decide))).trans
      ((keepD r (notWritten 1 (by decide) (by decide))).trans ((keepC r (notWritten 7 (by decide) (by decide))).trans
        ((keepB r (notWritten 2 (by decide) (by decide))).trans (keepA r (notWritten 0 (by decide) (by decide)))))))

end PaperB.StaticLookup.RamEulerMicroSetup
