module

public import PaperB.RamEulerMicroSetup

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerMicroQuery

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamBlockMetadata (blockLast)

variable {bits inputCap workCap extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def microTail : Phase M :=
  (RamEulerMicroSetup.setupPhase (hi := hi) (hw := hw)).link RamMicroMinimum.queryPhase

/-- Use an anchor position to find its block, clip the interval to that
block, and query its shared microtable. -/
def queryPhase (wide : 1 < 2 ^ bits) : Phase M :=
  (RamEulerOwnerLookup.queryPhase (hi := hi) (hw := hw) wide).link microTail

theorem run_queryPhase (wide : 1 < 2 ^ bits) (input : Input M)
    {length width arenaCap : Nat}
    (B : RamStaticEulerTables.Banks length width (extra + 1) arenaCap)
    (values : Fin length → Nat) (positive : 0 < width) (nonempty : 0 < length)
    (unit : UnitSteps values) (fitsWord : length ≤ 2 ^ bits)
    (sealed : RamStaticEulerTables.QueryPayload B input values positive nonempty)
    (lo hiPos anchor : Fin length) (anchoredLeft : lo.val ≤ anchor.val) (anchoredRight : anchor.val ≤ hiPos.val)
    (s : State M) (owner : (reg s 0).val = B.euler.metadata.source + length)
    (anchorReg : (reg s 1).val = anchor.val) (leftReg : (reg s 10).val = lo.val)
    (rightReg : (reg s 11).val = hiPos.val) (microBase : (reg s 12).val = B.micro.base) :
    let k := (uniformPartition length width positive nonempty).owner anchor
    ∃ t work, ∃ p : Fin length, work ≤ 30 ∧
      run (queryPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t 0).val = p.val ∧ IsMinimum values (max lo.val (k.val * width)) (min hiPos.val (blockLast k) + 1) p ∧
      t.data = s.data ∧ (∀ r : Fin 15, 9 ≤ r.val → reg t r = reg s r) ∧
      (reg t 6).val = B.euler.metadata.positionMinimum + k.val := by
  let P := uniformPartition length width positive nonempty
  let k := P.owner anchor
  let start := k.val * width
  let last := blockLast k
  let size := last + 1 - start
  let low := max lo.val start
  let high := min hiPos.val last
  obtain ⟨a, ranOwner, D, unchanged, keepA⟩ :=
    RamEulerOwnerLookup.run_position wide input B.euler.metadata values positive nonempty anchor s owner anchorReg
      sealed.metadata
  obtain ⟨fits, small, shape⟩ := D.shape
  have contains := P.contains anchor
  have blockStart : P.start k = start := by simp only [P, uniformPartition, Array.getElem_ofFn, start]
  have blockStop : P.stop k = min (start + width) length := by
    simp only [P, uniformPartition, Array.getElem_ofFn, Nat.succ_mul, start]
  have startBound : start ≤ anchor.val := by
    rw [← blockStart]
    exact contains.1
  have lastBound : anchor.val ≤ last := by
    have endBound : anchor.val < min (start + width) length := by
      rw [← blockStop]
      exact contains.2
    change anchor.val ≤ min (start + width) length - 1
    omega
  have lowBound : start ≤ low := Nat.le_max_right _ _
  have highBound : high ≤ last := Nat.min_le_right _ _
  have order : low ≤ high :=
    Nat.le_trans (Nat.max_le.mpr ⟨anchoredLeft, startBound⟩) (Nat.le_min.mpr ⟨anchoredRight, lastBound⟩)
  have startFit : start < length := Nat.lt_of_le_of_lt startBound anchor.isLt
  have sizeFit : start + size ≤ length := fits
  have narrow : size ≤ width := small
  obtain ⟨b, setupWork, setupCost, setup, baseB, shapeB, lowB, highB, startB, setupData, keepB⟩ :=
    RamEulerMicroSetup.run_setupPhase input a lo.val hiPos.val start last (reg a 5).val B.micro.base
      (by rw [keepA 10 (by decide), leftReg]) (by rw [keepA 11 (by decide), rightReg])
      D.start D.last rfl (by rw [keepA 12 (by decide), microBase]) (by omega) (by omega)
  let lowOff : Fin width := ⟨low - start, by unfold size at narrow; omega⟩
  let highOff : Fin width := ⟨high - start, by unfold size at narrow; omega⟩
  have offsetOrder : lowOff.val ≤ highOff.val := Nat.sub_le_sub_right order _
  have offsetFits : highOff.val + 1 ≤ size := by change high - start + 1 ≤ last + 1 - start; omega
  have changes : ∀ j (_ : j + 1 < size),
      let a := values ⟨start + j, by omega⟩
      let b := values ⟨start + j + 1, by omega⟩
      b = a + 1 ∨ a = b + 1 := by
    intro j bound
    exact unit (start + j) (by omega)
  obtain ⟨c, p, read, pc, result, best, keepC, dataC⟩ :=
    RamMicroMinimum.query_block_minimum input sealed.micro values
      fitsWord startFit sizeFit narrow changes
      lowOff highOff offsetOrder offsetFits (s := Phase.initial b) rfl baseB
      (shapeB.trans shape) lowB highB startB
  have halt : step (RamMicroMinimum.queryCode (hi := hi) (hw := hw)) input c = some (.halted c) :=
    step_halt_at (by rw [pc]; rfl)
  let worker := RamMicroMinimum.queryPhase (hi := hi) (hw := hw)
  obtain ⟨d, _, regsD, dataD, ranTail, _, _⟩ :=
    run_linked_pair (RamEulerMicroSetup.setupPhase (hi := hi) (hw := hw)) worker.code
      (Nat.zero_lt_of_lt worker.haltFits) setup (read.halts halt)
  let suffix := microTail (hi := hi) (hw := hw)
  obtain ⟨t, _, regsT, dataT, ran, _, _⟩ :=
    run_linked_pair (RamEulerOwnerLookup.queryPhase (hi := hi) (hw := hw) wide) suffix.code
      (Nat.zero_lt_of_lt suffix.haltFits) ranOwner ranTail
  have same := regsT.trans regsD
  have readRegEq (r : Fin 15) : reg t r = reg c r := by
    change t.regs[r.val]'(by rw [t.regs_size]; exact r.isLt) =
      c.regs[r.val]'(by rw [c.regs_size]; exact r.isLt)
    simp only [same]
  have loEq : start + lowOff.val = low := by change start + (low - start) = low; omega
  have hiEq : start + (highOff.val + 1) = high + 1 := by change start + (high - start + 1) = _; omega
  refine ⟨t, 11 + (setupWork + 8), p, by omega, ran, by rw [readRegEq 0, result], ?_,
    dataT.trans (dataD.trans (dataC.trans (setupData.trans unchanged))), ?_, ?_⟩
  · rw [loEq, hiEq] at best
    exact best
  · intro r caller
    have nonzero : r ≠ 0 := by intro h; subst r; change 9 ≤ 0 at caller; omega
    exact (readRegEq r).trans ((keepC r nonzero).trans
      ((keepB r (Or.inr (by omega))).trans (keepA r (Or.inr caller))))
  · rw [readRegEq 6, keepC 6 (by decide)]
    change (reg b 6).val = _
    rw [keepB 6 (Or.inl rfl)]
    exact D.positionCell

end PaperB.StaticLookup.RamEulerMicroQuery
