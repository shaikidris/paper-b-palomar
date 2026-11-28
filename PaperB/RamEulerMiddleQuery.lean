module

public import PaperB.RamEulerMiddleSetup
public import PaperB.RamEulerSelectMinimum

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerMiddleQuery

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open RamMacroMinimum (Banks)

variable {bits inputCap workCap blocks extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def restoreCode : Program M := #[.mov 9 11, .halt]

private def restorePhase : Phase M :=
  Phase.ofLast (restoreCode (hi := hi) (hw := hw)) 1 rfl rfl rfl

private theorem run_restore (input : Input M) (s : State M) :
    ∃ t, run (restorePhase (hi := hi) (hw := hw)).code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      reg t 9 = reg s 11 ∧ (∀ r : Fin 15, r ≠ 9 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := restoreCode (hi := hi) (hw := hw)
  obtain ⟨t, move, pc, backup, kept, data⟩ := step_mov_at (input := input)
    (code := code) (s := Phase.initial s) (d := 9) (src := 11) rfl (by change 1 < 2; decide)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [pc]; rfl)
  exact ⟨t, (Steps.cons move (.zero t)).halts halt, backup, kept, data⟩

private def selectTail : Phase M :=
  (restorePhase (hi := hi) (hw := hw)).link RamEulerSelectMinimum.selectPhase

private def macroTail : Phase M :=
  (RamMacroMinimum.queryPhase (hi := hi) (hw := hw)).link selectTail

/-- Evaluate the nonempty middle interval and compare its minimum to
the previously selected endpoint minimum. -/
def middlePhase (wide : 1 < 2 ^ bits) : Phase M :=
  (RamEulerMiddleSetup.setupPhase (hi := hi) (hw := hw) wide).link macroTail

theorem run_middlePhase (wide : 1 < 2 ^ bits) (input : Input M)
    {n : Nat} (B : Banks blocks (extra + 1) inputCap) (P : BlockPartition n blocks)
    (values : Fin n → Nat) (minAt : Fin blocks → Fin n)
    (minima : ∀ k, IsMinimum values (P.start k) (P.stop k) (minAt k))
    (T : SparseMinimumTable (fun k => values (minAt k)) (extra + 1))
    (sealed : RamMacroMinimum.Payload input B values minAt T)
    (control source : Nat) (s : State M) (ctrl : (reg s 13).val = control)
    (fits : control + 3 ≤ inputCap) (cells : RamMacroPrepare.Control control B input.words)
    (first lastEx : Fin blocks) (ordered : first.val < lastEx.val)
    (beginning : (reg s 7).val = B.positionBase + first.val)
    (ending : (reg s 6).val = B.positionBase + lastEx.val)
    (incumbent : Fin n) (prior : (reg s 0).val = incumbent.val)
    (depthBase : (reg s 14).val = source)
    (depths : ∀ i : Fin n, (input.words[source + i.val]?).map Fin.val = some (values i)) :
    let last : Fin blocks := ⟨lastEx.val - 1, by have := lastEx.isLt; omega⟩
    ∃ t work, ∃ m : Fin n, work ≤ 48 ∧
      run (middlePhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      IsMinimum values (P.start first) (P.stop last) m ∧
      (reg t 0).val = (smallerIndex values incumbent m).val ∧ t.data = s.data := by
  dsimp only
  let last : Fin blocks := ⟨lastEx.val - 1, by have := lastEx.isLt; omega⟩
  have lastEq : last.val + 1 = lastEx.val := by dsimp only [last]; omega
  obtain ⟨a, prepare, base, start, stop, power, dir, md, mp, saved, depthA, dataA⟩ :=
    RamEulerMiddleSetup.run_setupPhase wide input B control s ctrl fits cells first lastEx beginning ending
  obtain ⟨b, m, macroWork, macroCost, ranMacro, result, minimum, dataB⟩ :=
    RamMacroMinimum.run_block_range input P values minAt minima T sealed first last
      (by dsimp only [last]; omega) a base start (stop.trans lastEq.symm) power dir md mp
  obtain ⟨c, restore, pick, keepC, dataC⟩ := run_restore input b
  have old : (reg c 9).val = incumbent.val := by
    rw [pick, RamMacroMinimum.query_register_frame input ranMacro 11 (Or.inr (by decide)), saved, prior]
  have candidate : (reg c 0).val = m.val := by rw [keepC 0 (by decide), result]
  have depthsC : (reg c 14).val = source := by
    rw [keepC 14 (by decide), RamMacroMinimum.query_register_frame input ranMacro 14 (Or.inr (by decide)),
      depthA, depthBase]
  obtain ⟨d, selectWork, selectCost, ranSelect, selected, dataD, _⟩ :=
    RamEulerSelectMinimum.run_selectPhase input values incumbent m source c depthsC old candidate depths
  let select := RamEulerSelectMinimum.selectPhase (hi := hi) (hw := hw)
  obtain ⟨u, _, regsU, dataU, ranSelectTail, _, _⟩ :=
    run_linked_pair (restorePhase (hi := hi) (hw := hw)) select.code
      (Nat.zero_lt_of_lt select.haltFits) restore ranSelect
  let selTail := selectTail (hi := hi) (hw := hw)
  obtain ⟨v, _, regsV, dataV, ranMacroTail, _, _⟩ :=
    run_linked_pair (RamMacroMinimum.queryPhase (hi := hi) (hw := hw)) selTail.code
      (Nat.zero_lt_of_lt selTail.haltFits) ranMacro ranSelectTail
  let tail := macroTail (hi := hi) (hw := hw)
  obtain ⟨t, _, regsT, dataT, ran, _, _⟩ :=
    run_linked_pair (RamEulerMiddleSetup.setupPhase (hi := hi) (hw := hw) wide) tail.code
      (Nat.zero_lt_of_lt tail.haltFits) prepare ranMacroTail
  have data := dataT.trans (dataV.trans (dataU.trans (dataD.trans (dataC.trans (dataB.trans dataA)))))
  have same := regsT.trans (regsV.trans regsU)
  have resultReg : reg t 0 = reg d 0 := by
    change t.regs[0]'(by rw [t.regs_size]; change 0 < 15; decide) = d.regs[0]'(by rw [d.regs_size]; change 0 < 15; decide)
    simp only [same]
  exact ⟨t, 18 + (macroWork + (2 + selectWork)), m, by omega, ran, minimum, by rw [resultReg, selected], data⟩

end PaperB.StaticLookup.RamEulerMiddleQuery
