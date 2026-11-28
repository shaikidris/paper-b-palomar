module

public import PaperB.RamMacroPrepare

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerMiddleSetup

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open RamMacroMinimum (Banks)

variable {bits inputCap workCap blocks extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Turn the two absolute minimum-position cell addresses into a
half-open interval of whole blocks. The incumbent minimum survives
in register 11 while the macro reader computes the middle minimum. -/
private def setupCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.mov 11 0, .imm 8 ⟨1, wide⟩, .loadInput 0 13,
    .add 1 13 8, .loadInput 1 1, .add 3 0 1, .sub 1 1 8,
    .add 2 13 8, .add 2 2 8, .loadInput 2 2, .add 4 3 2, .add 5 4 2, .add 2 5 1,
    .sub 1 7 2, .sub 7 6 2, .mov 6 2, .mov 2 7, .halt]

def setupPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (setupCode (hi := hi) (hw := hw) wide) 17 rfl rfl rfl

private theorem addSetup (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {pc x y : Nat} {d a b : Fin 15} (loc : s.pc = pc)
    (fetch : (setupCode (hi := hi) (hw := hw) wide)[pc]? = some (.add d a b))
    (next : pc + 1 < 18) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (fits : x + y < 2 ^ bits) :
    ∃ t, step (setupCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = pc + 1 ∧ (reg t d).val = x + y ∧
      (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, op, tpc, sum, keep, data⟩ := step_add15_at (input := input)
    (code := setupCode (hi := hi) (hw := hw) wide) (s := s) (d := d) (lhs := a) (rhs := b)
    (loc.symm ▸ fetch) (by rw [loc]; exact next)
  have cap : (reg s a).val + (reg s b).val < 2 ^ bits := by rwa [left, right]
  exact ⟨t, op, tpc.trans (congrArg (· + 1) loc),
    by rw [sum, WordOps.add_no_wrap _ _ cap, left, right], keep, data⟩

private theorem subSetup (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {pc x y : Nat} {d a b : Fin 15} (loc : s.pc = pc)
    (fetch : (setupCode (hi := hi) (hw := hw) wide)[pc]? = some (.sub d a b))
    (next : pc + 1 < 18) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (le : y ≤ x) :
    ∃ t, step (setupCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = pc + 1 ∧ (reg t d).val = x - y ∧
      (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, op, tpc, diff, keep, data⟩ := step_sub15_at (input := input)
    (code := setupCode (hi := hi) (hw := hw) wide) (s := s) (d := d) (lhs := a) (rhs := b)
    (loc.symm ▸ fetch) (by rw [loc]; exact next)
  have cap : (reg s b).val ≤ (reg s a).val := by rwa [left, right]
  exact ⟨t, op, tpc.trans (congrArg (· + 1) loc), by rw [diff, sub_val_exact cap, left, right], keep, data⟩

private theorem loadSetup (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {pc addr value : Nat} {dst pointer : Fin 15} (loc : s.pc = pc)
    (fetch : (setupCode (hi := hi) (hw := hw) wide)[pc]? = some (.loadInput dst pointer))
    (next : pc + 1 < 18) (address : (reg s pointer).val = addr)
    (read : (input.words[addr]?).map Fin.val = some value) :
    ∃ t, step (setupCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = pc + 1 ∧ (reg t dst).val = value ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨word, cell, wordVal⟩ := word_mem_eq_of_map_val read
  obtain ⟨t, load, pcT, out, keep, memory⟩ := step_loadInput_at (input := input)
    (code := setupCode (hi := hi) (hw := hw) wide) (s := s) (d := dst) (addr := pointer)
    (loc.symm ▸ fetch) (by rw [loc]; exact next) (by rw [address]; exact cell)
  exact ⟨t, load, pcT.trans (congrArg (· + 1) loc), by rw [out, wordVal], keep, memory⟩

private abbrev headerRegister (r : Fin 15) : Prop :=
  r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 3 ∧ r ≠ 8 ∧ r ≠ 11

private theorem prepareBase (wide : 1 < 2 ^ bits) (input : Input M)
    (B : Banks blocks (extra + 1) inputCap) (control : Nat) (s : State M)
    (address : (reg s 13).val = control) (fits : control + 3 ≤ inputCap)
    (cells : RamMacroPrepare.Control control B input.words) :
    ∃ t, Steps (setupCode (hi := hi) (hw := hw) wide) input 7 (Phase.initial s) t ∧
      t.pc = 7 ∧ (reg t 0).val = B.base ∧ (reg t 1).val = blocks ∧ (reg t 3).val = B.powerBase ∧
      (reg t 8).val = 1 ∧ reg t 11 = reg s 0 ∧
      (∀ r : Fin 15, headerRegister r → reg t r = reg s r) ∧ t.data = s.data := by
  let code := setupCode (hi := hi) (hw := hw) wide
  obtain ⟨a, save, apc, incumbent, keepA, dataA⟩ :=
    step_mov_at (input := input) (code := code) (s := Phase.initial s) (d := 11) (src := 0)
      rfl (by change 1 < 18; decide)
  obtain ⟨b, imm, bpc, one, keepB, dataB⟩ := step_imm_at (input := input) (code := code)
    (s := a) (d := 8) (w := ⟨1, wide⟩) (by rw [apc]; rfl) (by rw [apc]; change 2 < 18; decide)
  have pointer : (reg b 13).val = control := by
    rw [keepB 13 (by decide), keepA 13 (by decide)]
    exact address
  obtain ⟨c, loadBase, cpc, base, keepC, dataC⟩ :=
    loadSetup wide input (pc := 2) (dst := 0) (pointer := 13)
      (bpc.trans (congrArg (· + 1) apc)) rfl (by decide) pointer cells.logBase
  have placed : Placed code 3 (indexedInputRead 1 13 8) := by
    intro j op fetched
    have fits := (List.getElem?_eq_some_iff.mp fetched).1
    change j < 2 at fits
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl | rfl <;> exact fetched
  have oneC : (reg c 8).val = 1 := by rw [keepC 8 (by decide), one]
  have addrC : (reg c 13).val = control := by rw [keepC 13 (by decide), pointer]
  obtain ⟨d, countRead, dpc, countCell, keepD, dataD⟩ :=
    indexedInputRead_steps (input := input) (dst := 1) (base := 13) (index := 8)
      placed cpc (by change 5 < 18; decide) (by
        change (reg c 13).val + (reg c 8).val < inputCap
        rw [addrC, oneC]
        omega)
  have count : (reg d 1).val = blocks + 1 := by
    rw [addrC, oneC] at countCell
    exact Option.some.inj ((congrArg (Option.map Fin.val) countCell).trans cells.logCount)
  have powerFits : B.powerBase < 2 ^ bits :=
    Nat.lt_of_lt_of_le (B.power_fits (⟨0, by omega⟩ : Fin (extra + 1))) hi
  obtain ⟨e, offset, epc, power, keepE, dataE⟩ :=
    addSetup wide input (pc := 5) (d := 3) (a := 0) (b := 1)
      dpc rfl (by decide) (by rw [keepD 0 (show (0 : Fin 15) ≠ 1 by decide), base]) count powerFits
  have oneE : (reg e 8).val = 1 := by
    rw [keepE 8 (by decide), keepD 8 (show (8 : Fin 15) ≠ 1 by decide), oneC]
  obtain ⟨t, subtract, tpc, diff, keepT, dataT⟩ :=
    subSetup wide input (pc := 6) (d := 1) (a := 1) (b := 8)
      epc rfl (by decide) (by rw [keepE 1 (by decide), count]) oneE (by omega)
  have afterLoad (r : Fin 15) (not0 : r ≠ 0) (not1 : r ≠ 1) (not3 : r ≠ 3) : reg t r = reg b r :=
    (keepT r not1).trans ((keepE r not3).trans ((keepD r not1).trans (keepC r not0)))
  have path : Steps code input 7 (Phase.initial s) t :=
    (Steps.cons save (.cons imm (.cons loadBase countRead))).append (.cons offset (.cons subtract (.zero t)))
  refine ⟨t, path, tpc, ?_, ?_, ?_, ?_, ?_, ?_,
    dataT.trans (dataE.trans (dataD.trans (dataC.trans (dataB.trans dataA))))⟩
  · rw [keepT 0 (by decide), keepE 0 (by decide), keepD 0 (show (0 : Fin 15) ≠ 1 by decide), base]
  · rw [diff]
    omega
  · rw [keepT 3 (by decide)]
    exact power
  · rw [keepT 8 (by decide), oneE]
  · rw [afterLoad 11 (by decide) (by decide) (by decide), keepB 11 (by decide), incumbent]
    rfl
  · intro r ⟨not0, not1, not3, not8, not11⟩
    exact (afterLoad r not0 not1 not3).trans ((keepB r not8).trans (keepA r not11))

/-- All bank bases and the two range endpoints come from the checked
control record and the two owner addresses. -/
theorem run_setupPhase (wide : 1 < 2 ^ bits) (input : Input M)
    (B : Banks blocks (extra + 1) inputCap) (control : Nat) (s : State M)
    (address : (reg s 13).val = control) (fits : control + 3 ≤ inputCap)
    (cells : RamMacroPrepare.Control control B input.words)
    (first lastEx : Fin blocks)
    (beginning : (reg s 7).val = B.positionBase + first.val)
    (ending : (reg s 6).val = B.positionBase + lastEx.val) :
    ∃ t, run (setupPhase (hi := hi) (hw := hw) wide).code input 18 (Phase.initial s) = some ⟨t, 18⟩ ∧
      (reg t 0).val = B.base ∧ (reg t 1).val = first.val ∧ (reg t 2).val = lastEx.val ∧
      (reg t 3).val = B.powerBase ∧ (reg t 4).val = B.directoryBase ∧
      (reg t 5).val = B.depthBase ∧ (reg t 6).val = B.positionBase ∧
      reg t 11 = reg s 0 ∧ reg t 14 = reg s 14 ∧ t.data = s.data := by
  let code := setupCode (hi := hi) (hw := hw) wide
  obtain ⟨a, header, apc, base, count, power, one, incumbent, keepA, dataA⟩ :=
    prepareBase wide input B control s address fits cells
  have addrA : (reg a 13).val = control := by rw [keepA 13 (by decide), address]
  obtain ⟨b, levelAddr, bpc, second, keepB, dataB⟩ :=
    addSetup wide input (pc := 7) (d := 2) (a := 13) (b := 8) apc rfl (by decide)
      addrA one (by omega)
  obtain ⟨c, bump, cpc, third, keepC, dataC⟩ :=
    addSetup wide input (pc := 8) (d := 2) (a := 2) (b := 8) bpc rfl (by decide)
      second (by rw [keepB 8 (by decide), one]) (by omega)
  obtain ⟨d, load, dpc, levels, keepD, dataD⟩ :=
    loadSetup wide input (pc := 9) (dst := 2) (pointer := 2) cpc rfl (by decide) third cells.levels
  have pre (r : Fin 15) (not2 : r ≠ 2) : reg d r = reg a r :=
    (keepD r not2).trans ((keepC r not2).trans (keepB r not2))
  have dirFits : B.directoryBase < 2 ^ bits :=
    Nat.lt_of_lt_of_le (B.directory_fits (⟨0, by omega⟩ : Fin (extra + 1))) hi
  have depthFits : B.depthBase < 2 ^ bits :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_lt_of_le (B.depth_fits first) hi)
  have posFits : B.positionBase < 2 ^ bits :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_lt_of_le (B.positions_fit first) hi)
  obtain ⟨e, dirStep, epc, dir, keepE, dataE⟩ :=
    addSetup wide input (pc := 10) (d := 4) (a := 3) (b := 2) dpc rfl (by decide)
      (by rw [pre 3 (by decide), power]) levels dirFits
  obtain ⟨f, depthStep, fpc, depth, keepF, dataF⟩ :=
    addSetup wide input (pc := 11) (d := 5) (a := 4) (b := 2) epc rfl (by decide)
      (show (reg e 4).val = B.directoryBase from dir) (by rw [keepE 2 (by decide), levels]) depthFits
  obtain ⟨g, posStep, gpc, posBase, keepG, dataG⟩ :=
    addSetup wide input (pc := 12) (d := 2) (a := 5) (b := 1) fpc rfl (by decide)
      (show (reg f 5).val = B.depthBase from depth)
      (by rw [keepF 1 (by decide), keepE 1 (by decide), pre 1 (by decide), count]) posFits
  have retained (r : Fin 15) (not2 : r ≠ 2) (not4 : r ≠ 4) (not5 : r ≠ 5) : reg g r = reg a r :=
    (keepG r not2).trans ((keepF r not5).trans ((keepE r not4).trans (pre r not2)))
  obtain ⟨h, lowerStep, hpc, lower, keepH, dataH⟩ :=
    subSetup wide input (pc := 13) (d := 1) (a := 7) (b := 2) gpc rfl (by decide)
      (by rw [retained 7 (by decide) (by decide) (by decide), keepA 7 (by decide), beginning])
      (show (reg g 2).val = B.positionBase from posBase) (Nat.le_add_right _ _)
  obtain ⟨i, upperStep, ipc, upper, keepI, dataI⟩ :=
    subSetup wide input (pc := 14) (d := 7) (a := 6) (b := 2) hpc rfl (by decide)
      (by rw [keepH 6 (by decide), retained 6 (by decide) (by decide) (by decide), keepA 6 (by decide), ending])
      (by rw [keepH 2 (by decide)]; exact posBase) (Nat.le_add_right _ _)
  obtain ⟨j, positionCopy, jpc, positions, keepJ, dataJ⟩ :=
    step_mov_at (input := input) (code := code) (s := i) (d := 6) (src := 2)
      (by rw [ipc]; rfl) (by rw [ipc]; change 16 < 18; decide)
  obtain ⟨t, upperCopy, tpc, lastReg, keepT, dataT⟩ :=
    step_mov_at (input := input) (code := code) (s := j) (d := 2) (src := 7)
      (by rw [jpc, ipc]; rfl) (by rw [jpc, ipc]; change 17 < 18; decide)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc, jpc, ipc]; rfl)
  have path : Steps code input 17 (Phase.initial s) t := header.append
    (.cons levelAddr (.cons bump (.cons load (.cons dirStep (.cons depthStep (.cons posStep
      (.cons lowerStep (.cons upperStep (.cons positionCopy (.cons upperCopy (.zero t)))))))))))
  have after (r : Fin 15) (h₁ : r ≠ 1) (h₂ : r ≠ 2) (h₆ : r ≠ 6) (h₇ : r ≠ 7) : reg t r = reg g r :=
    (keepT r h₂).trans ((keepJ r h₆).trans ((keepI r h₇).trans (keepH r h₁)))
  refine ⟨t, path.halts halt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [after 0 (by decide) (by decide) (by decide) (by decide), retained 0 (by decide) (by decide) (by decide), base]
  · rw [keepT 1 (by decide), keepJ 1 (by decide), keepI 1 (by decide), lower, Nat.add_sub_cancel_left]
  · rw [lastReg, keepJ 7 (by decide), upper, Nat.add_sub_cancel_left]
  · rw [after 3 (by decide) (by decide) (by decide) (by decide), retained 3 (by decide) (by decide) (by decide), power]
  · rw [after 4 (by decide) (by decide) (by decide) (by decide), keepG 4 (by decide), keepF 4 (by decide)]
    exact dir
  · rw [after 5 (by decide) (by decide) (by decide) (by decide), keepG 5 (by decide)]
    exact depth
  · rw [keepT 6 (by decide), positions, keepI 2 (by decide), keepH 2 (by decide)]
    exact posBase
  · rw [after 11 (by decide) (by decide) (by decide) (by decide),
      retained 11 (by decide) (by decide) (by decide), incumbent]
  · rw [after 14 (by decide) (by decide) (by decide) (by decide),
      retained 14 (by decide) (by decide) (by decide), keepA 14 (by decide)]
  · exact dataT.trans (dataJ.trans (dataI.trans (dataH.trans (dataG.trans (dataF.trans (dataE.trans
      (dataD.trans (dataC.trans (dataB.trans dataA)))))))))

end PaperB.StaticLookup.RamEulerMiddleSetup
