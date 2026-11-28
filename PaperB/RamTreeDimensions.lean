module

public import PaperB.RamStaticTreeBanks
public import PaperB.RamLayoutCounter

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamTreeDimensions

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open RamStaticTreeBanks (tourWords blocks_le)
open OracleContract (L)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def seedCode (wide : 2 < 2 ^ bits) : Program M :=
  #[.imm 8 ⟨1, by omega⟩, .imm 9 ⟨2, wide⟩, .add 10 0 0, .sub 2 10 8, .halt]

private def seedPhase (wide : 2 < 2 ^ bits) : Phase M :=
  Phase.ofLast (seedCode (hi := hi) (hw := hw) wide) 4 rfl rfl rfl

private def widthCode : Program M :=
  #[.add 5 11 8, .shr1 3 5, .shr1 3 3, .shr1 3 3, .add 3 3 8, .sub 7 2 8, .halt]

private def widthPhase : Phase M :=
  Phase.ofLast (widthCode (hi := hi) (hw := hw)) 6 rfl rfl rfl

private def copyPhase : Phase M :=
  Phase.ofLast (#[.mov 10 4, .halt] : Program M) 1 rfl rfl rfl

private def levelsPhase : Phase M :=
  Phase.ofLast (#[.add 6 11 8, .halt] : Program M) 1 rfl rfl rfl

private def logRegs : RamLayoutCounter.Registers :=
  ⟨10, 11, 9, by decide, by decide, by decide, by decide, by decide⟩

private def divRegs : RamLayoutCounter.Registers :=
  ⟨7, 4, 3, by decide, by decide, by decide, by decide, by decide⟩

private def logPhase : Phase M := RamLayoutCounter.phase logRegs .halve 0

private def divPhase (wide : 2 < 2 ^ bits) : Phase M :=
  RamLayoutCounter.phase divRegs .subtract ⟨1, by omega⟩

/-- The size word in register 0 yields the dimensions in registers
    2–6. The caller's prefix address in register 1 is preserved. -/
def phases (wide : 2 < 2 ^ bits) : List (Phase M) :=
  [seedPhase wide, logPhase, widthPhase, divPhase wide, copyPhase, logPhase, levelsPhase]

private theorem add_exact (input : Input M) {rom : Program M} {s : State M}
    {p x y : Nat} {dst a b : Fin 15} (pc : s.pc = p)
    (op : rom[p]? = some (.add dst a b)) (next : p + 1 < rom.size)
    (left : (reg s a).val = x) (right : (reg s b).val = y) (fits : x + y < 2 ^ bits) :
    ∃ t, step rom input s = some (.next t) ∧ t.pc = p + 1 ∧ (reg t dst).val = x + y ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, adv, loc, val, keep, data⟩ := step_add15_at (input := input)
    (pc.symm ▸ op) (by rwa [pc])
  have bound : (reg s a).val + (reg s b).val < 2 ^ bits := by rwa [left, right]
  exact ⟨t, adv, by rw [loc, pc], by rw [val, WordOps.add_no_wrap _ _ bound, left, right], keep, data⟩

private theorem sub_one (input : Input M) {rom : Program M} {s : State M}
    {p x : Nat} {dst a : Fin 15} (pc : s.pc = p)
    (op : rom[p]? = some (.sub dst a 8)) (next : p + 1 < rom.size)
    (left : (reg s a).val = x) (one : (reg s 8).val = 1) (pos : 0 < x) :
    ∃ t, step rom input s = some (.next t) ∧ t.pc = p + 1 ∧ (reg t dst).val = x - 1 ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, adv, loc, val, keep, data⟩ := step_sub15_at (input := input)
    (pc.symm ▸ op) (by rwa [pc])
  have bound : (reg s 8).val ≤ (reg s a).val := by rw [one, left]; omega
  exact ⟨t, adv, by rw [loc, pc], by rw [val, sub_val_exact bound, left, one], keep, data⟩

private theorem run_seed (wide : 2 < 2 ^ bits) (input : Input M) (s : State M) {n : Nat}
    (pos : 0 < n) (size : (reg s 0).val = n) (fit : 2 * n + 1 < 2 ^ bits) :
    ∃ t, run (seedPhase (hi := hi) (hw := hw) wide).code input 5 (Phase.initial s) = some ⟨t, 5⟩ ∧
      (reg t 8).val = 1 ∧ (reg t 9).val = 2 ∧ (reg t 10).val = 2 * n ∧
      (reg t 2).val = tourWords n ∧ t.data = s.data ∧
      (∀ r : Fin 15, r.val < 2 → reg t r = reg s r) := by
  let rom := seedCode (hi := hi) (hw := hw) wide
  obtain ⟨a, i1, apc, one, ka, da⟩ := step_imm_at (input := input)
    (code := rom) (s := Phase.initial s) (d := 8) (w := ⟨1, by omega⟩)
    rfl (by change 1 < 5; decide)
  obtain ⟨b, i2, bpc, two, kb, db⟩ := step_imm_at (input := input)
    (code := rom) (s := a) (d := 9) (w := ⟨2, wide⟩)
    (by rw [apc]; rfl) (by rw [apc]; change 2 < 5; decide)
  have before (r : Fin 15) (small : r.val < 2) : reg b r = reg s r :=
    (kb r (fun h => by subst r; exact (by decide : ¬ 9 < 2) small)).trans
      (ka r (fun h => by subst r; exact (by decide : ¬ 8 < 2) small))
  have atTwo : b.pc = 2 := by rw [bpc, apc]; rfl
  have nB : (reg b 0).val = n := by rw [before 0 (by decide), size]
  obtain ⟨c, i3, cpc, twice, kc, dc⟩ := add_exact input (rom := rom) atTwo rfl
    (by change 3 < 5; decide) nB nB (by omega)
  have oneC : (reg c 8).val = 1 := by
    rw [kc 8 (by change (8 : Fin 15) ≠ 10; decide), kb 8 (by change (8 : Fin 15) ≠ 9; decide), one]
  obtain ⟨t, i4, tpc, length, kt, dt⟩ := sub_one input (rom := rom) cpc rfl
    (by change 4 < 5; decide) twice oneC (by omega)
  have halt := step_halt_at (code := rom) (input := input) (s := t) (by rw [tpc]; rfl)
  refine ⟨t, (Steps.cons i1 (.cons i2 (.cons i3 (.cons i4 (.zero t))))).halts halt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kt 8 (by change (8 : Fin 15) ≠ 2; decide), oneC]
  · rw [kt 9 (by change (9 : Fin 15) ≠ 2; decide), kc 9 (by change (9 : Fin 15) ≠ 10; decide), two]
  · rw [kt 10 (by change (10 : Fin 15) ≠ 2; decide), twice]
    omega
  · unfold tourWords
    omega
  · rw [dt, dc, db, da]
    rfl
  · intro r small
    have neq₂ : r ≠ 2 := fun h => by subst r; exact (by decide : ¬ 2 < 2) small
    have neq₁₀ : r ≠ 10 := fun h => by subst r; exact (by decide : ¬ 10 < 2) small
    rw [kt r neq₂, kc r neq₁₀, before r small]

private theorem run_width (input : Input M) (s : State M) {n : Nat}
    (pos : 0 < n) (length : (reg s 2).val = tourWords n)
    (log : (reg s 11).val = (2 * n).log2) (one : (reg s 8).val = 1)
    (fit : 2 * n + 1 < 2 ^ bits) :
    ∃ t, run (widthPhase (hi := hi) (hw := hw)).code input 7 (Phase.initial s) = some ⟨t, 7⟩ ∧
      (reg t 5).val = L (tourWords n) ∧ (reg t 3).val = blockWidth (tourWords n) ∧
      (reg t 7).val = tourWords n - 1 ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 3 → r ≠ 5 → r ≠ 7 → reg t r = reg s r) := by
  let rom := widthCode (hi := hi) (hw := hw)
  have maxLog := Nat.log2_le_self (2 * n)
  have len : tourWords n + 1 = 2 * n := by unfold tourWords; omega
  have slots : (2 * n).log2 + 1 = L (tourWords n) := by rw [OracleContract.L, len]
  obtain ⟨a, i1, apc, jA, ka, da⟩ := add_exact input (rom := rom) (s := Phase.initial s)
    (p := 0) rfl rfl (by change 1 < 7; decide) log one (by omega)
  rw [slots] at jA
  obtain ⟨b, i2, bpc, wb, kb, db⟩ := step_shr15_at (input := input) (code := rom) (d := 3) (src := 5)
    (by rw [apc]; rfl) (by rw [apc]; change 2 < 7; decide)
  rw [jA] at wb
  obtain ⟨c, i3, cpc, wc, kc, dc⟩ := step_shr15_at (input := input) (code := rom) (d := 3) (src := 3)
    (by rw [bpc, apc]; rfl) (by rw [bpc, apc]; change 3 < 7; decide)
  rw [wb] at wc
  obtain ⟨d, i4, dpc, wd, kd, dd⟩ := step_shr15_at (input := input) (code := rom) (d := 3) (src := 3)
    (by rw [cpc, bpc, apc]; rfl) (by rw [cpc, bpc, apc]; change 4 < 7; decide)
  have known (r : Fin 15) (h₃ : r ≠ 3) (h₅ : r ≠ 5) : reg d r = reg s r := by
    rw [kd r h₃, kc r h₃, kb r h₃, ka r h₅]
    rfl
  have span : (reg d 3).val = L (tourWords n) / 8 := by
    rw [wd, wc, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have dAt : d.pc = 4 := by rw [dpc, cpc, bpc, apc]
  have oneD : (reg d 8).val = 1 := by rw [known 8 (by decide) (by decide), one]
  have dWidth : L (tourWords n) / 8 + 1 < 2 ^ bits := by
    have := Nat.div_le_self (L (tourWords n)) 8
    omega
  obtain ⟨e, i5, epc, width, ke, de⟩ := add_exact input (rom := rom) dAt rfl (by change 5 < 7; decide) span oneD dWidth
  have lengthE : (reg e 2).val = tourWords n := by
    rw [ke 2 (by change (2 : Fin 15) ≠ 3; decide), known 2 (by decide) (by decide), length]
  have oneE : (reg e 8).val = 1 := by rw [ke 8 (by change (8 : Fin 15) ≠ 3; decide), oneD]
  obtain ⟨t, i6, tpc, remainder, kt, dt⟩ := sub_one input (rom := rom) epc rfl
    (by change 6 < 7; decide) lengthE oneE (by omega)
  have halt := step_halt_at (code := rom) (input := input) (s := t) (by rw [tpc]; rfl)
  refine ⟨t, (Steps.cons i1 (.cons i2 (.cons i3 (.cons i4 (.cons i5 (.cons i6 (.zero t))))))).halts halt,
    ?_, ?_, remainder, ?_, ?_⟩
  · rw [kt 5 (by change (5 : Fin 15) ≠ 7; decide), ke 5 (by change (5 : Fin 15) ≠ 3; decide), kd 5 (by decide), kc 5 (by decide), kb 5 (by decide), jA]
  · rw [kt 3 (by change (3 : Fin 15) ≠ 7; decide), width]
    rfl
  · rw [dt, de, dd, dc, db, da]
    rfl
  · intro r h₃ h₅ h₇
    rw [kt r h₇, ke r h₃, known r h₃ h₅]

private theorem run_copy (input : Input M) (s : State M) :
    ∃ t, run (copyPhase (hi := hi) (hw := hw)).code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      reg t 10 = reg s 4 ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 10 → reg t r = reg s r) := by
  let rom := (copyPhase (hi := hi) (hw := hw)).code
  obtain ⟨t, mov, pc, value, keep, data⟩ := step_mov_at (input := input)
    (code := rom) (s := Phase.initial s) (d := 10) (src := 4) rfl (by change 1 < 2; decide)
  have halt := step_halt_at (code := rom) (input := input) (s := t) (by rw [pc]; rfl)
  exact ⟨t, (Steps.cons mov (.zero t)).halts halt, value, data, keep⟩

private theorem run_levels (input : Input M) (s : State M) {count : Nat}
    (log : (reg s 11).val = count.log2) (one : (reg s 8).val = 1)
    (fit : count.log2 + 1 < 2 ^ bits) :
    ∃ t, run (levelsPhase (hi := hi) (hw := hw)).code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      (reg t 6).val = count.log2 + 1 ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 6 → reg t r = reg s r) := by
  let rom := (levelsPhase (hi := hi) (hw := hw)).code
  obtain ⟨t, inc, pc, out, keep, data⟩ := add_exact input (rom := rom) (s := Phase.initial s)
    (p := 0) rfl rfl (by change 1 < 2; decide) log one fit
  have halt := step_halt_at (code := rom) (input := input) (s := t) (by rw [pc]; rfl)
  exact ⟨t, (Steps.cons inc (.zero t)).halts halt, out, data, keep⟩

/-- Exact output of the sizing program, ready for address arithmetic
    in the chosen arena. No memory cells are written. -/
structure Measured (n : Nat) (s : State M) : Prop where
  length : (reg s 2).val = tourWords n
  width : (reg s 3).val = blockWidth (tourWords n)
  blocks : (reg s 4).val = blockCount (tourWords n) (blockWidth (tourWords n))
  slots : (reg s 5).val = L (tourWords n)
  levels : (reg s 6).val = (blockCount (tourWords n) (blockWidth (tourWords n))).log2 + 1
  one : (reg s 8).val = 1
  two : (reg s 9).val = 2

theorem run_dimensions (wide : 2 < 2 ^ bits) (input : Input M) (s : State M)
    {n : Nat} (pos : 0 < n) (size : (reg s 0).val = n) (fit : 2 * n + 1 < 2 ^ bits) :
    ∃ t work states, work ≤ 24 * n + 26 ∧
      run (pipeline (phases (hi := hi) (hw := hw) wide)) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (pipeline (phases (hi := hi) (hw := hw) wide)) input
        (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      Measured n t ∧ reg t 0 = reg s 0 ∧ reg t 1 = reg s 1 ∧ t.data = s.data := by
  let E := tourWords n
  let W := blockWidth E
  let K := blockCount E W
  have ePos : 0 < E := by dsimp [E, tourWords]; omega
  have len : E ≤ 2 * n := by dsimp [E, tourWords]; omega
  have kLe : K ≤ E := blocks_le pos
  have kDef : K = (E - 1) / W + 1 := rfl
  have wk : 0 < W := blockWidth_pos E
  obtain ⟨a, seed, oneA, twoA, startA, lengthA, dataA, ka⟩ := run_seed wide input s pos size fit
  obtain ⟨b, firstLog, logB, dataB, kb⟩ :=
    RamLayoutCounter.run_count logRegs .halve 0 input a Nat.log2
      (fun x small => by rw [Nat.log2_def x, ite_eq_right (by omega : ¬ 2 ≤ x)])
      RamLayoutCounter.log2_step startA twoA oneA
      (by have := Nat.log2_le_self (2*n); change 0 + (2*n).log2 < _; omega)
  have bKeep (r : Fin 15) (h₁₀ : r ≠ 10) (h₁₁ : r ≠ 11) : reg b r = reg a r := kb r h₁₀ h₁₁
  have logB' : (reg b 11).val = (2*n).log2 := by simpa only [logRegs, Fin.val_zero, Nat.zero_add] using logB
  obtain ⟨c, setWidth, slotsC, widthC, residualC, dataC, kc⟩ := run_width input b pos
    (by rw [bKeep 2 (by decide) (by decide), lengthA]) logB'
    (by rw [bKeep 8 (by decide) (by decide), oneA]) fit
  have settled (r : Fin 15) (h₃ : r ≠ 3) (h₅ : r ≠ 5) (h₇ : r ≠ 7) (h₁₀ : r ≠ 10) (h₁₁ : r ≠ 11) :
      reg c r = reg a r := by rw [kc r h₃ h₅ h₇, bKeep r h₁₀ h₁₁]
  have oneC : (reg c 8).val = 1 := by
    rw [settled 8 (by decide) (by decide) (by decide) (by decide) (by decide), oneA]
  let one : Word bits := ⟨1, by omega⟩
  obtain ⟨d, divide, blocksD, dataD, kd⟩ :=
    RamLayoutCounter.run_count divRegs .subtract one input c (fun x => x / W)
      (fun x small => Nat.div_eq_of_lt small)
      (fun _ large => RamLayoutCounter.quotient_step wk large) residualC widthC oneC
      (by change 1 + (E - 1) / W < _; omega)
  have dKeep (r : Fin 15) (h₇ : r ≠ 7) (h₄ : r ≠ 4) : reg d r = reg c r := kd r h₇ h₄
  have countD : (reg d 4).val = K := by
    change (reg d 4).val = 1 + (E - 1) / W at blocksD
    omega
  obtain ⟨e, copy, cursorE, dataE, ke⟩ := run_copy input d
  have cursor : (reg e 10).val = K := by rw [cursorE, countD]
  have copied (r : Fin 15) (h₁₀ : r ≠ 10) (h₇ : r ≠ 7) (h₄ : r ≠ 4) :
      reg e r = reg c r := by rw [ke r h₁₀, dKeep r h₇ h₄]
  have oneE : (reg e 8).val = 1 := by rw [copied 8 (by decide) (by decide) (by decide), oneC]
  have twoE : (reg e 9).val = 2 := by
    rw [copied 9 (by decide) (by decide) (by decide),
      settled 9 (by decide) (by decide) (by decide) (by decide) (by decide), twoA]
  have logFit : K.log2 + 1 < 2 ^ bits := by have := Nat.log2_le_self K; omega
  obtain ⟨f, secondLog, logF, dataF, kf⟩ :=
    RamLayoutCounter.run_count logRegs .halve 0 input e Nat.log2
      (fun x small => by rw [Nat.log2_def x, ite_eq_right (by omega : ¬ 2 ≤ x)])
      RamLayoutCounter.log2_step cursor twoE oneE
      (by change 0 + K.log2 < _; omega)
  have fKeep (r : Fin 15) (h₁₀ : r ≠ 10) (h₁₁ : r ≠ 11) : reg f r = reg e r := kf r h₁₀ h₁₁
  have logF' : (reg f 11).val = K.log2 := by simpa only [logRegs, Fin.val_zero, Nat.zero_add] using logF
  obtain ⟨g, record, levelsG, dataG, kg⟩ := run_levels input f logF'
    (by rw [fKeep 8 (by decide) (by decide), oneE]) logFit
  have gToE (r : Fin 15) (h₆ : r ≠ 6) (h₁₀ : r ≠ 10) (h₁₁ : r ≠ 11) : reg g r = reg e r := by
    rw [kg r h₆, fKeep r h₁₀ h₁₁]
  have gToC (r : Fin 15) (h₆ : r ≠ 6) (h₁₀ : r ≠ 10) (h₁₁ : r ≠ 11) (h₇ : r ≠ 7) (h₄ : r ≠ 4) :
      reg g r = reg c r := by rw [gToE r h₆ h₁₀ h₁₁, copied r h₁₀ h₇ h₄]
  let work := 5 + ((4 * (2*n).log2 + 3) + (7 + ((4 * ((E - 1) / W) + 3) +
    (2 + ((4 * K.log2 + 3) + (2 + 1))))))
  have pipelineRun : PhasesRun input (phases wide) s (Phase.initial g) work :=
    .cons seed (.cons firstLog (.cons setWidth (.cons divide (.cons copy (.cons secondLog (.cons record .nil))))))
  obtain ⟨t, states, regs, data, run, trace, peak⟩ := run_pipeline pipelineRun
  have same (r : Fin 15) : reg t r = reg (Phase.initial g) r :=
    RamLevelSetup.agree_regs regs r
  have sameReg (r : Fin 15) : reg t r = reg g r := same r
  have cost : work ≤ 24 * n + 26 := by
    have := Nat.log2_le_self (2*n)
    have := Nat.log2_le_self K
    have := Nat.div_le_self (E-1) W
    dsimp [work]
    omega
  refine ⟨t, work, states, cost, run, trace, peak, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [sameReg, gToC 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      settled 2 (by decide) (by decide) (by decide) (by decide) (by decide), lengthA]
  · rw [sameReg, gToC 3 (by decide) (by decide) (by decide) (by decide) (by decide), widthC]
  · rw [sameReg, gToE 4 (by decide) (by decide) (by decide), ke 4 (by decide), countD]
  · rw [sameReg, gToC 5 (by decide) (by decide) (by decide) (by decide) (by decide), slotsC]
  · rw [sameReg, levelsG]
  · rw [sameReg, gToE 8 (by decide) (by decide) (by decide), oneE]
  · rw [sameReg, gToE 9 (by decide) (by decide) (by decide), twoE]
  · rw [sameReg, gToC 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      settled 0 (by decide) (by decide) (by decide) (by decide) (by decide), ka 0 (by decide)]
  · rw [sameReg, gToC 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      settled 1 (by decide) (by decide) (by decide) (by decide) (by decide), ka 1 (by decide)]
  · rw [data, Phase.initial_data, dataG, dataF, dataE, dataD, dataC, dataB, dataA]

end PaperB.StaticLookup.RamTreeDimensions
