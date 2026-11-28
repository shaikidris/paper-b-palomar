module

public import PaperB.RamTreeDimensions
public import PaperB.RamLayoutAccumulate

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamTreeTableSizes

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open RamTreeDimensions (Measured)
open RamStaticTreeBanks (tourWords placement)
open OracleContract (L)
open RamLayoutAccumulate (Operand repeatAdd repeatAdd_fixed repeatAdd_current run_repeatAdd)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def registers (out : Fin 15) (nc : out ≠ 7) (nu : out ≠ 8) :
    RamLayoutAccumulate.Registers :=
  ⟨7, out, nc, by decide, nu.symm⟩

private def productSeed (out count : Fin 15) : Phase M :=
  Phase.ofLast (#[.mov 7 count, .imm out 0, .halt] : Program M) 2 rfl rfl rfl

private def powerSeed (count : Fin 15) : Phase M :=
  Phase.ofLast (#[.mov 7 count, .halt] : Program M) 1 rfl rfl rfl

private def productPhase (out src count : Fin 15) (nc : out ≠ 7) (nu : out ≠ 8)
    (sc : src ≠ 7) (so : src ≠ out) : Phase M :=
  (productSeed (hi := hi) (hw := hw) out count).link
    (RamLayoutAccumulate.phase (registers out nc nu) (.fixed src sc so))

private def powerPhase (out count : Fin 15) (nc : out ≠ 7) (nu : out ≠ 8) : Phase M :=
  (powerSeed (hi := hi) (hw := hw) count).link (RamLayoutAccumulate.phase (registers out nc nu) .current)

private theorem run_product (out src count : Fin 15) (nc : out ≠ 7) (nu : out ≠ 8)
    (sc : src ≠ 7) (so : src ≠ out) (input : Input M) (s : State M) {x k : Nat}
    (source : (reg s src).val = x) (steps : (reg s count).val = k) (unit : (reg s 8).val = 1)
    (fit : k * x < 2 ^ bits) :
    ∃ t, run (productPhase (hi := hi) (hw := hw) out src count nc nu sc so).code input
        (4 * k + 5) (Phase.initial s) = some ⟨t, 4 * k + 5⟩ ∧
      (reg t out).val = k * x ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 7 → r ≠ out → reg t r = reg s r) := by
  let seed := productSeed (hi := hi) (hw := hw) out count
  let R := registers out nc nu
  let operand : Operand R := .fixed src sc so
  let body := RamLayoutAccumulate.phase (hi := hi) (hw := hw) R operand
  obtain ⟨a, mov, apc, aCount, ka, da⟩ := step_mov_at (input := input)
    (code := seed.code) (s := Phase.initial s) (d := 7) (src := count)
    rfl (by change 1 < 3; decide)
  obtain ⟨b, clear, bpc, zero, kb, db⟩ := step_imm_at (input := input) (code := seed.code)
    (s := a) (d := out) (w := 0) (by rw [apc]; rfl) (by rw [apc]; change 2 < 3; decide)
  have halt := step_halt_at (code := seed.code) (input := input) (s := b) (by rw [bpc, apc]; rfl)
  have initial : run seed.code input 3 (Phase.initial s) = some ⟨b, 3⟩ :=
    (Steps.cons mov (.cons clear (.zero b))).halts halt
  have frame (r : Fin 15) (hc : r ≠ 7) (ho : r ≠ out) : reg b r = reg s r :=
    (kb r ho).trans (ka r hc)
  have kB : (reg b R.cursor).val = k := by
    change (reg b 7).val = k
    rw [kb 7 nc.symm, aCount]
    exact steps
  have oneB : (reg b 8).val = 1 := by rw [frame 8 (by decide) nu.symm, unit]
  have zeroB : (reg b R.output).val = 0 := by
    change (reg b out).val = 0
    rw [zero, Fin.val_zero]
  have answer : repeatAdd (operand.delta b) k 0 = k * x := by
    change repeatAdd (fun _ => (reg b src).val) k 0 = k * x
    rw [frame src sc so, source, repeatAdd_fixed, Nat.zero_add]
  obtain ⟨c, loop, result, data, keep⟩ := run_repeatAdd R operand input b kB oneB zeroB (by rwa [answer])
  obtain ⟨t, _, regs, copied, all, _, _⟩ :=
    run_linked_pair seed body.code (Nat.zero_lt_of_lt body.haltFits) initial loop
  have work : 3 + (4 * k + 2) = 4 * k + 5 := by omega
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · change run (seed.link body).code input _ _ = _
    simpa only [work, Phase.link] using all
  · change (reg c out).val = _ at result
    rw [RamLevelSetup.agree_regs regs out, result, answer]
  · rw [copied, data, db, da]
    rfl
  · intro r hc ho
    rw [RamLevelSetup.agree_regs regs r, keep r hc ho, frame r hc ho]

private theorem run_power (out count : Fin 15) (nc : out ≠ 7) (nu : out ≠ 8)
    (input : Input M) (s : State M) {x k : Nat}
    (initial : (reg s out).val = x) (steps : (reg s count).val = k) (unit : (reg s 8).val = 1)
    (fit : 2 ^ k * x < 2 ^ bits) :
    ∃ t, run (powerPhase (hi := hi) (hw := hw) out count nc nu).code input
        (4 * k + 4) (Phase.initial s) = some ⟨t, 4 * k + 4⟩ ∧
      (reg t out).val = 2 ^ k * x ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 7 → r ≠ out → reg t r = reg s r) := by
  let seed := powerSeed (hi := hi) (hw := hw) count
  let R := registers out nc nu
  let body := RamLayoutAccumulate.phase (hi := hi) (hw := hw) R .current
  obtain ⟨a, mov, pc, cursor, keep, frame⟩ := step_mov_at (input := input)
    (code := seed.code) (s := Phase.initial s) (d := 7) (src := count)
    rfl (by change 1 < 2; decide)
  have halt := step_halt_at (code := seed.code) (input := input) (s := a) (by rw [pc]; rfl)
  have started : run seed.code input 2 (Phase.initial s) = some ⟨a, 2⟩ :=
    (Steps.cons mov (.zero a)).halts halt
  have kA : (reg a R.cursor).val = k := by
    change (reg a 7).val = k
    rw [cursor]
    exact steps
  have oneA : (reg a 8).val = 1 := by rw [keep 8 (by change (8 : Fin 15) ≠ 7; decide)]; exact unit
  have xA : (reg a R.output).val = x := by change (reg a out).val = x; rw [keep out nc]; exact initial
  have answer : repeatAdd (Operand.delta (.current : Operand R) a) k x = 2 ^ k * x := repeatAdd_current k x
  obtain ⟨b, loop, result, data, stable⟩ :=
    run_repeatAdd R .current input a kA oneA xA (by rwa [answer])
  obtain ⟨t, _, regs, copied, all, _, _⟩ :=
    run_linked_pair seed body.code (Nat.zero_lt_of_lt body.haltFits) started loop
  have work : 2 + (4 * k + 2) = 4 * k + 4 := by omega
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · change run (seed.link body).code input _ _ = _
    simpa only [work, Phase.link] using all
  · change (reg b out).val = _ at result
    rw [RamLevelSetup.agree_regs regs out, result, answer]
  · rw [copied, data, frame]
    rfl
  · intro r hc ho
    rw [RamLevelSetup.agree_regs regs r, stable r hc ho, keep r hc]
    rfl

private def finishCode : Program M :=
  #[.add 13 3 12, .add 13 13 8, .add 14 3 13, .add 14 14 13,
    .add 12 4 4, .add 12 12 4, .add 12 12 6, .add 12 12 6,
    .add 12 12 8, .add 10 10 12, .halt]

private def finishPhase : Phase M :=
  Phase.ofLast (finishCode (hi := hi) (hw := hw)) 10 rfl rfl rfl

/-- Registers 10, 11, 13 and 14 receive the sizes of the macro bank,
    jump rows, minimum microtable and level-ancestor microtable. -/
def phases : List (Phase M) :=
  [productPhase 10 4 6 (by decide) (by decide) (by decide) (by decide),
    productPhase 11 4 5 (by decide) (by decide) (by decide) (by decide),
    productPhase 12 3 3 (by decide) (by decide) (by decide) (by decide),
    finishPhase, powerPhase 13 3 (by decide) (by decide), powerPhase 14 3 (by decide) (by decide)]

private theorem add_at (input : Input M) {s : State M}
    {p x y : Nat} {dst a b : Fin 15} (pc : s.pc = p)
    (op : (finishCode (hi := hi) (hw := hw))[p]? = some (.add dst a b)) (next : p + 1 < 11)
    (left : (reg s a).val = x) (right : (reg s b).val = y) (fits : x + y < 2 ^ bits) :
    ∃ t, step (finishCode (hi := hi) (hw := hw)) input s = some (.next t) ∧
      t.pc = p + 1 ∧ (reg t dst).val = x + y ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, adv, loc, val, keep, data⟩ := step_add15_at (input := input)
    (pc.symm ▸ op) (by rwa [pc])
  have bound : (reg s a).val + (reg s b).val < 2 ^ bits := by rwa [left, right]
  exact ⟨t, adv, by rw [loc, pc], by rw [val, WordOps.add_no_wrap _ _ bound, left, right], keep, data⟩

private theorem run_finish (input : Input M) (s : State M) {w square blocks levels rows : Nat}
    (width : (reg s 3).val = w) (sq : (reg s 12).val = square) (block : (reg s 4).val = blocks)
    (level : (reg s 6).val = levels) (rowCount : (reg s 10).val = rows)
    (unit : (reg s 8).val = 1)
    (macroFit : rows + (3 * blocks + 2 * levels + 1) < 2 ^ bits)
    (shapeFit : 2 * square + 3 * w + 2 < 2 ^ bits) :
    ∃ t, run (finishPhase (hi := hi) (hw := hw)).code input 11 (Phase.initial s) = some ⟨t, 11⟩ ∧
      (reg t 10).val = rows + (3 * blocks + 2 * levels + 1) ∧
      (reg t 13).val = 1 + w + square ∧ (reg t 14).val = 2 * square + 3 * w + 2 ∧
      t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 10 → r ≠ 12 → r ≠ 13 → r ≠ 14 → reg t r = reg s r) := by
  let rom := finishCode (hi := hi) (hw := hw)
  obtain ⟨a, i1, apc, rawMin, ka, da⟩ := add_at input (s := Phase.initial s) (p := 0)
    rfl rfl (by decide) width sq (by omega)
  obtain ⟨b, i2, bpc, minVal, kb, db⟩ := add_at input (x := w + square) (y := 1) apc rfl (by decide) rawMin
    (by rw [ka 8 (by change (8 : Fin 15) ≠ 13; decide)]; exact unit) (by omega)
  have bWidth : (reg b 3).val = w := by rw [kb 3 (by change (3 : Fin 15) ≠ 13; decide), ka 3 (by change (3 : Fin 15) ≠ 13; decide)]; exact width
  obtain ⟨c, i3, cpc, mid, kc, dc⟩ := add_at input (x := w) (y := w + square + 1) bpc rfl (by decide)
    bWidth minVal (by omega)
  obtain ⟨d, i4, dpc, levelVal, kd, dd⟩ := add_at input (x := w + (w + square + 1)) (y := w + square + 1) cpc rfl (by decide) mid
    (by rw [kc 13 (by change (13 : Fin 15) ≠ 14; decide), minVal]) (by omega)
  have keepD (r : Fin 15) (noMin : r ≠ 13) (noLevel : r ≠ 14) : reg d r = reg s r := by
    rw [kd r noLevel, kc r noLevel, kb r noMin, ka r noMin]
    rfl
  have dBlocks : (reg d 4).val = blocks := by rw [keepD 4 (by decide) (by decide), block]
  obtain ⟨e, i5, epc, twoBlocks, ke, de⟩ := add_at input (x := blocks) (y := blocks) dpc rfl (by decide) dBlocks dBlocks (by omega)
  obtain ⟨f, i6, fpc, threeBlocks, kf, df⟩ := add_at input (x := blocks + blocks) (y := blocks) epc rfl (by decide) twoBlocks
    (by rw [ke 4 (by change (4 : Fin 15) ≠ 12; decide), dBlocks]) (by omega)
  have stableF (r : Fin 15) (ne : r ≠ 12) : reg f r = reg d r :=
    (kf r ne).trans (ke r ne)
  have levF : (reg f 6).val = levels := by rw [stableF 6 (by decide), keepD 6 (by decide) (by decide), level]
  obtain ⟨g, i7, gpc, plusLevel, kg, dg⟩ := add_at input (x := blocks + blocks + blocks) (y := levels) fpc rfl (by decide) threeBlocks levF (by omega)
  obtain ⟨h, i8, hpc, plusTwoLevels, kh, dh⟩ := add_at input (x := blocks + blocks + blocks + levels) (y := levels) gpc rfl (by decide) plusLevel
    (by rw [kg 6 (by change (6 : Fin 15) ≠ 12; decide), levF]) (by omega)
  have stableH (r : Fin 15) (ne : r ≠ 12) : reg h r = reg d r :=
    (kh r ne).trans ((kg r ne).trans (stableF r ne))
  obtain ⟨j, i9, jpc, plusOne, kj, dj⟩ := add_at input (x := blocks + blocks + blocks + levels + levels) (y := 1) hpc rfl (by decide) plusTwoLevels
    (by rw [stableH 8 (by decide), keepD 8 (by decide) (by decide), unit]) (by omega)
  obtain ⟨t, i10, tpc, macroSize, kt, dt⟩ := add_at input (x := rows) (y := blocks + blocks + blocks + levels + levels + 1) jpc rfl (by decide)
    (by rw [kj 10 (by change (10 : Fin 15) ≠ 12; decide), stableH 10 (by decide), keepD 10 (by decide) (by decide), rowCount])
    plusOne (by omega)
  have halt := step_halt_at (code := rom) (input := input) (s := t) (by rw [tpc]; rfl)
  have first : Steps rom input 4 (Phase.initial s) d :=
    .cons i1 (.cons i2 (.cons i3 (.cons i4 (.zero d))))
  have second : Steps rom input 6 d t :=
    .cons i5 (.cons i6 (.cons i7 (.cons i8 (.cons i9 (.cons i10 (.zero t))))))
  refine ⟨t, (first.append second).halts halt, by omega, ?_, ?_, ?_, ?_⟩
  · rw [kt 13 (by change (13 : Fin 15) ≠ 10; decide), kj 13 (by change (13 : Fin 15) ≠ 12; decide), stableH 13 (by decide), kd 13 (by change (13 : Fin 15) ≠ 14; decide), kc 13 (by change (13 : Fin 15) ≠ 14; decide), minVal]
    omega
  · rw [kt 14 (by change (14 : Fin 15) ≠ 10; decide), kj 14 (by change (14 : Fin 15) ≠ 12; decide), stableH 14 (by decide), levelVal]
    omega
  · rw [dt, dj, dh, dg, df, de, dd, dc, db, da]
    rfl
  · intro r n₁₀ n₁₂ n₁₃ n₁₄
    rw [kt r n₁₀, kj r n₁₂, stableH r n₁₂, keepD r n₁₃ n₁₄]

/-- All four nonlinear sizes are now concrete register values. The
    layout writer can add them to the preceding bank endpoints. -/
structure Sized (n : Nat) (s : State M) : Prop where
  macroTable : (reg s 10).val =
    let w := blockWidth (tourWords n)
    let b := blockCount (tourWords n) w
    RamMacroMinimum.payloadWords b (b.log2 + 1)
  jumps : (reg s 11).val = blockCount (tourWords n) (blockWidth (tourWords n)) * L (tourWords n)
  minTable : (reg s 13).val = RamMicroMinimum.payloadWords (blockWidth (tourWords n))
  levelTable : (reg s 14).val = MicroLevel.Ram.payloadWords (blockWidth (tourWords n))

theorem run_sizes (input : Input M) (s : State M) {n start : Nat}
    (pos : 0 < n) (dims : Measured n s) (wordFit : (placement n start).endOfArena < 2 ^ bits) :
    ∃ t work states, work ≤ 20 * L (tourWords n) + 35 ∧
      run (pipeline (phases (hi := hi) (hw := hw))) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (pipeline (phases (hi := hi) (hw := hw))) input
        (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ Sized n t ∧
      (∀ r : Fin 15, r.val < 7 ∨ r = 8 ∨ r = 9 → reg t r = reg s r) ∧ t.data = s.data := by
  let e := tourWords n
  let w := blockWidth e
  let b := blockCount e w
  let j := L e
  let d := b.log2 + 1
  let macroSize := RamMacroMinimum.payloadWords b d
  let minWords := RamMicroMinimum.payloadWords w
  let levelWords := MicroLevel.Ram.payloadWords w
  have word : macroSize + minWords + levelWords + b * j < 2 ^ bits := by
    dsimp [placement, macroSize, minWords, levelWords, e, w, b, j, d] at wordFit ⊢
    omega
  have rowsEq : d * b + (3 * b + 2 * d + 1) = macroSize := by
    dsimp [macroSize, RamMacroMinimum.payloadWords]
    omega
  have minEq : 2 ^ w * (1 + w + w * w) = minWords := rfl
  have levelEq : 2 ^ w * (2 * (w * w) + 3 * w + 2) = levelWords := by
    unfold levelWords MicroLevel.Ram.payloadWords MicroLevel.Ram.shapeWords MicroLevel.Ram.levels
    have terms : 2 * (w * w) + 3 * w + 2 = 1 + (2 * w + 1 + (2 * w + 1) * w) := by
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
    rw [terms, Nat.mul_add, Nat.mul_one]
  have fitSquare : w * w < 2 ^ bits := by
    have size := Nat.le_mul_of_pos_left (1 + w + w * w) (Nat.two_pow_pos w)
    omega
  have fitShape : 2 * (w * w) + 3 * w + 2 < 2 ^ bits := by
    have size := Nat.le_mul_of_pos_left (2 * (w * w) + 3 * w + 2) (Nat.two_pow_pos w)
    omega
  obtain ⟨a, macroRun, macRows, dataA, ka⟩ := run_product 10 4 6
    (by decide) (by decide) (by decide) (by decide) input s dims.blocks dims.levels dims.one (by change d * b < _; omega)
  have aBlocks : (reg a 4).val = b := by rw [ka 4 (by decide) (by decide), dims.blocks]
  have aSlots : (reg a 5).val = j := by rw [ka 5 (by decide) (by decide), dims.slots]
  have aOne : (reg a 8).val = 1 := by rw [ka 8 (by decide) (by decide), dims.one]
  obtain ⟨u, jumpRun, jumpRows, dataU, ku⟩ := run_product 11 4 5
    (by decide) (by decide) (by decide) (by decide) input a aBlocks aSlots aOne
    (by rw [Nat.mul_comm]; omega)
  have stableU (r : Fin 15) (n₇ : r ≠ 7) (n₁₀ : r ≠ 10) (n₁₁ : r ≠ 11) : reg u r = reg s r := by
    rw [ku r n₇ n₁₁, ka r n₇ n₁₀]
  have uWidth : (reg u 3).val = w := by rw [stableU 3 (by decide) (by decide) (by decide), dims.width]
  have uOne : (reg u 8).val = 1 := by rw [stableU 8 (by decide) (by decide) (by decide), dims.one]
  obtain ⟨v, squareRun, square, dataV, kv⟩ := run_product 12 3 3
    (by decide) (by decide) (by decide) (by decide) input u uWidth uWidth uOne fitSquare
  have stableV (r : Fin 15) (n₇ : r ≠ 7) (n₁₀ : r ≠ 10) (n₁₁ : r ≠ 11) (n₁₂ : r ≠ 12) :
      reg v r = reg s r := by rw [kv r n₇ n₁₂, stableU r n₇ n₁₀ n₁₁]
  obtain ⟨p, finish, macroOut, minBase, levelBase, dataP, kp⟩ := run_finish input v
    (by rw [kv 3 (by decide) (by decide), uWidth]) square
    (by rw [stableV 4 (by decide) (by decide) (by decide) (by decide), dims.blocks])
    (by rw [stableV 6 (by decide) (by decide) (by decide) (by decide), dims.levels])
    (by rw [kv 10 (by decide) (by decide), ku 10 (by decide) (by decide), macRows])
    (by rw [kv 8 (by decide) (by decide), uOne]) (by rw [rowsEq]; omega) fitShape
  have pWidth : (reg p 3).val = w := by
    rw [kp 3 (by decide) (by decide) (by decide) (by decide), kv 3 (by decide) (by decide), uWidth]
  have pOne : (reg p 8).val = 1 := by
    rw [kp 8 (by decide) (by decide) (by decide) (by decide), kv 8 (by decide) (by decide), uOne]
  obtain ⟨q, minRun, minOut, dataQ, kq⟩ := run_power 13 3 (by decide) (by decide) input p
    minBase pWidth pOne (by rw [minEq]; omega)
  obtain ⟨z, levelRun, levelOut, dataZ, kz⟩ := run_power 14 3 (by decide) (by decide) input q
    (by rw [kq 14 (by decide) (by decide), levelBase]) (by rw [kq 3 (by decide) (by decide), pWidth])
    (by rw [kq 8 (by decide) (by decide), pOne]) (by rw [levelEq]; omega)
  let work := (4*d+5) + ((4*j+5) + ((4*w+5) + (11 + ((4*w+4) + ((4*w+4) + 1)))))
  have execution : PhasesRun input (phases (hi := hi) (hw := hw)) s (Phase.initial z) work :=
    .cons macroRun (.cons jumpRun (.cons squareRun (.cons finish (.cons minRun (.cons levelRun .nil)))))
  obtain ⟨t, states, regs, memory, run, trace, peak⟩ := run_pipeline execution
  have bound : work ≤ 20 * L (tourWords n) + 35 := by
    have positive := OracleContract.one_le_L e
    have width : w ≤ j := by unfold w blockWidth j; omega
    have levels : d ≤ j := RamStaticTreeBanks.logLevels_fit pos
    dsimp only [work]
    change _ ≤ 20 * j + 35
    omega
  have same (r : Fin 15) : reg t r = reg z r := RamLevelSetup.agree_regs regs r
  refine ⟨t, work, states, bound, run, trace, peak, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [same, kz 10 (by decide) (by decide), kq 10 (by decide) (by decide), macroOut, rowsEq]
  · rw [same, kz 11 (by decide) (by decide), kq 11 (by decide) (by decide),
      kp 11 (by decide) (by decide) (by decide) (by decide),
      kv 11 (by decide) (by decide), jumpRows, Nat.mul_comm]
  · rw [same, kz 13 (by decide) (by decide), minOut, minEq]
  · rw [same, levelOut, levelEq]
  · intro r live
    have n₇ : r ≠ 7 := by
      intro eq
      subst r
      rcases live with h | h | h
      · exact (by decide : ¬ 7 < 7) h
      · exact (by decide : (7 : Fin 15) ≠ 8) h
      · exact (by decide : (7 : Fin 15) ≠ 9) h
    have notHigh (s : Fin 15) (g : 10 ≤ s.val) : r ≠ s := by
      intro eq
      subst r
      rcases live with h | h | h
      · omega
      · subst s; exact (by decide : ¬ 10 ≤ 8) g
      · subst s; exact (by decide : ¬ 10 ≤ 9) g
    rw [same, kz r n₇ (notHigh 14 (by decide)), kq r n₇ (notHigh 13 (by decide)),
      kp r (notHigh 10 (by decide)) (notHigh 12 (by decide)) (notHigh 13 (by decide)) (notHigh 14 (by decide)),
      stableV r n₇ (notHigh 10 (by decide)) (notHigh 11 (by decide)) (notHigh 12 (by decide))]
  · rw [memory, Phase.initial_data, dataZ, dataQ, dataP, dataV, dataU, dataA]

end PaperB.StaticLookup.RamTreeTableSizes
