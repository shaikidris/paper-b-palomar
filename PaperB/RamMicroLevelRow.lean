module

public import PaperB.RamPackedMicroLevel
public import PaperB.RamMicroShapeDecode

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.MicroLevel.Ram

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open MicroRow (RowBanks HeightsAt)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- One sequential pass. The running answer is the most recent matching
    position plus one, updated before emitting the current cell. -/
def rowCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 4 ⟨1, wide⟩, .imm 5 0, .imm 7 0, .branchLt 7 3 4 13,
    .add 8 0 7, .loadData 8 8, .branchLt 8 2 9 7, .branchLt 2 8 9 8,
    .add 5 7 4, .add 9 1 7, .storeData 9 5, .add 7 7 4, .goto 3, .halt]

def rowPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (rowCode (hi := hi) (hw := hw) wide) 13 rfl rfl rfl

private structure AtRow {b : Nat} (B : RowBanks b workCap) (target cursor : Nat) (s : State M) :
    Prop where
  heights : (reg s 0).val = B.heightBase
  output : (reg s 1).val = B.outputBase
  goal : (reg s 2).val = target
  width : (reg s 3).val = b
  unit : (reg s 4).val = 1
  index : (reg s 7).val = cursor

private theorem AtRow.keep {b target cursor : Nat} {B : RowBanks b workCap} {s t : State M}
    (A : AtRow B target cursor s) (same : ∀ r : Fin 15, r.val ≤ 4 ∨ r.val = 7 → reg t r = reg s r) :
    AtRow B target cursor t :=
  ⟨by rw [same 0 (Or.inl (by decide)), A.heights],
    by rw [same 1 (Or.inl (by decide)), A.output],
    by rw [same 2 (Or.inl (by decide)), A.goal],
    by rw [same 3 (Or.inl (by decide)), A.width],
    by rw [same 4 (Or.inl (by decide)), A.unit],
    by rw [same 7 (Or.inr rfl), A.index]⟩

private theorem finishChoice (wide : 1 < 2 ^ bits) (input : Input M)
    {b target : Nat} {B : RowBanks b workCap} (i : Fin b) {s : State M}
    (A : AtRow B target i.val s) (pc : s.pc = 6) (height : Nat) (loaded : (reg s 8).val = height) :
    ∃ t work, work ≤ 3 ∧ Steps (rowCode (hi := hi) (hw := hw) wide) input work s t ∧ t.pc = 9 ∧
      AtRow B target i.val t ∧ (reg t 5).val = (if height = target then i.val + 1 else (reg s 5).val) ∧
      t.data = s.data := by
  let code := rowCode (hi := hi) (hw := hw) wide
  by_cases small : height < target
  · obtain ⟨t, op, loc, keep, data⟩ := step_branchLt_true (input := input) (code := code)
      (s := s) (x := 8) (y := 2) (yesPC := 9) (noPC := 7) (by rw [pc]; rfl)
      (by rw [loaded, A.goal]; exact small) (by change 9 < 14; decide)
    exact ⟨t, 1, by decide, .cons op (.zero t), loc, A.keep (fun r _ => keep r),
      by rw [keep 5, ite_eq_right (Nat.ne_of_lt small)], data⟩
  · obtain ⟨a, op, loc, keepA, dataA⟩ := step_branchLt_false (input := input) (code := code)
      (s := s) (x := 8) (y := 2) (yesPC := 9) (noPC := 7) (by rw [pc]; rfl)
      (by rw [loaded, A.goal]; exact Nat.le_of_not_gt small) (by change 7 < 14; decide)
    by_cases large : target < height
    · obtain ⟨t, over, atNine, keep, data⟩ := step_branchLt_true (input := input) (code := code)
        (s := a) (x := 2) (y := 8) (yesPC := 9) (noPC := 8) (by rw [loc]; rfl)
        (by rw [keepA 2, keepA 8, loaded, A.goal]; exact large) (by change 9 < 14; decide)
      exact ⟨t, 2, by decide, .cons op (.cons over (.zero t)), atNine,
        A.keep (fun r _ => (keep r).trans (keepA r)),
        by rw [keep 5, keepA 5, ite_eq_right (Nat.ne_of_gt large)], data.trans dataA⟩
    · have eq : height = target := by omega
      obtain ⟨bState, same, atEight, keepB, dataB⟩ := step_branchLt_false (input := input) (code := code)
        (s := a) (x := 2) (y := 8) (yesPC := 9) (noPC := 8) (by rw [loc]; rfl)
        (by rw [keepA 2, keepA 8, loaded, A.goal, eq]; exact Nat.le_refl _) (by change 8 < 14; decide)
      obtain ⟨t, update, atNine, value, keepT, dataT⟩ := step_add15_at (input := input) (code := code)
        (s := bState) (d := 5) (lhs := 7) (rhs := 4)
        (by rw [atEight]; rfl) (by rw [atEight]; change 9 < 14; decide)
      have cursor : (reg bState 7).val = i.val := by rw [keepB 7, keepA 7, A.index]
      have one : (reg bState 4).val = 1 := by rw [keepB 4, keepA 4, A.unit]
      have noWrap : (reg bState 7).val + (reg bState 4).val < 2 ^ bits := by
        rw [cursor, one]
        exact Nat.lt_of_le_of_lt i.isLt (A.width ▸ (reg s 3).isLt)
      exact ⟨t, 3, by decide, .cons op (.cons same (.cons update (.zero t))), by rw [atNine, atEight],
        A.keep (fun r live => (keepT r (by intro e; subst r; rcases live with h | h <;> omega)).trans
          ((keepB r).trans (keepA r))),
        by rw [value, WordOps.add_no_wrap _ _ noWrap, cursor, one, ite_eq_left eq],
        dataT.trans (dataB.trans dataA)⟩

private theorem iteration (wide : 1 < 2 ^ bits) (input : Input M)
    {b target : Nat} {B : RowBanks b workCap} (values : Fin b → Nat) (i : Fin b)
    {s : State M} (A : AtRow B target i.val s) (here : s.pc = 3) (live : HeightsAt B values s.data)
    (last : Latest (fun j => if h : j < b then values ⟨j, h⟩ else 0)
      target i.val (reg s 5).val) :
    ∃ t work, work ≤ 10 ∧ Steps (rowCode (hi := hi) (hw := hw) wide) input work s t ∧ t.pc = 3 ∧
      AtRow B target (i.val + 1) t ∧
      Latest (fun j => if h : j < b then values ⟨j, h⟩ else 0) target (i.val + 1) (reg t 5).val ∧
      (t.data[B.outputBase + i.val]?).map Fin.val = some (reg t 5).val ∧
      (∀ j, j ≠ B.outputBase + i.val → t.data[j]? = s.data[j]?) := by
  let code := rowCode (hi := hi) (hw := hw) wide
  obtain ⟨a, go, apc, ka, da⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 7) (y := 3) (yesPC := 4) (noPC := 13)
    (by rw [here]; rfl) (by rw [A.index, A.width]; exact i.isLt) (by change 4 < 14; decide)
  obtain ⟨c, address, cpc, ptr, kc, dc⟩ := step_add15_at (input := input) (code := code)
    (s := a) (d := 8) (lhs := 0) (rhs := 7) (by rw [apc]; rfl) (by rw [apc]; change 5 < 14; decide)
  have heightFit : B.heightBase + i.val < workCap := by have := B.heightFits; have := i.isLt; omega
  have noWrap : (reg a 0).val + (reg a 7).val < 2 ^ bits := by rw [ka 0, ka 7, A.heights, A.index]; omega
  have addr : (reg c 8).val = B.heightBase + i.val := by
    rw [ptr, WordOps.add_no_wrap _ _ noWrap, ka 0, ka 7, A.heights, A.index]
  obtain ⟨d, load, dpc, height, kd, dd⟩ := step_loadData_reg (input := input) (code := code)
    (s := c) (dst := 8) (addrReg := 8) (by rw [cpc, apc]; rfl)
    (by rw [cpc, apc]; change 6 < 14; decide)
    (by rw [addr]; exact heightFit) (by rw [addr, dc, da]; exact live i)
  have dSame (r : Fin 15) (ne : r ≠ 8) : reg d r = reg s r :=
    (kd r ne).trans ((kc r ne).trans (ka r))
  have dData := dd.trans (dc.trans da)
  obtain ⟨e, chosen, cap, choice, atNine, E, carry, de⟩ := finishChoice wide input i
    (A.keep (fun r h => dSame r (by intro same; subst r; rcases h with h | h <;> omega)))
    (by rw [dpc, cpc, apc]) (values i) height
  have next : Latest (fun j => if h : j < b then values ⟨j, h⟩ else 0)
      target (i.val + 1) (reg e 5).val := by
    rw [carry, dSame 5 (by decide)]
    simpa only [MicroLevel.update, i.isLt, dite_true] using last.advance
  obtain ⟨f, writeAddr, fpc, dst, kf, df⟩ := step_add15_at (input := input) (code := code)
    (s := e) (d := 9) (lhs := 1) (rhs := 7)
    (by rw [atNine]; rfl) (by rw [atNine]; change 10 < 14; decide)
  have outputFit : B.outputBase + i.val < workCap := by have := B.outputFits; have := i.isLt; omega
  have dstNoWrap : (reg e 1).val + (reg e 7).val < 2 ^ bits := by rw [E.output, E.index]; omega
  have outAddr : (reg f 9).val = B.outputBase + i.val := by
    rw [dst, WordOps.add_no_wrap _ _ dstNoWrap, E.output, E.index]
  obtain ⟨g, store, gpc, written, frame, kg⟩ := step_storeData_val (input := input) (code := code)
    (s := f) (addrReg := 9) (src := 5)
    (by rw [fpc, atNine]; rfl) (by rw [fpc, atNine]; change 11 < 14; decide)
    (by rw [outAddr]; exact outputFit)
  obtain ⟨u, inc, upc, increment, ku, du⟩ := step_add15_at (input := input) (code := code)
    (s := g) (d := 7) (lhs := 7) (rhs := 4)
    (by rw [gpc, fpc, atNine]; rfl) (by rw [gpc, fpc, atNine]; change 12 < 14; decide)
  let t : State M := {u with pc := 3}
  have back : step code input u = some (.next t) :=
    step_goto_at (by rw [upc, gpc, fpc, atNine]; rfl) (by change 3 < 14; decide)
  have hold (r : Fin 15) (no7 : r ≠ 7) (no9 : r ≠ 9) : reg t r = reg e r :=
    (ku r no7).trans ((kg r).trans (kf r no9))
  have incremented : (reg t 7).val = i.val + 1 := by
    have cap' : (reg g 7).val + (reg g 4).val < 2 ^ bits := by
      rw [kg 7, kg 4, kf 7 (by decide), kf 4 (by decide), E.index, E.unit]
      exact Nat.lt_of_le_of_lt i.isLt (E.width ▸ (reg e 3).isLt)
    change (reg u 7).val = _
    rw [increment, WordOps.add_no_wrap _ _ cap', kg 7, kg 4, kf 7 (by decide), kf 4 (by decide),
      E.index, E.unit]
  have entered : Steps code input 3 s d := .cons go (.cons address (.cons load (.zero d)))
  have suffix : Steps code input 4 e t := .cons writeAddr (.cons store (.cons inc (.cons back (.zero t))))
  refine ⟨t, 3 + chosen + 4, by omega, (entered.append choice).append suffix, rfl,
    ⟨by rw [hold 0 (by decide) (by decide), E.heights], by rw [hold 1 (by decide) (by decide), E.output],
      by rw [hold 2 (by decide) (by decide), E.goal], by rw [hold 3 (by decide) (by decide), E.width],
      by rw [hold 4 (by decide) (by decide), E.unit], incremented⟩,
    by rw [hold 5 (by decide) (by decide)]; exact next, ?_, ?_⟩
  · change (u.data[B.outputBase + i.val]?).map Fin.val = _
    rw [du, ← outAddr, written, kf 5 (by decide), hold 5 (by decide) (by decide)]
  · intro j other
    change u.data[j]? = _
    rw [du, frame j (by rwa [outAddr]), df, de, dData]

private theorem startRow (wide : 1 < 2 ^ bits) (input : Input M)
    {b target : Nat} {B : RowBanks b workCap} (s : State M)
    (heights : (reg s 0).val = B.heightBase) (out : (reg s 1).val = B.outputBase)
    (goal : (reg s 2).val = target) (width : (reg s 3).val = b) :
    ∃ t, Steps (rowCode (hi := hi) (hw := hw) wide) input 3 (Phase.initial s) t ∧
      t.pc = 3 ∧ AtRow B target 0 t ∧ (reg t 5).val = 0 ∧ t.data = s.data := by
  let code := rowCode (hi := hi) (hw := hw) wide
  obtain ⟨a, one, apc, unit, ka, da⟩ := step_imm_at (input := input)
    (code := code) (s := Phase.initial s) (d := 4) (w := ⟨1, wide⟩) rfl (by change 1 < 14; decide)
  change ∀ (r : Fin 15), r ≠ 4 → reg a r = reg s r at ka
  change a.pc = 1 at apc
  obtain ⟨bState, reset, bpc, clear, kb, db⟩ := step_imm_at (input := input)
    (code := code) (s := a) (d := 5) (w := 0)
    (by rw [apc]; rfl) (by rw [apc]; change 2 < 14; decide)
  obtain ⟨t, index, tpc, cursor, kt, dt⟩ := step_imm_at (input := input)
    (code := code) (s := bState) (d := 7) (w := 0)
    (by rw [bpc, apc]; rfl) (by rw [bpc, apc]; change 3 < 14; decide)
  have keep (r : Fin 15) (n₄ : r ≠ 4) (n₅ : r ≠ 5) (n₇ : r ≠ 7) : reg t r = reg s r :=
    (kt r n₇).trans ((kb r n₅).trans (ka r n₄))
  exact ⟨t, .cons one (.cons reset (.cons index (.zero t))), by rw [tpc, bpc, apc],
    ⟨by rw [keep 0 (by decide) (by decide) (by decide), heights],
      by rw [keep 1 (by decide) (by decide) (by decide), out],
      by rw [keep 2 (by decide) (by decide) (by decide), goal],
      by rw [keep 3 (by decide) (by decide) (by decide), width],
      by rw [kt 4 (by decide), kb 4 (by decide), unit],
      by rw [cursor]; rfl⟩, by rw [kt 5 (by decide), clear]; rfl, dt.trans (db.trans da)⟩

/-- Fill one target-depth row from a prepared height column. The trace
    charges the scan, comparisons, writes and final guard and halt. -/
theorem run_rowPhase {b : Nat} (B : RowBanks b workCap) (shape : Fin (2 ^ b)) (level : Fin (levels b))
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (heights : (reg s 0).val = B.heightBase) (out : (reg s 1).val = B.outputBase)
    (goal : (reg s 2).val = level.val) (width : (reg s 3).val = b)
    (source : HeightsAt B (fun j => shapeHeight b shape.val j.val) s.data) :
    ∃ t states work, work ≤ 10 * b + 5 ∧
      run (rowPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (rowPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ j : Fin b, (t.data[B.outputBase + j.val]?).map Fin.val = some (answer shape level j)) ∧
      (∀ j, j < B.outputBase ∨ B.outputBase + b ≤ j → t.data[j]? = s.data[j]?) := by
  let values (j : Nat) := if h : j < b then shapeHeight b shape.val j else 0
  let code := rowCode (hi := hi) (hw := hw) wide
  have scan : ∀ k, k ≤ b → ∃ t work, work ≤ 10 * k + 3 ∧
        Steps code input work (Phase.initial s) t ∧ t.pc = 3 ∧
        AtRow B level.val k t ∧ Latest values level.val k (reg t 5).val ∧
        (∀ j : Fin b, j.val < k → (t.data[B.outputBase + j.val]?).map Fin.val = some (answer shape level j)) ∧
        (∀ j, j < B.outputBase ∨ B.outputBase + k ≤ j → t.data[j]? = s.data[j]?) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨t, trace, loc, args, zero, data⟩ := startRow wide input s heights out goal width
      exact ⟨t, 3, by decide, trace, loc, args, by rw [zero]; exact Latest.zero _ _,
        fun _ bound => False.elim (Nat.not_lt_zero _ bound), fun j _ => by rw [data]⟩
    | succ k ih =>
      intro room
      obtain ⟨t, work, cap, previous, here, atRow, carried, done, frame⟩ := ih (by omega)
      let i : Fin b := ⟨k, room⟩
      have live : HeightsAt B (fun j => shapeHeight b shape.val j.val) t.data := by
        intro j
        have outside : B.heightBase + j.val < B.outputBase ∨
            B.outputBase + k ≤ B.heightBase + j.val := by
          have := j.isLt
          rcases B.disjoint with lower | upper <;> omega
        rw [frame _ outside]
        exact source j
      obtain ⟨u, cost, bound, step, next, args, carry, word, rest⟩ :=
        iteration wide input (fun j => shapeHeight b shape.val j.val) i atRow here live carried
      have result : (reg u 5).val = answer shape level i := by
        apply Latest.eq_answer (i := i)
        obtain ⟨zero, missing⟩ | ⟨j, enc, before, hit, later⟩ := carry
        · exact Or.inl ⟨zero, fun j jFit => by
            simpa only [values, show j < b by dsimp [i] at jFit; omega, dite_true] using missing j jFit⟩
        · refine Or.inr ⟨j, enc, before, ?_, fun j' after jFit => ?_⟩
          · simpa only [values, show j < b by dsimp [i] at before; omega, dite_true] using hit
          · simpa only [values, show j' < b by dsimp [i] at jFit; omega, dite_true] using later j' after jFit
      refine ⟨u, work + cost, by omega, previous.append step, next, args, carry, ?_, ?_⟩
      · intro j jFit
        have index : i.val = k := rfl
        by_cases same : j = i
        · subst j
          rw [word, result]
        · have diff : j.val ≠ i.val := fun eq => same (Fin.ext eq)
          rw [rest _ (by omega)]
          exact done j (by omega)
      · intro j outside
        have index : i.val = k := rfl
        rw [rest _ (by omega), frame j (by omega)]
  obtain ⟨u, work, cap, path, here, args, _, filled, preserve⟩ := scan b (Nat.le_refl _)
  obtain ⟨t, exit, loc, _, frame⟩ := step_branchLt_false (input := input) (code := code)
    (s := u) (x := 7) (y := 3) (yesPC := 4) (noPC := 13)
    (by rw [here]; rfl) (by rw [args.index, args.width]; exact Nat.le_refl _) (by change 13 < 14; decide)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [loc]; rfl)
  have ran := (path.append (.cons exit (.zero t))).halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  exact ⟨t, states, work + 1 + 1, by omega, ran, trace, trace.peak_eq,
    fun j => by rw [frame]; exact filled j j.isLt, fun j outside => by rw [frame]; exact preserve j outside⟩

/-- Decode the shape and write a target row on the same fixed trace,
    sharing the existing depth decoder and register setup. -/
def decodeRowPhase (wide : 1 < 2 ^ bits) : Phase M :=
  (MicroDecode.shapePhase (hi := hi) (hw := hw) wide).link
    ((MicroDecode.rowSetupPhase (hi := hi) (hw := hw)).link (rowPhase wide))

theorem run_decodeRowPhase {b : Nat} (B : RowBanks b workCap)
    (shape : Fin (2 ^ b)) (level : Fin (levels b))
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M) (unsigned : 2 * b < 2 ^ bits)
    (heights : (reg s 0).val = B.heightBase) (width : (reg s 1).val = b)
    (codeReg : (reg s 2).val = shape.val) (out : (reg s 11).val = B.outputBase)
    (target : (reg s 12).val = level.val) :
    ∃ t states work, work ≤ 22 * b + 14 ∧
      run (decodeRowPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (decodeRowPhase (hi := hi) (hw := hw) wide).code input
        (Phase.initial s) states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ j : Fin b, (t.data[B.outputBase + j.val]?).map Fin.val = some (answer shape level j)) ∧
      (∀ addr, (addr < B.outputBase ∨ B.outputBase + b ≤ addr) →
        (addr < B.heightBase ∨ B.heightBase + b ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  obtain ⟨d, _, decodeWork, decodeBound, decoded, _, _, filled, keptD, regs⟩ :=
    MicroDecode.run_shapeCode wide input s heights width codeReg B.heightFits unsigned
  obtain ⟨p, setup, heightP, outP, goalP, widthP, dataP⟩ := MicroDecode.run_rowSetup input d
  obtain ⟨u, _, rowWork, rowBound, written, _, _, entries, keptU⟩ :=
    run_rowPhase B shape level wide input p
      (by rw [heightP, regs 0 (Or.inl (by decide)), heights])
      (by rw [outP, regs 11 (Or.inr (by decide)), out])
      (by rw [goalP, regs 12 (Or.inr (by decide)), target])
      (by rw [widthP, regs 1 (Or.inl (by decide)), width])
      (fun j => by rw [dataP]; exact filled j.val j.isLt)
  let row := rowPhase (hi := hi) (hw := hw) wide
  obtain ⟨v, _, _, dataV, suffix, _, _⟩ :=
    run_linked_pair (MicroDecode.rowSetupPhase (hi := hi) (hw := hw)) row.code
      (Nat.zero_lt_of_lt row.haltFits) setup written
  let right := (MicroDecode.rowSetupPhase (hi := hi) (hw := hw)).link row
  obtain ⟨t, states, _, dataT, ran, trace, peak⟩ :=
    run_linked_pair (MicroDecode.shapePhase (hi := hi) (hw := hw) wide) right.code
      (Nat.zero_lt_of_lt right.haltFits) decoded suffix
  exact ⟨t, states, decodeWork + (4 + rowWork), by omega, ran, trace, peak,
    fun j => by rw [dataT, dataV]; exact entries j,
    fun addr outsideRow outsideHeight => by rw [dataT, dataV, keptU addr outsideRow, dataP,
      keptD addr outsideHeight]⟩

/-- The sum of the linked row budgets is linear at canonical width.
    Directory writes and outer dispatch have their own cost. -/
theorem all_row_work_linear (n : Nat) :
    2 ^ blockWidth n * levels (blockWidth n) * (22 * blockWidth n + 14) ≤ 3456 * (n + 1) := by
  let w := blockWidth n
  have pos : 0 < w := blockWidth_pos n
  have each : 22 * w + 14 ≤ 36 * w := by omega
  have count : levels w ≤ 3 * w := by unfold levels; omega
  have rowBound := Nat.mul_le_mul count each
  rw [show 3 * w * (36 * w) = 108 * (w * w) by ac_rfl] at rowBound
  have bank : 2 ^ w * (w * w) ≤ 32 * (n + 1) := by
    simpa only [Nat.pow_two] using micro_table_entries_bound n
  calc
    (2 ^ w * levels w) * (22 * w + 14) = 2 ^ w * (levels w * (22 * w + 14)) := Nat.mul_assoc _ _ _
    _ ≤ 2 ^ w * (108 * (w * w)) := Nat.mul_le_mul_left _ rowBound
    _ = 108 * (2 ^ w * (w * w)) := by ac_rfl
    _ ≤ 108 * (32 * (n + 1)) := Nat.mul_le_mul_left _ bank
    _ = 3456 * (n + 1) := by rw [← Nat.mul_assoc]

/-- The linked writer reserves the outer sweep's live registers. -/
theorem decodeRow_register_frame (wide : 1 < 2 ^ bits) (input : Input M)
    {s t : State M} {work : Nat}
    (execution : run (decodeRowPhase (hi := hi) (hw := hw) wide).code input work
      (Phase.initial s) = some ⟨t, work⟩)
    (r : Fin 15) (saved : 11 ≤ r.val) : reg t r = reg s r := by
  apply run_register_frame execution r
  have cases : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by
    have stop := r.isLt
    rcases (show r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 by omega) with
      h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  unfold decodeRowPhase
  apply link_register_frame
  · rcases cases with rfl | rfl | rfl | rfl <;> rfl'
  · apply link_register_frame
    · rcases cases with rfl | rfl | rfl | rfl <;> rfl'
    · rcases cases with rfl | rfl | rfl | rfl <;> rfl'


end PaperB.StaticLookup.MicroLevel.Ram
