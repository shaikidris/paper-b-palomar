module

public import PaperB.RamPackedMicroMinimum
public import PaperB.RamForestSweepBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace PaperB.StaticLookup.MicroRow

/-- Before writing column `i`, this is the minimum of the prefix already
scanned from `lo`. For empty prefixes the carried offset is `lo`. -/
def before {b : Nat} (values : Fin b → Nat) (lo : Fin b) (i : Nat) (fit : i ≤ b) : Fin b :=
  if nonempty : lo.val < i then
    scanMinimum values lo.val (i - lo.val - 1) (by omega)
  else lo

theorem before_zero {b : Nat} (values : Fin b → Nat) (lo : Fin b) :
    before values lo 0 (Nat.zero_le b) = lo := by simp [before]

theorem before_same {b : Nat} (values : Fin b → Nat) (lo : Fin b)
    (i : Fin b) (early : i.val < lo.val) :
    before values lo (i.val + 1) i.isLt = before values lo i.val (Nat.le_of_lt i.isLt) := by
  have empty : ¬ lo.val < i.val := by omega
  have stillEmpty : ¬ lo.val < i.val + 1 := by omega
  simp only [before, empty, stillEmpty, dite_false]

private theorem scan_span_congr {b lo a c : Nat} (values : Fin b → Nat)
    (span : a = c) (fitA : lo + a < b) (fitC : lo + c < b) :
    scanMinimum values lo a fitA = scanMinimum values lo c fitC := by
  subst c
  rfl

theorem before_next {b : Nat} (values : Fin b → Nat) (lo i : Fin b) (lower : lo.val ≤ i.val) :
    before values lo (i.val + 1) i.isLt =
      smallerIndex values (before values lo i.val (Nat.le_of_lt i.isLt)) i := by
  by_cases eq : lo = i
  · subst i
    have one : lo.val + 1 - lo.val - 1 = 0 := by omega
    simp only [before, Nat.lt_succ_self, dite_true, one, Nat.lt_irrefl, dite_false]
    change lo = smallerIndex values lo lo
    simp [smallerIndex]
  · have after : lo.val < i.val := Nat.lt_of_le_of_ne lower (fun h => eq (Fin.ext h))
    have head : lo.val < i.val + 1 := by omega
    simp only [before, head, after, dite_true]
    let extra := i.val - lo.val - 1
    have extraEq : i.val + 1 - lo.val - 1 = extra + 1 := by dsimp [extra]; omega
    have indexEq : lo.val + extra + 1 = i.val := by dsimp [extra]; omega
    -- The last branch of the sequential minimum compares the earlier
    -- prefix against exactly the new column.
    rw [scan_span_congr values extraEq (by omega) (by omega)]
    simp only [scanMinimum]
    have newIndex : (⟨lo.val + extra + 1, by omega⟩ : Fin b) = i := Fin.ext indexEq
    rw [newIndex]

/-- The emitted value coincides with the specification in the microtable,
including cells strictly below the row's starting offset. -/
theorem before_answer {b : Nat} (code : Fin (2 ^ b)) (lo i : Fin b) :
    before (fun off => shapeHeight b code.val off.val) lo (i.val + 1) i.isLt =
      microRead (microTable b) code lo i (by simp [microTable])
        (by simp [microTable, microShape]) (by simp [microTable, microShape]) := by
  unfold before microRead
  simp only [microTable, microShape, Array.getElem_ofFn]
  by_cases h : lo.val ≤ i.val
  · have lt : lo.val < i.val + 1 := by omega
    simp only [h, lt, dite_true]
    have shift : i.val + 1 - lo.val - 1 = i.val - lo.val := by omega
    rw [scan_span_congr _ shift (by omega) (by omega)]
    let decoded (j : Fin b) : Nat :=
      (shapeDepthColumn b code.val)[j.val]'(by simp [shapeDepthColumn])
    change scanMinimum (fun j => shapeHeight b code.val j.val) lo.val (i.val - lo.val) _ =
      scanMinimum decoded lo.val (i.val - lo.val) _
    have decodedEq : decoded = (fun j : Fin b => shapeHeight b code.val j.val) := by
      funext j
      simp [decoded, shapeDepthColumn]
    rw [decodedEq]
  · have lt : ¬ lo.val < i.val + 1 := by omega
    simp only [h, lt, dite_false]

open RamProgram
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (step_imm_at step_mov_at step_branchLt_true step_branchLt_false)
open WordOps (add_no_wrap)
open Machine (Word)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- One increasing scan of a row of the microtable. The absolute addresses
of the decoded heights and of the output row are supplied by the caller. -/
def rowCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 4 ⟨1, wide⟩, .imm 7 0, .mov 5 2, .branchLt 7 3 4 15,
    .branchLt 7 2 11 5, .add 8 0 7, .loadData 8 8, .add 9 0 5, .loadData 9 9,
    .branchLt 8 9 10 11, .mov 5 7, .add 10 1 7, .storeData 10 5,
    .add 7 7 4, .goto 3, .halt]

/-- The caller can relocate the loop and patch its single halt. -/
def rowPhase (wide : 1 < 2 ^ bits) : FixedROM.Phase M :=
  FixedROM.Phase.ofLast (rowCode (hi := hi) (hw := hw) wide) 15 rfl rfl rfl

/-- The heights are read-only throughout the write. -/
structure RowBanks (b workCap : Nat) where
  heightBase : Nat
  outputBase : Nat
  heightFits : heightBase + b ≤ workCap
  outputFits : outputBase + b ≤ workCap
  disjoint : heightBase + b ≤ outputBase ∨ outputBase + b ≤ heightBase

def HeightsAt {b : Nat} (banks : RowBanks b workCap) (values : Fin b → Nat)
    (data : Array (Word bits)) : Prop :=
  ∀ j : Fin b, (data[banks.heightBase + j.val]?).map Fin.val = some (values j)

private structure RowRegs {b : Nat} (banks : RowBanks b workCap) (lo : Fin b)
    (s : State M) : Prop where
  heights : (reg s 0).val = banks.heightBase
  out : (reg s 1).val = banks.outputBase
  lower : (reg s 2).val = lo.val
  width : (reg s 3).val = b

private theorem RowRegs.frame {b : Nat} {banks : RowBanks b workCap} {lo : Fin b}
    {s t : State M} (old : RowRegs banks lo s)
    (keep : ∀ r : Fin 15, r.val < 4 → reg t r = reg s r) : RowRegs banks lo t :=
  ⟨by rw [keep 0 (by decide), old.heights], by rw [keep 1 (by decide), old.out],
    by rw [keep 2 (by decide), old.lower], by rw [keep 3 (by decide), old.width]⟩

private theorem read_height {b : Nat} {banks : RowBanks b workCap} {lo : Fin b}
    {values : Fin b → Nat} {s : State M} {j : Fin b} {idx dst : Fin 15} {atPC : Nat}
    (wide : 1 < 2 ^ bits) (input : Input M)
    (fetch₀ : (rowCode (hi := hi) (hw := hw) wide)[atPC]? = some (.add dst 0 idx))
    (fetch₁ : (rowCode (hi := hi) (hw := hw) wide)[atPC + 1]? = some (.loadData dst dst))
    (pc : s.pc = atPC) (next : atPC + 2 < 16)
    (rows : RowRegs banks lo s) (height : HeightsAt banks values s.data) (atIndex : (reg s idx).val = j.val) :
    ∃ t, Steps (rowCode (hi := hi) (hw := hw) wide) input 2 s t ∧ t.pc = atPC + 2 ∧
      (reg t dst).val = values j ∧ (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have size : code.size = 16 := rfl
  have placed : Placed code atPC (indexedDataRead dst 0 idx) := by
    intro k op h
    have fits : k < 2 := (List.getElem?_eq_some_iff.mp h).1
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.add_zero, fetch₀, Option.some.inj h]
    · rw [fetch₁, Option.some.inj h]
  have address : (reg s 0).val + (reg s idx).val = banks.heightBase + j.val := by
    rw [rows.heights, atIndex]
  have addressFits : banks.heightBase + j.val < workCap :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) banks.heightFits
  obtain ⟨t, steps, loc, cell, saved, data⟩ :=
    indexedDataRead_steps (input := input) (code := code) placed pc (by rwa [size])
      (by rw [address]; exact addressFits)
  have got := congrArg (Option.map Fin.val) cell
  rw [address, height j] at got
  exact ⟨t, steps, loc, Option.some.inj got, saved, data⟩

private theorem choose_minimum {b : Nat} {banks : RowBanks b workCap} {lo i : Fin b}
    {values : Fin b → Nat} {s : State M}
    (wide : 1 < 2 ^ bits) (input : Input M)
    (pc : s.pc = 3) (rows : RowRegs banks lo s) (height : HeightsAt banks values s.data)
    (cursor : (reg s 7).val = i.val)
    (prior : (reg s 5).val = (before values lo i.val (Nat.le_of_lt i.isLt)).val) :
    ∃ t work, work ≤ 8 ∧ Steps (rowCode (hi := hi) (hw := hw) wide) input work s t ∧ t.pc = 11 ∧
      (reg t 5).val = (before values lo (i.val + 1) i.isLt).val ∧
      (∀ r : Fin 15, r ≠ 5 → r ≠ 8 → r ≠ 9 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have size : code.size = 16 := rfl
  obtain ⟨a, scan, apc, ak, ad⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 7) (y := 3) (yesPC := 4) (noPC := 15)
    (by rw [pc]; rfl) (by rw [cursor, rows.width]; exact i.isLt) (by rw [size]; decide)
  have aCursor : (reg a 7).val = i.val := by rw [ak 7, cursor]
  have aLower : (reg a 2).val = lo.val := by rw [ak 2, rows.lower]
  by_cases early : i.val < lo.val
  · obtain ⟨t, skip, tpc, tk, td⟩ := step_branchLt_true (input := input) (code := code)
      (s := a) (x := 7) (y := 2) (yesPC := 11) (noPC := 5)
      (by rw [apc]; rfl) (by rwa [aCursor, aLower]) (by rw [size]; decide)
    refine ⟨t, 2, by decide, .cons scan (.cons skip (.zero t)), tpc, ?_,
      fun r _ _ _ => (tk r).trans (ak r), td.trans ad⟩
    rw [tk 5, ak 5, prior, before_same values lo i early]
  · have lower : lo.val ≤ i.val := by omega
    obtain ⟨bS, compare, bpc, bk, bd⟩ := step_branchLt_false (input := input) (code := code)
      (s := a) (x := 7) (y := 2) (yesPC := 11) (noPC := 5)
      (by rw [apc]; rfl) (by rwa [aCursor, aLower]) (by rw [size]; decide)
    have bData := bd.trans ad
    have bKeep (r : Fin 15) : reg bS r = reg s r := (bk r).trans (ak r)
    have bRows := rows.frame (fun r _ => bKeep r)
    have bCursor : (reg bS 7).val = i.val := by rw [bKeep, cursor]
    obtain ⟨c, readNew, cpc, fresh, ck, cd⟩ := read_height (idx := 7) (dst := 8)
      wide input rfl rfl bpc (by decide) bRows (by rw [bData]; exact height) bCursor
    have cData := cd.trans bData
    have cRows := rows.frame (fun r below => (ck r (by
      intro overlap
      subst r
      exact (by decide : ¬ (8 : Fin 15).val < 4) below)).trans (bKeep r))
    let best := before values lo i.val (Nat.le_of_lt i.isLt)
    have bestPC : (reg c 5).val = best.val := by rw [ck 5 (by decide), bKeep, prior]
    obtain ⟨d, readBest, dpc, old, dk, dd⟩ := read_height (idx := 5) (dst := 9)
      wide input rfl rfl cpc (by decide) cRows (by rw [cData]; exact height) bestPC
    have dData := dd.trans cData
    have freshD : (reg d 8).val = values i := by rw [dk 8 (by decide), fresh]
    have dKeep (r : Fin 15) (no8 : r ≠ 8) (no9 : r ≠ 9) : reg d r = reg s r :=
      (dk r no9).trans ((ck r no8).trans (bKeep r))
    have trail : Steps code input 6 s d :=
      (Steps.cons scan (Steps.cons compare (Steps.zero bS))).append (readNew.append readBest)
    have stepValue := before_next values lo i lower
    change before values lo (i.val + 1) i.isLt = smallerIndex values best i at stepValue
    by_cases better : values i < values best
    · obtain ⟨e, take, epc, ek, ed⟩ := step_branchLt_true (input := input) (code := code)
        (s := d) (x := 8) (y := 9) (yesPC := 10) (noPC := 11)
        (by rw [dpc]; rfl) (by rwa [freshD, old]) (by rw [size]; decide)
      obtain ⟨t, save, loc, chosen, tk, td⟩ := step_mov_at (input := input) (code := code)
        (s := e) (d := 5) (src := 7) (by rw [epc]; rfl) (by rw [epc, size]; decide)
      refine ⟨t, 8, by decide, trail.append (.cons take (.cons save (.zero t))),
        by rw [loc, epc], ?_,
        fun r no5 no8 no9 => (tk r no5).trans ((ek r).trans (dKeep r no8 no9)),
        td.trans (ed.trans dData)⟩
      rw [chosen, ek 7, dKeep 7 (by decide) (by decide), cursor, stepValue, smallerIndex,
        ite_eq_right (by omega)]
    · obtain ⟨t, stay, loc, tk, td⟩ := step_branchLt_false (input := input) (code := code)
        (s := d) (x := 8) (y := 9) (yesPC := 10) (noPC := 11)
        (by rw [dpc]; rfl) (by rw [freshD, old]; omega) (by rw [size]; decide)
      refine ⟨t, 7, by decide, trail.append (.cons stay (.zero t)), loc, ?_,
        fun r _ no8 no9 => (tk r).trans (dKeep r no8 no9), td.trans dData⟩
      rw [tk 5, dKeep 5 (by decide) (by decide), prior, stepValue, smallerIndex,
        ite_eq_left (by omega)]

private theorem commit_cell {b : Nat} {banks : RowBanks b workCap} {lo i : Fin b}
    (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    (pc : s.pc = 11) (rows : RowRegs banks lo s)
    (unit : (reg s 4).val = 1) (cursor : (reg s 7).val = i.val) :
    ∃ t, Steps (rowCode (hi := hi) (hw := hw) wide) input 4 s t ∧ t.pc = 3 ∧
      (reg t 7).val = i.val + 1 ∧
      (∀ r : Fin 15, r ≠ 7 → r ≠ 10 → reg t r = reg s r) ∧
      (t.data[banks.outputBase + i.val]?).map Fin.val = some (reg s 5).val ∧
      (∀ addr, addr ≠ banks.outputBase + i.val → t.data[addr]? = s.data[addr]?) := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have size : code.size = 16 := rfl
  have placed : Placed code 11 (indexedDataWrite 10 1 7 5) := by
    intro j op h
    have fit : j < 2 := (List.getElem?_eq_some_iff.mp h).1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [← Option.some.inj (show (indexedDataWrite (w := bits) (r := 15) 10 1 7 5)[0]? = _ from h)]
      rfl
    · rw [← Option.some.inj (show (indexedDataWrite (w := bits) (r := 15) 10 1 7 5)[1]? = _ from h)]
      rfl
  have addr : (reg s 1).val + (reg s 7).val = banks.outputBase + i.val := by rw [rows.out, cursor]
  have fit : (reg s 1).val + (reg s 7).val < workCap := by
    rw [addr]
    have := banks.outputFits
    have := i.isLt
    omega
  obtain ⟨a, stored, apc, upd, _, ak⟩ := indexedDataWrite_steps (input := input)
    (code := code) placed pc (by rw [size]; decide) (by decide : (5 : Fin 15) ≠ 10) fit
  obtain ⟨d, advance, loc, advanceValue, dk, dd⟩ := step_add_at (input := input)
    (code := code) (s := a) (dst := 7) (lhs := 7) (rhs := 4)
    (by rw [apc]; rfl) (by rw [apc, size]; exact (by decide : 14 < 16))
  let t : State M := {d with pc := 3}
  have back : step code input d = some (.next t) :=
    step_goto_at (by rw [loc, apc]; rfl) (by rw [size]; decide)
  have noWrap : (reg a 7).val + (reg a 4).val < 2 ^ bits := by
    rw [ak 7 (by decide : (7 : Fin 15) ≠ 10), ak 4 (by decide : (4 : Fin 15) ≠ 10), cursor, unit]
    exact Nat.lt_of_le_of_lt i.isLt (rows.width ▸ (reg s 3).isLt)
  refine ⟨t, stored.append (.cons advance (.cons back (.zero t))), rfl, ?_, ?_, ?_, ?_⟩
  · change (reg d 7).val = _
    rw [advanceValue, add_no_wrap _ _ noWrap, ak 7 (by decide : (7 : Fin 15) ≠ 10), ak 4 (by decide : (4 : Fin 15) ≠ 10), cursor, unit]
  · intro r no7 no10
    change reg d r = _
    exact (dk r no7).trans (ak r no10)
  · change (d.data[banks.outputBase + i.val]?).map Fin.val = _
    rw [dd, ← addr, upd, Array.getElem?_set_self (by rw [s.data_size]; exact fit)]
    rfl
  · intro whereCell other
    change d.data[whereCell]? = _
    rw [dd, upd, Array.getElem?_set_ne (by rw [s.data_size]; exact fit) (by rwa [addr, ne_comm])]

private theorem init_row {b : Nat} {banks : RowBanks b workCap} {lo : Fin b}
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M) (rows : RowRegs banks lo s) :
    ∃ t, Steps (rowCode (hi := hi) (hw := hw) wide) input 3 (FixedROM.Phase.initial s) t ∧
      t.pc = 3 ∧ RowRegs banks lo t ∧ (reg t 4).val = 1 ∧ (reg t 5).val = lo.val ∧
      (reg t 7).val = 0 ∧ t.data = s.data := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have size : code.size = 16 := rfl
  let start := FixedROM.Phase.initial s
  have startPC : start.pc = 0 := rfl
  obtain ⟨a, tick, apc, one, ak, ad⟩ := step_imm_at (input := input)
    (code := code) (s := start) (d := 4) (w := ⟨1, wide⟩)
    rfl (by rw [startPC, size]; decide)
  obtain ⟨b, zero, bpc, cursor, bk, bd⟩ := step_imm_at (input := input)
    (code := code) (s := a) (d := 7) (w := 0)
    (by rw [apc, startPC]; rfl) (by rw [apc, startPC, size]; decide)
  obtain ⟨t, setLo, loc, best, tk, td⟩ := step_mov_at (input := input)
    (code := code) (s := b) (d := 5) (src := 2)
    (by rw [bpc, apc, startPC]; rfl) (by rw [bpc, apc, startPC, size]; decide)
  refine ⟨t, .cons tick (.cons zero (.cons setLo (.zero t))), by rw [loc, bpc, apc, startPC],
    rows.frame ?_, ?_, ?_, ?_, td.trans (bd.trans ad)⟩
  · intro r small
    have n5 : r ≠ 5 := fun eq => by subst r; exact (by decide : ¬ (5 : Fin 15).val < 4) small
    have n7 : r ≠ 7 := fun eq => by subst r; exact (by decide : ¬ (7 : Fin 15).val < 4) small
    have n4 : r ≠ 4 := fun eq => by subst r; exact (by decide : ¬ (4 : Fin 15).val < 4) small
    exact (tk r n5).trans ((bk r n7).trans (ak r n4))
  · rw [tk 4 (by decide), bk 4 (by decide), one]
  · rw [best, bk 2 (by decide), ak 2 (by decide)]
    exact rows.lower
  · rw [tk 7 (by decide), cursor]
    rfl

/-- Fill one row of minima in the prepared output bank. The exact input
height bank is preserved and the trace charges every comparison, read,
write, cursor update, branch and halt. -/
theorem run_rowCode {b : Nat} (banks : RowBanks b workCap) (values : Fin b → Nat) (lo : Fin b)
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (heights : (reg s 0).val = banks.heightBase) (output : (reg s 1).val = banks.outputBase)
    (lower : (reg s 2).val = lo.val) (width : (reg s 3).val = b)
    (source : HeightsAt banks values s.data) :
    ∃ t states work, work ≤ 12 * b + 5 ∧
      run (rowCode (hi := hi) (hw := hw) wide) input work (FixedROM.Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (rowCode (hi := hi) (hw := hw) wide) input (FixedROM.Phase.initial s) states
        ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ j : Fin b, (t.data[banks.outputBase + j.val]?).map Fin.val =
        some (before values lo (j.val + 1) j.isLt).val) ∧
      (∀ addr, (addr < banks.outputBase ∨ banks.outputBase + b ≤ addr) →
        t.data[addr]? = s.data[addr]?) := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have size : code.size = 16 := rfl
  have scan : ∀ k (bound : k ≤ b), ∃ t work, work ≤ 12 * k + 3 ∧
      Steps code input work (FixedROM.Phase.initial s) t ∧ t.pc = 3 ∧
      RowRegs banks lo t ∧ (reg t 4).val = 1 ∧ (reg t 5).val = (before values lo k bound).val ∧
      (reg t 7).val = k ∧
      (∀ j : Fin b, j.val < k → (t.data[banks.outputBase + j.val]?).map Fin.val =
        some (before values lo (j.val + 1) j.isLt).val) ∧
      (∀ addr, (addr < banks.outputBase ∨ banks.outputBase + k ≤ addr) →
        t.data[addr]? = s.data[addr]?) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨t, work, loc, regs, unit, best, cursor, data⟩ :=
        init_row wide input s ⟨heights, output, lower, width⟩
      rw [← before_zero values lo] at best
      exact ⟨t, 3, by decide, work, loc, regs, unit, best, cursor,
        fun _ no => False.elim (Nat.not_lt_zero _ no), fun addr _ => by rw [data]⟩
    | succ k ih =>
      intro bound
      obtain ⟨t, work, workBound, path, pc, regs, unit, best, cursor, covered, frame⟩ := ih (by omega)
      let i : Fin b := ⟨k, bound⟩
      have keepHeight (j : Fin b) :
          banks.heightBase + j.val < banks.outputBase ∨
            banks.outputBase + k ≤ banks.heightBase + j.val := by
        have := j.isLt
        rcases banks.disjoint with first | second <;> omega
      have live : HeightsAt banks values t.data := fun j => by
        rw [frame _ (keepHeight j)]
        exact source j
      obtain ⟨m, cost, costBound, chosen, loc, chosenValue, sameRegs, sameData⟩ :=
        choose_minimum (i := i) wide input pc regs live cursor best
      have mRows := regs.frame (fun r small => sameRegs r
        (fun eq => by subst r; exact (by decide : ¬ (5 : Fin 15).val < 4) small)
        (fun eq => by subst r; exact (by decide : ¬ (8 : Fin 15).val < 4) small)
        (fun eq => by subst r; exact (by decide : ¬ (9 : Fin 15).val < 4) small))
      have mUnit : (reg m 4).val = 1 := by
        rw [sameRegs 4 (by decide) (by decide) (by decide), unit]
      have mCursor : (reg m 7).val = i.val := by
        rw [sameRegs 7 (by decide) (by decide) (by decide), cursor]
      obtain ⟨u, committed, back, next, kept, written, other⟩ :=
        commit_cell wide input loc mRows mUnit mCursor
      have uRows := mRows.frame (fun r small => kept r
        (fun eq => by subst r; exact (by decide : ¬ (7 : Fin 15).val < 4) small)
        (fun eq => by subst r; exact (by decide : ¬ (10 : Fin 15).val < 4) small))
      have uUnit : (reg u 4).val = 1 := by rw [kept 4 (by decide) (by decide), mUnit]
      have uBest : (reg u 5).val = (before values lo (k + 1) bound).val := by
        rw [kept 5 (by decide) (by decide)]
        exact chosenValue
      refine ⟨u, work + cost + 4, by omega, (path.append chosen).append committed,
        back, uRows, uUnit, uBest, next, ?_, ?_⟩
      · intro j past
        have iVal : i.val = k := rfl
        by_cases same : j = i
        · subst j
          rw [written, chosenValue]
        · have ne : j.val ≠ i.val := fun h => same (Fin.ext h)
          rw [other _ (by omega), sameData]
          exact covered j (by omega)
      · intro addr out
        have iVal : i.val = k := rfl
        rw [other _ (by omega), sameData, frame addr (by omega)]
  obtain ⟨u, work, bound, body, pc, regs, _, _, cursor, covered, frame⟩ := scan b (Nat.le_refl b)
  obtain ⟨t, exit, loc, _, data⟩ := step_branchLt_false (input := input) (code := code)
    (s := u) (x := 7) (y := 3) (yesPC := 4) (noPC := 15)
    (by rw [pc]; rfl) (by rw [cursor, regs.width]; exact Nat.le_refl b) (by rw [size]; decide)
  have halted : step code input t = some (.halted t) := step_halt_at (by rw [loc]; rfl)
  have runEq := (body.append (.cons exit (.zero t))).halts halted
  obtain ⟨states, replay⟩ := run_has_successfulTrace runEq
  exact ⟨t, states, work + 1 + 1, by omega, runEq, replay, replay.peak_eq,
    fun j => by rw [data]; exact covered j j.isLt, fun addr out => by rw [data]; exact frame addr out⟩

/-- A shape row produces the exact offsets consumed by the packed reader. -/
theorem run_shape_row {b : Nat} (banks : RowBanks b workCap)
    (code : Fin (2 ^ b)) (lo : Fin b)
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (heights : (reg s 0).val = banks.heightBase) (output : (reg s 1).val = banks.outputBase)
    (lower : (reg s 2).val = lo.val) (width : (reg s 3).val = b)
    (source : HeightsAt banks (fun j => shapeHeight b code.val j.val) s.data) :
    ∃ t states work, work ≤ 12 * b + 5 ∧
      run (rowPhase (hi := hi) (hw := hw) wide).code input work (FixedROM.Phase.initial s) =
        some ⟨t, work⟩ ∧
      SuccessfulTrace (rowPhase (hi := hi) (hw := hw) wide).code input (FixedROM.Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ j : Fin b, (t.data[banks.outputBase + j.val]?).map Fin.val =
        some (RamMicroMinimum.answerOffset code lo j).val) ∧
      (∀ addr, (addr < banks.outputBase ∨ banks.outputBase + b ≤ addr) →
        t.data[addr]? = s.data[addr]?) := by
  obtain ⟨t, states, work, bound, runEq, trace, peak, answers, frame⟩ :=
    run_rowCode banks _ lo wide input s heights output lower width source
  refine ⟨t, states, work, bound, runEq, trace, peak, ?_, frame⟩
  intro j
  exact (answers j).trans (congrArg (fun hit : Fin b => some hit.val) (before_answer code lo j))


end PaperB.StaticLookup.MicroRow
