module

public import PaperB.StaticMicroMinimum
public import PaperB.RamForestSweepBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamBlockScan

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open WordOps (add_no_wrap)

/-- Shape of an already traversed suffix, with one sign per transition. -/
private def suffixShape {n : Nat} (values : Fin n → Nat) (first signs : Nat)
    (fit : first + signs < n) : Nat :=
  encodeChanges <| List.ofFn fun i : Fin signs =>
    decide (values ⟨first + i.val, by omega⟩ < values ⟨first + i.val + 1, by omega⟩)

private theorem suffix_zero {n : Nat} (values : Fin n → Nat) (first : Nat) (fit : first < n) :
    suffixShape values first 0 (by omega) = 0 := by
  simp [suffixShape, List.ofFn_zero, encodeChanges]

private theorem suffix_bound {n start count : Nat} (values : Fin n → Nat) (fit : start + count < n) :
    suffixShape values start count fit < 2 ^ count := by
  unfold suffixShape
  simpa only [List.length_ofFn] using encodeChanges_fits (List.ofFn fun i : Fin count =>
    decide (values ⟨start + i.val, by omega⟩ < values ⟨start + i.val + 1, by omega⟩))

private theorem suffix_cons {n start count : Nat} (values : Fin n → Nat) (fit : start + (count + 1) < n) :
    suffixShape values start (count + 1) fit =
      2 * suffixShape values (start + 1) count (by omega) +
        (if values ⟨start, by omega⟩ < values ⟨start + 1, by omega⟩ then 1 else 0) := by
  unfold suffixShape
  rw [List.ofFn_succ, encodeChanges]
  have indices :
      (List.ofFn fun i : Fin count =>
        decide (values ⟨start + i.succ.val, by omega⟩ <
          values ⟨start + i.succ.val + 1, by omega⟩)) =
      (List.ofFn fun i : Fin count =>
        decide (values ⟨start + 1 + i.val, by omega⟩ <
          values ⟨start + 1 + i.val + 1, by omega⟩)) := by
    congr 1
    funext i
    have e : start + i.succ.val = start + 1 + i.val := by
      have h : i.succ.val = i.val + 1 := rfl
      omega
    have l : (⟨start + i.succ.val, by omega⟩ : Fin n) =
        ⟨start + 1 + i.val, by omega⟩ := Fin.ext e
    have r : (⟨start + i.succ.val + 1, by omega⟩ : Fin n) =
        ⟨start + 1 + i.val + 1, by omega⟩ := Fin.ext (congrArg (· + 1) e)
    rw [l, r]
  rw [indices]
  simp only [Fin.val_zero, Nat.add_zero]
  split
  · rename_i ascending
    simp [ascending]
  · rename_i descending
    simp [descending]

private theorem suffix_shape {n b lo last : Nat} (values : Fin n → Nat)
    (ordered : lo ≤ last) (fits : last < n) (width : last + 1 - lo ≤ b) :
    suffixShape values lo (last - lo) (by omega) =
      (blockShape values lo (last + 1 - lo) (by omega) width).val := by
  have same : last + 1 - lo - 1 = last - lo := by omega
  unfold suffixShape blockShape
  dsimp only
  apply congrArg encodeChanges
  apply List.ext_getElem
  · simp only [List.length_ofFn]
    exact same.symm
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The input registers hold the depth bank, first position, and inclusive
last position. Visit the block backwards so each sign becomes the low bit
of the accumulated shape. Return the code and a position and depth attaining
the minimum. -/
def scanCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.mov 3 2, .add 4 0 3, .loadData 4 4, .mov 6 3, .mov 7 4, .imm 5 0,
    .imm 9 ⟨1, wide⟩, .branchLt 1 3 8 19, .sub 3 3 9, .add 8 0 3,
    .loadData 8 8, .add 5 5 5, .branchLt 8 4 13 14, .add 5 5 9, .mov 4 8,
    .branchLt 7 8 18 16, .mov 6 3, .mov 7 8, .goto 7, .halt]

def scanPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (scanCode (hi := hi) (hw := hw) wide) 19 rfl rfl rfl

private structure AtCursor {n : Nat} (values : Fin n → Nat) (base lo j last : Nat)
    (lastFit : last < n) (within : j ≤ last) (s : State M) : Prop where
  pc : s.pc = 7
  source : (reg s 0).val = base
  first : (reg s 1).val = lo
  cursor : (reg s 3).val = j
  following : (reg s 4).val = values ⟨j, by omega⟩
  shape : (reg s 5).val = suffixShape values j (last - j) (by omega)
  minimum : ∃ k : Fin n,
    (reg s 6).val = k.val ∧ (reg s 7).val = values k ∧ IsMinimum values j (last + 1) k
  one : (reg s 9).val = 1

private theorem scan_read (wide : 1 < 2 ^ bits) (input : Input M)
    {n base entry : Nat} (values : Fin n → Nat) (i : Fin n)
    {dst src : Fin 15} {s : State M}
    (placed : Placed (scanCode (hi := hi) (hw := hw) wide) entry (indexedDataRead dst 0 src))
    (pc : s.pc = entry) (exit : entry + 2 < 20)
    (source : (reg s 0).val = base) (cursor : (reg s src).val = i.val)
    (fits : base + n ≤ workCap)
    (depths : (s.data[base + i.val]?).map Fin.val = some (values i)) :
    ∃ t, Steps (scanCode (hi := hi) (hw := hw) wide) input 2 s t ∧ t.pc = entry + 2 ∧
      (reg t dst).val = values i ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, steps, loc, loaded, keep, data⟩ := indexedDataRead_steps (input := input) placed pc
    (by change entry + 2 < 20; exact exit) (by
      change (reg s 0).val + (reg s src).val < workCap
      have h := i.isLt
      rw [source, cursor]
      omega)
  rw [source, cursor] at loaded
  exact ⟨t, steps, loc, Option.some.inj
    ((congrArg (Option.map Fin.val) loaded).trans depths), keep, data⟩

private abbrev callerRegister (r : Fin 15) : Prop :=
  r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 10 ≤ r.val

private theorem init_scan (wide : 1 < 2 ^ bits) (input : Input M)
    {n base lo last : Nat} (values : Fin n → Nat) (fit : last < n) (s : State M)
    (source : (reg s 0).val = base) (first : (reg s 1).val = lo)
    (endPosition : (reg s 2).val = last) (room : base + n ≤ workCap)
    (depths : (s.data[base + last]?).map Fin.val = some (values ⟨last, fit⟩)) :
    ∃ t, Steps (scanCode (hi := hi) (hw := hw) wide) input 7 (Phase.initial s) t ∧
      AtCursor values base lo last last fit (Nat.le_refl _) t ∧ t.data = s.data ∧
      (∀ r, callerRegister r → reg t r = reg s r) := by
  let code := scanCode (hi := hi) (hw := hw) wide
  have size : code.size = 20 := rfl
  obtain ⟨a, op, apc, cursor, keepA, dA⟩ := step_mov_at (input := input) (code := code)
    (s := Phase.initial s) (d := 3) (src := 2) rfl (by change 1 < 20; decide)
  have curA : (reg a 3).val = last := by rw [cursor]; exact endPosition
  have atRead : Placed code 1 (indexedDataRead 4 0 3) := by
    intro off instr atOp
    have bound := (List.getElem?_eq_some_iff.mp atOp).1
    change off < 2 at bound
    have which : off = 0 ∨ off = 1 := by omega
    rcases which with rfl | rfl <;> exact atOp
  have addrA : (reg a 0).val = base := by rw [keepA 0 (by decide)]; exact source
  obtain ⟨b, read, bpc, depth, keepB, dB⟩ := scan_read wide input values ⟨last, fit⟩ (dst := 4) (src := 3)
    atRead apc (by decide) addrA curA room (by rw [dA]; exact depths)
  obtain ⟨c, opC, cpc, best, keepC, dC⟩ := step_mov_at (input := input) (code := code)
    (s := b) (d := 6) (src := 3) (by rw [bpc]; rfl) (by rw [bpc, size]; decide)
  obtain ⟨d, opD, dpc, minD, keepD, dD⟩ := step_mov_at (input := input) (code := code)
    (s := c) (d := 7) (src := 4) (by rw [cpc, bpc]; rfl) (by rw [cpc, bpc, size]; decide)
  obtain ⟨e, opE, epc, zero, keepE, dE⟩ := step_imm_at (input := input) (code := code)
    (s := d) (d := 5) (w := 0) (by rw [dpc, cpc, bpc]; rfl) (by rw [dpc, cpc, bpc, size]; decide)
  obtain ⟨t, opF, tpc, one, keepF, dF⟩ := step_imm_at (input := input) (code := code)
    (s := e) (d := 9) (w := ⟨1, wide⟩) (by rw [epc, dpc, cpc, bpc]; rfl)
    (by rw [epc, dpc, cpc, bpc, size]; decide)
  have keep : ∀ r, callerRegister r → reg t r = reg s r := by
    intro r p
    rw [keepF _ (by intro h; subst r; exact (by decide : ¬ callerRegister _) p), keepE _ (by intro h; subst r; exact (by decide : ¬ callerRegister _) p),
      keepD _ (by intro h; subst r; exact (by decide : ¬ callerRegister _) p), keepC _ (by intro h; subst r; exact (by decide : ¬ callerRegister _) p),
      keepB _ (by intro h; subst r; exact (by decide : ¬ callerRegister _) p), keepA _ (by intro h; subst r; exact (by decide : ¬ callerRegister _) p)]
    rfl
  refine ⟨t, ?_, ?_, dF.trans (dE.trans (dD.trans (dC.trans (dB.trans dA)))), keep⟩
  · exact (Steps.cons op read).append
      (.cons opC (.cons opD (.cons opE (.cons opF (.zero t)))))
  · refine ⟨by rw [tpc, epc, dpc, cpc, bpc], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [keep 0 (by decide)]
      exact source
    · rw [keep 1 (by decide)]
      exact first
    · rw [keepF 3 (by decide), keepE 3 (by decide), keepD 3 (by decide),
        keepC 3 (by decide), keepB 3 (by decide)]
      exact curA
    · rw [keepF 4 (by decide), keepE 4 (by decide), keepD 4 (by decide), keepC 4 (by decide)]
      exact depth
    · rw [keepF 5 (by decide), zero]
      simpa only [Nat.sub_self, suffix_zero] using (show (0 : Machine.Word bits).val = 0 by rfl)
    · refine ⟨⟨last, fit⟩, ?_, ?_, Nat.le_refl _, Nat.lt_succ_self _, ?_⟩
      · rw [keepF 6 (by decide), keepE 6 (by decide), keepD 6 (by decide),
          best, keepB 3 (by decide)]
        exact curA
      · rw [keepF 7 (by decide), keepE 7 (by decide), minD, keepC 4 (by decide)]
        exact depth
      · intro x left right
        have eq : x = ⟨last, fit⟩ := Fin.ext (by
          change last ≤ x.val at left
          change x.val < last + 1 at right
          change x.val = last
          omega)
        rw [eq]
        exact Nat.le_refl _
    · rw [one]

private theorem read_previous (wide : 1 < 2 ^ bits) (input : Input M)
    {n base lo j last : Nat} (values : Fin n → Nat) (lastFit : last < n) (within : j + 1 ≤ last)
    {s : State M} (S : AtCursor values base lo (j + 1) last lastFit within s)
    (more : lo < j + 1) (room : base + n ≤ workCap)
    (depth : (s.data[base + j]?).map Fin.val = some (values ⟨j, by omega⟩)) :
    ∃ t, Steps (scanCode (hi := hi) (hw := hw) wide) input 4 s t ∧ t.pc = 11 ∧
      (reg t 3).val = j ∧ (reg t 8).val = values ⟨j, by omega⟩ ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 3 → r ≠ 8 → reg t r = reg s r) := by
  let code := scanCode (hi := hi) (hw := hw) wide
  have size : code.size = 20 := rfl
  obtain ⟨a, go, loc, keepA, frameA⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 1) (y := 3) (yesPC := 8) (noPC := 19) (by rw [S.pc]; rfl)
    (by rw [S.first, S.cursor]; exact more) (by rw [size]; decide)
  obtain ⟨b, back, bpc, cursor, keepB, frameB⟩ := step_sub15_at (input := input)
    (code := code) (s := a) (d := 3) (lhs := 3) (rhs := 9) (by rw [loc]; rfl)
    (by rw [loc, size]; decide)
  have pos : (reg a 9).val ≤ (reg a 3).val := by rw [keepA, keepA, S.one, S.cursor]; omega
  have cursorB : (reg b 3).val = j := by
    rw [cursor, sub_val_exact pos, keepA, keepA, S.cursor, S.one]
    omega
  have sourceB : (reg b 0).val = base := by rw [keepB 0 (by decide), keepA 0, S.source]
  have placed : Placed code 9 (indexedDataRead 8 0 3) := by
    intro off instr atOp
    have bound := (List.getElem?_eq_some_iff.mp atOp).1
    change off < 2 at bound
    have which : off = 0 ∨ off = 1 := by omega
    rcases which with rfl | rfl <;> exact atOp
  obtain ⟨t, fetch, tpc, curr, keepT, frameT⟩ := scan_read wide input values ⟨j, by omega⟩ (dst := 8) (src := 3)
    placed (bpc.trans (by rw [loc])) (by decide) sourceB cursorB room
    (by rw [frameB, frameA]; exact depth)
  refine ⟨t, (Steps.cons go (.cons back (.zero b))).append fetch, tpc, ?_, curr,
    frameT.trans (frameB.trans frameA), ?_⟩
  · rw [keepT 3 (by decide)]
    exact cursorB
  · intro r h3 h8
    exact (keepT r h8).trans ((keepB r h3).trans (keepA r))

private theorem compose_shape (wide : 1 < 2 ^ bits) (input : Input M)
    {n j last : Nat} (values : Fin n → Nat) (fit : last < n) (within : j + 1 ≤ last)
    (width : last - j ≤ bits) {s : State M} (pc : s.pc = 11)
    (shape : (reg s 5).val = suffixShape values (j + 1) (last - (j + 1)) (by omega))
    (cur : (reg s 8).val = values ⟨j, by omega⟩)
    (follow : (reg s 4).val = values ⟨j + 1, by omega⟩)
    (one : (reg s 9).val = 1) :
    ∃ t work, work ≤ 4 ∧ Steps (scanCode (hi := hi) (hw := hw) wide) input work s t ∧ t.pc = 15 ∧
      (reg t 4).val = values ⟨j, by omega⟩ ∧
      (reg t 5).val = suffixShape values j (last - j) (by omega) ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 4 → r ≠ 5 → reg t r = reg s r) := by
  let code := scanCode (hi := hi) (hw := hw) wide
  have size : code.size = 20 := rfl
  let a := values ⟨j, by omega⟩
  let b := values ⟨j + 1, by omega⟩
  let digits := suffixShape values (j + 1) (last - (j + 1)) (by omega)
  have budget : 2 * digits + 1 < 2 ^ bits := by
    have small : digits < 2 ^ (last - (j + 1)) := suffix_bound _ _
    have cap := Nat.pow_le_pow_right (by decide : 0 < 2) width
    have split : last - j = last - (j + 1) + 1 := by omega
    rw [split, Nat.pow_succ, Nat.mul_two] at cap
    omega
  have suffix :
      suffixShape values j (last - j) (by omega) = 2 * digits + (if a < b then 1 else 0) := by
    have split : last - j = last - (j + 1) + 1 := by omega
    have reindex (p q : Nat) (fitP : j + p < n) (fitQ : j + q < n) (same : p = q) :
        suffixShape values j p fitP = suffixShape values j q fitQ := by
      subst q
      rfl
    exact (reindex _ _ (by omega) (by omega) split).trans (suffix_cons values (by omega))
  obtain ⟨u, double, upc, value, keepU, dataU⟩ := step_add15_at (input := input) (code := code)
    (s := s) (d := 5) (lhs := 5) (rhs := 5) (by rw [pc]; rfl) (by rw [pc, size]; decide)
  have doubled : (reg u 5).val = 2 * digits := by
    rw [value, add_no_wrap _ _ (by rw [shape]; change digits + digits < 2 ^ bits; omega),
      shape]
    change digits + digits = 2 * digits
    omega
  obtain ⟨v, work, extend, costV, vpc, shapeV, frameV, keepV⟩ :
      ∃ v work, Steps code input work u v ∧ work ≤ 2 ∧ v.pc = 14 ∧
        (reg v 5).val = suffixShape values j (last - j) (by omega) ∧ v.data = u.data ∧
        (∀ r : Fin 15, r ≠ 5 → reg v r = reg u r) := by
    by_cases rising : a < b
    · obtain ⟨m, branch, mpc, keepM, frameM⟩ := step_branchLt_true (input := input)
        (code := code) (s := u) (x := 8) (y := 4) (yesPC := 13) (noPC := 14)
        (by rw [upc, pc]; rfl) (by rw [keepU 8 (by decide), keepU 4 (by decide), cur, follow]; exact rising)
        (by rw [size]; decide)
      obtain ⟨v, add, exitPC, addValue, keep, frame⟩ := step_add15_at (input := input)
        (code := code) (s := m) (d := 5) (lhs := 5) (rhs := 9)
        (by rw [mpc]; rfl) (by rw [mpc, size]; decide)
      have oldShape : (reg m 5).val = 2 * digits := (congrArg Fin.val (keepM 5)).trans doubled
      have oldOne : (reg m 9).val = 1 := by rw [keepM 9, keepU 9 (by decide), one]
      refine ⟨v, 2, .cons branch (.cons add (.zero v)), Nat.le_refl _, by rw [exitPC, mpc],
        ?_, frame.trans frameM, fun r other => (keep r other).trans (keepM r)⟩
      rw [addValue, add_no_wrap _ _ (by rwa [oldShape, oldOne]), oldShape, oldOne,
        suffix, ite_eq_left rising]
    · obtain ⟨v, branch, vpc, keep, frame⟩ := step_branchLt_false (input := input)
        (code := code) (s := u) (x := 8) (y := 4) (yesPC := 13) (noPC := 14)
        (by rw [upc, pc]; rfl) (by rw [keepU 8 (by decide), keepU 4 (by decide), cur, follow]; exact Nat.le_of_not_gt rising)
        (by rw [size]; decide)
      refine ⟨v, 1, .cons branch (.zero v), by decide, vpc, ?_, frame, fun r _ => keep r⟩
      rw [keep, doubled, suffix, ite_eq_right rising, Nat.add_zero]
  obtain ⟨t, move, tpc, load, keepT, frameT⟩ := step_mov_at (input := input)
    (code := code) (s := v) (d := 4) (src := 8) (by rw [vpc]; rfl) (by rw [vpc, size]; decide)
  refine ⟨t, work + 1 + 1, by omega, (Steps.cons double extend).append (.cons move (.zero t)),
    by rw [tpc, vpc], ?_, ?_, frameT.trans (frameV.trans dataU), ?_⟩
  · rw [load, keepV 8 (by decide), keepU 8 (by decide)]
    exact cur
  · rw [keepT 5 (by decide)]
    exact shapeV
  · intro r h4 h5
    exact (keepT r h4).trans ((keepV r h5).trans (keepU r h5))

private theorem choose_minimum (wide : 1 < 2 ^ bits) (input : Input M)
    {n j last : Nat} (values : Fin n → Nat) (fit : j < n) (within : j + 1 ≤ last)
    {s : State M} (pc : s.pc = 15) (cursor : (reg s 3).val = j)
    (cur : (reg s 8).val = values ⟨j, fit⟩)
    (previous : ∃ k : Fin n, (reg s 6).val = k.val ∧ (reg s 7).val = values k ∧
      IsMinimum values (j + 1) (last + 1) k) :
    ∃ t work, work ≤ 4 ∧ Steps (scanCode (hi := hi) (hw := hw) wide) input work s t ∧ t.pc = 7 ∧
      (∃ k : Fin n, (reg t 6).val = k.val ∧ (reg t 7).val = values k ∧
        IsMinimum values j (last + 1) k) ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 6 → r ≠ 7 → reg t r = reg s r) := by
  let code := scanCode (hi := hi) (hw := hw) wide
  have size : code.size = 20 := rfl
  obtain ⟨k, index, value, minimal⟩ := previous
  let current : Fin n := ⟨j, fit⟩
  have point : IsMinimum values j (j + 1) current := by
    refine ⟨Nat.le_refl _, Nat.lt_succ_self _, ?_⟩
    intro i lower upper
    have same : i = current := Fin.ext (by change i.val = j; omega)
    rw [same]
    exact Nat.le_refl _
  have combined := minimum_of_cover point minimal (Nat.le_refl _) (by omega)
  obtain ⟨v, work, found, bound, loc, best, frame, keep⟩ :
      ∃ v work, Steps code input work s v ∧ work ≤ 3 ∧ v.pc = 18 ∧
        (∃ i : Fin n, (reg v 6).val = i.val ∧ (reg v 7).val = values i ∧
          IsMinimum values j (last + 1) i) ∧ v.data = s.data ∧
        (∀ r : Fin 15, r ≠ 6 → r ≠ 7 → reg v r = reg s r) := by
    by_cases oldBetter : values k < values current
    · obtain ⟨a, choose, apc, keepA, dataA⟩ :=
        step_branchLt_true (input := input) (code := code) (s := s)
          (x := 7) (y := 8) (yesPC := 18) (noPC := 16) (by rw [pc]; rfl)
          (by rw [value, cur]; exact oldBetter) (by rw [size]; decide)
      have select : smallerIndex values current k = k := by
        unfold smallerIndex
        exact ite_eq_right (Nat.not_le_of_gt oldBetter)
      rw [select] at combined
      exact ⟨a, 1, .cons choose (.zero a), by decide, apc,
        ⟨k, by rw [keepA, index], by rw [keepA, value], combined⟩,
        dataA, fun r _ _ => keepA r⟩
    · obtain ⟨a, choose, apc, keepA, frameA⟩ :=
        step_branchLt_false (input := input) (code := code) (s := s)
          (x := 7) (y := 8) (yesPC := 18) (noPC := 16) (by rw [pc]; rfl)
          (by rw [value, cur]; exact Nat.le_of_not_gt oldBetter) (by rw [size]; decide)
      obtain ⟨b, moveIndex, bpc, here, keepB, frameB⟩ :=
        step_mov_at (input := input) (code := code) (s := a) (d := 6) (src := 3)
          (by rw [apc]; rfl) (by rw [apc, size]; decide)
      obtain ⟨v, moveValue, vpc, val, keepV, frameV⟩ :=
        step_mov_at (input := input) (code := code) (s := b) (d := 7) (src := 8)
          (by rw [bpc, apc]; rfl) (by rw [bpc, apc, size]; decide)
      have select : smallerIndex values current k = current := by
        unfold smallerIndex
        exact ite_eq_left (Nat.le_of_not_gt oldBetter)
      rw [select] at combined
      refine ⟨v, 3, .cons choose (.cons moveIndex (.cons moveValue (.zero v))),
        Nat.le_refl _, by rw [vpc, bpc, apc], ⟨current, ?_, ?_, combined⟩,
        frameV.trans (frameB.trans frameA), ?_⟩
      · rw [keepV 6 (by decide), here, keepA 3]
        exact cursor
      · rw [val, keepB 8 (by decide), keepA 8]
        exact cur
      · intro r h6 h7
        exact (keepV r h7).trans ((keepB r h6).trans (keepA r))
  let t : State M := {v with pc := 7}
  have go : step code input v = some (.next t) :=
    step_goto_at (by rw [loc]; rfl) (by rw [size]; decide)
  exact ⟨t, work + 1, by omega, found.append (.cons go (.zero t)), rfl, best, frame, keep⟩

private theorem scan_one (wide : 1 < 2 ^ bits) (input : Input M)
    {n base lo j last : Nat} (values : Fin n → Nat) (fit : last < n)
    (within : j + 1 ≤ last) (loBound : lo ≤ j) (width : last - lo ≤ bits)
    {s : State M} (S : AtCursor values base lo (j + 1) last fit within s)
    (room : base + n ≤ workCap) (depth : (s.data[base + j]?).map Fin.val = some (values ⟨j, by omega⟩)) :
    ∃ t work, work ≤ 12 ∧ Steps (scanCode (hi := hi) (hw := hw) wide) input work s t ∧
      AtCursor values base lo j last fit (by omega) t ∧ t.data = s.data ∧
      (∀ r, callerRegister r → reg t r = reg s r) := by
  obtain ⟨a, walk, apc, addr, cur, frameA, keepA⟩ :=
    read_previous wide input values fit within S (by omega) room depth
  obtain ⟨b, shapeWork, shapeBound, encode, bpc, nextValue, mask, frameB, keepB⟩ :=
    compose_shape wide input values fit within (by omega) apc
      (by rw [keepA 5 (by decide) (by decide), S.shape]) cur
      (by rw [keepA 4 (by decide) (by decide), S.following])
      (by rw [keepA 9 (by decide) (by decide), S.one])
  have addrB : (reg b 3).val = j := by rw [keepB 3 (by decide) (by decide), addr]
  have curB : (reg b 8).val = values ⟨j, by omega⟩ := by
    rw [keepB 8 (by decide) (by decide), cur]
  obtain ⟨old, oldIndex, oldDepth, oldBest⟩ := S.minimum
  have bestB : ∃ k : Fin n, (reg b 6).val = k.val ∧ (reg b 7).val = values k ∧
      IsMinimum values (j + 1) (last + 1) k :=
    ⟨old, by rw [keepB 6 (by decide) (by decide), keepA 6 (by decide) (by decide), oldIndex],
      by rw [keepB 7 (by decide) (by decide), keepA 7 (by decide) (by decide), oldDepth], oldBest⟩
  obtain ⟨t, minWork, minBound, minimize, tpc, best, frameC, keepC⟩ :=
    choose_minimum wide input values (by omega) within bpc addrB curB bestB
  have frame : ∀ r, callerRegister r → reg t r = reg s r := by
    intro r p
    rw [keepC _ (by intro h; subst r; exact (by decide : ¬ callerRegister _) p) (by intro h; subst r; exact (by decide : ¬ callerRegister _) p),
      keepB _ (by intro h; subst r; exact (by decide : ¬ callerRegister _) p) (by intro h; subst r; exact (by decide : ¬ callerRegister _) p),
      keepA _ (by intro h; subst r; exact (by decide : ¬ callerRegister _) p) (by intro h; subst r; exact (by decide : ¬ callerRegister _) p)]
  refine ⟨t, 4 + shapeWork + minWork, by omega, (walk.append encode).append minimize,
    ⟨tpc, ?_, ?_, ?_, ?_, ?_, best, ?_⟩, frameC.trans (frameB.trans frameA), frame⟩
  · rw [frame 0 (by decide), S.source]
  · rw [frame 1 (by decide), S.first]
  · rw [keepC 3 (by decide) (by decide), addrB]
  · rw [keepC 4 (by decide) (by decide), nextValue]
  · rw [keepC 5 (by decide) (by decide), mask]
  · rw [keepC 9 (by decide) (by decide), keepB 9 (by decide) (by decide),
      keepA 9 (by decide) (by decide), S.one]

/-- Exact readback for every nonempty Euler block, including a short final
block. All arithmetic, word reads, branches and halt are charged. -/
theorem run_scanPhase (wide : 1 < 2 ^ bits) (input : Input M)
    {n b base lo last : Nat} (values : Fin n → Nat) (fit : last < n)
    (ordered : lo ≤ last) (small : last + 1 - lo ≤ b) (width : b ≤ bits)
    (s : State M) (room : base + n ≤ workCap)
    (source : (reg s 0).val = base) (first : (reg s 1).val = lo)
    (endPosition : (reg s 2).val = last)
    (depths : ∀ i : Fin n, (s.data[base + i.val]?).map Fin.val = some (values i)) :
    ∃ t states work, work ≤ 12 * (last - lo) + 9 ∧
      run (scanPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (scanPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      t.pc = 19 ∧ (reg t 5).val = (blockShape values lo (last + 1 - lo) (by omega) small).val ∧
      (∃ k : Fin n, (reg t 6).val = k.val ∧ (reg t 7).val = values k ∧
        IsMinimum values lo (last + 1) k) ∧
      t.data = s.data ∧ (∀ r, callerRegister r → reg t r = reg s r) := by
  let code := scanCode (hi := hi) (hw := hw) wide
  obtain ⟨a, init, initAt, initData, initRegs⟩ :=
    init_scan wide input values fit s source first endPosition room (depths ⟨last, fit⟩)
  have sweep : ∀ k (bound : lo + k ≤ last) (u : State M),
      AtCursor values base lo (lo + k) last fit bound u → u.data = s.data →
      ∃ v work, work ≤ 12 * k ∧ Steps code input work u v ∧
        AtCursor values base lo lo last fit ordered v ∧ v.data = s.data ∧
        (∀ r, callerRegister r → reg v r = reg u r) := by
    intro k
    induction k with
    | zero =>
      intro _ u A data
      exact ⟨u, 0, Nat.le_refl _, .zero u, A, data, fun _ _ => rfl⟩
    | succ k ih =>
      intro bound u A data
      have depth : (u.data[base + (lo + k)]?).map Fin.val = some (values ⟨lo + k, by omega⟩) := by
        rw [data]
        exact depths ⟨lo + k, by omega⟩
      obtain ⟨v, localWork, localBound, go, next, unchanged, regs⟩ :=
        scan_one wide input values fit bound (Nat.le_add_right _ _) (by omega) A room depth
      obtain ⟨w, work, cost, rest, done, finalData, finalRegs⟩ :=
        ih (by omega) v next (unchanged.trans data)
      exact ⟨w, localWork + work, by omega, go.append rest, done, finalData,
        fun r p => (finalRegs r p).trans (regs r p)⟩
  have index : lo + (last - lo) = last := by omega
  have initAt' : AtCursor values base lo (lo + (last - lo)) last fit (by omega) a := by
    have transfer (j : Nat) (le : j ≤ last) (same : j = last) :
        AtCursor values base lo j last fit le a := by
      subst j
      exact initAt
    exact transfer _ (by omega) index
  obtain ⟨u, work, cost, body, done, unchanged, bodyRegs⟩ :=
    sweep (last - lo) (by omega) a initAt' initData
  obtain ⟨t, stop, tpc, finalRegs, finalData⟩ :=
    step_branchLt_false (input := input) (code := code) (s := u)
      (x := 1) (y := 3) (yesPC := 8) (noPC := 19)
      (by rw [done.pc]; rfl) (by rw [done.first, done.cursor]; exact Nat.le_refl _) (by change 19 < 20; decide)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  have ran := ((init.append body).append (.cons stop (.zero t))).halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  refine ⟨t, states, 7 + work + 1 + 1, by omega, ran, trace, trace.peak_eq, tpc, ?_, ?_,
    finalData.trans unchanged, fun r p => (finalRegs r).trans ((bodyRegs r p).trans (initRegs r p))⟩
  · rw [finalRegs, done.shape]
    exact suffix_shape values ordered fit small
  · obtain ⟨k, place, value, best⟩ := done.minimum
    exact ⟨k, by rw [finalRegs, place], by rw [finalRegs, value], best⟩

end PaperB.StaticLookup.RamBlockScan
