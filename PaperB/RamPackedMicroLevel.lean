module

public import PaperB.StaticMicroLevel
public import PaperB.RamPackedMicroMinimum
public import PaperB.RamForestSweepBase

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

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

def levels (width : Nat) : Nat := 2 * width + 1

def shapeWords (width : Nat) : Nat :=
  levels width + levels width * width

def payloadWords (width : Nat) : Nat :=
  2 ^ width + 2 ^ width * shapeWords width

def shapeStart (base width code : Nat) : Nat :=
  base + 2 ^ width + code * shapeWords width

def rowStart (base width code level : Nat) : Nat :=
  shapeStart base width code + levels width + level * width

theorem payloadWords_le (n : Nat) :
    payloadWords (blockWidth n) ≤ 224 * (n + 1) := by
  let w := blockWidth n
  have pos : 0 < w := blockWidth_pos n
  have lin : w ≤ w * w := Nat.le_mul_of_pos_right w pos
  have row : levels w * w = 2 * (w * w) + w := by
    simp only [levels, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have cells : 1 + shapeWords w ≤ 7 * (w * w) := by
    unfold shapeWords
    rw [row]
    unfold levels
    omega
  have bound := Nat.mul_le_mul_left (2 ^ w) cells
  simp only [Nat.mul_add, Nat.mul_one] at bound
  rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ w) 7, Nat.mul_assoc] at bound
  have bank : 2 ^ w * (w * w) ≤ 32 * (n + 1) := by
    simpa only [Nat.pow_two] using micro_table_entries_bound n
  exact Nat.le_trans bound (by omega)

private theorem shapeStop {width base : Nat} (code : Fin (2 ^ width)) :
    shapeStart base width code.val + shapeWords width ≤ base + payloadWords width := by
  have bound := Nat.mul_le_mul_right (shapeWords width) (Nat.succ_le_of_lt code.isLt)
  rw [Nat.succ_mul] at bound
  unfold shapeStart payloadWords
  omega

private theorem shapeCell {width base : Nat} (code : Fin (2 ^ width)) :
    base + code.val < base + payloadWords width := by
  have fit := code.isLt
  unfold payloadWords
  omega

private theorem rowCell {width base : Nat} (code : Fin (2 ^ width)) (level : Fin (levels width)) :
    shapeStart base width code.val + level.val < base + payloadWords width := by
  have stop := shapeStop (base := base) code
  have fit := level.isLt
  unfold shapeWords at stop
  omega

private theorem answerCell {width base : Nat} (code : Fin (2 ^ width))
    (level : Fin (levels width)) (i : Fin width) :
    rowStart base width code.val level.val + i.val < base + payloadWords width := by
  have stop := shapeStop (base := base) code
  have rowFit := Nat.mul_le_mul_right width (Nat.succ_le_of_lt level.isLt)
  rw [Nat.succ_mul] at rowFit
  have posFit := i.isLt
  unfold rowStart
  unfold shapeWords at stop
  omega

structure Payload (input : Input M) (base width : Nat) : Prop where
  fits : base + payloadWords width ≤ inputCap
  shape : ∀ code : Fin (2 ^ width), (input.words[base + code.val]?).map Fin.val =
    some (shapeStart base width code.val)
  row : ∀ (code : Fin (2 ^ width)) (level : Fin (levels width)),
    (input.words[shapeStart base width code.val + level.val]?).map Fin.val =
      some (rowStart base width code.val level.val)
  cell : ∀ (code : Fin (2 ^ width)) (level : Fin (levels width)) (i : Fin width),
    (input.words[rowStart base width code.val level.val + i.val]?).map Fin.val =
      some (answer code level i)

/-- Registers 0–5 take table base, code, target, position offset, first
    depth and width. Return zero for a miss, or one plus the hit offset.
    Both normalization rejections bypass all three table reads. -/
def queryCode : Program M :=
  #[.add 2 2 5, .branchLt 2 4 12 2, .sub 2 2 4, .add 6 5 5,
    .branchLt 6 2 12 5, .add 0 0 1, .loadInput 0 0,
    .add 0 0 2, .loadInput 0 0, .add 0 0 3, .loadInput 0 0,
    .goto 13, .imm 0 0, .halt]

def queryPhase : Phase M :=
  Phase.ofLast (queryCode (hi := hi) (hw := hw)) 13 rfl rfl rfl

private theorem readPair (input : Input M) {pc value : Nat} {idx : Fin 15} {s : State M}
    (add : (queryCode (hi := hi) (hw := hw))[pc]? = some (.add 0 0 idx))
    (load : (queryCode (hi := hi) (hw := hw))[pc + 1]? = some (.loadInput 0 0))
    (here : s.pc = pc) (next : pc + 2 < 14)
    (fit : (reg s 0).val + (reg s idx).val < inputCap)
    (mem : (input.words[(reg s 0).val + (reg s idx).val]?).map Fin.val = some value) :
    ∃ t, Steps (queryCode (hi := hi) (hw := hw)) input 2 s t ∧ t.pc = pc + 2 ∧
      (reg t 0).val = value ∧ (∀ r : Fin 15, r ≠ 0 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := queryCode (hi := hi) (hw := hw)
  have placed : Placed code pc (indexedInputRead 0 0 idx) := by
    intro j op h
    have inside : j < 2 := (List.getElem?_eq_some_iff.mp h).1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [Nat.add_zero, add, Option.some.inj h]
    · rw [load, Option.some.inj h]
  obtain ⟨t, trace, loc, read, keep, frame⟩ :=
    indexedInputRead_steps (input := input) placed here next fit
  have word := congrArg (Option.map Fin.val) read
  rw [mem] at word
  exact ⟨t, trace, loc, Option.some.inj word, keep, frame⟩

private theorem lookup (input : Input M) {base width : Nat} (T : Payload input base width)
    (code : Fin (2 ^ width)) (level : Fin (levels width)) (i : Fin width)
    (s : State M) (atFive : s.pc = 5)
    (r0 : (reg s 0).val = base) (r1 : (reg s 1).val = code.val)
    (r2 : (reg s 2).val = level.val) (r3 : (reg s 3).val = i.val) :
    ∃ t, Steps (queryCode (hi := hi) (hw := hw)) input 7 s t ∧
      t.pc = 13 ∧ (reg t 0).val = answer code level i ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 0 → reg t r = reg s r) := by
  obtain ⟨a, shape, apc, addr, ka, da⟩ := readPair input (idx := 1) rfl rfl atFive (by decide)
    (by rw [r0, r1]; exact Nat.lt_of_lt_of_le (shapeCell code) T.fits)
    (by rw [r0, r1]; exact T.shape code)
  have addrA : (reg a 0).val + (reg a 2).val = shapeStart base width code.val + level.val := by
    rw [addr, ka 2 (by decide), r2]
  obtain ⟨b, row, bpc, line, kb, db⟩ := readPair input (idx := 2) (pc := 7) rfl rfl apc (by decide)
    (by rw [addrA]; exact Nat.lt_of_lt_of_le (rowCell code level) T.fits)
    (by rw [addrA]; exact T.row code level)
  have addrB : (reg b 0).val + (reg b 3).val = rowStart base width code.val level.val + i.val := by
    rw [line, kb 3 (by decide), ka 3 (by decide), r3]
  obtain ⟨c, cell, cpc, result, kc, dc⟩ := readPair input (idx := 3) (pc := 9) rfl rfl bpc (by decide)
    (by rw [addrB]; exact Nat.lt_of_lt_of_le (answerCell code level i) T.fits)
    (by rw [addrB]; exact T.cell code level i)
  let t : State M := {c with pc := 13}
  have finish : step (queryCode (hi := hi) (hw := hw)) input c = some (.next t) :=
    step_goto_at (by rw [cpc]; rfl) (by change 13 < 14; decide)
  exact ⟨t, ((shape.append row).append cell).append (.cons finish (.zero t)), rfl, result,
    dc.trans (db.trans da), fun r h => (kc r h).trans ((kb r h).trans (ka r h))⟩

private theorem reject (input : Input M) (s : State M) (atTwelve : s.pc = 12) :
    ∃ t, Steps (queryCode (hi := hi) (hw := hw)) input 1 s t ∧
      t.pc = 13 ∧ (reg t 0).val = 0 ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 0 → reg t r = reg s r) := by
  obtain ⟨t, zero, pc, result, keep, data⟩ := step_imm_at (input := input)
    (code := queryCode (hi := hi) (hw := hw)) (s := s) (d := 0) (w := 0)
    (by rw [atTwelve]; rfl) (by rw [atTwelve]; change 13 < 14; decide)
  exact ⟨t, .cons zero (.zero t), by rw [pc, atTwelve], by rw [result]; rfl, data, keep⟩

/-- The guarded lookup reads immutable data only. Its instruction cap
    includes normalization, the rejection paths, and halt. -/
theorem run_queryPhase (input : Input M) {base width : Nat} (T : Payload input base width)
    (shape : Fin (2 ^ width)) (i : Fin width) (first target : Nat)
    (s : State M) (fits : target + width < 2 ^ bits) (span : width + width < 2 ^ bits)
    (r0 : (reg s 0).val = base) (r1 : (reg s 1).val = shape.val)
    (r2 : (reg s 2).val = target) (r3 : (reg s 3).val = i.val)
    (r4 : (reg s 4).val = first) (r5 : (reg s 5).val = width) :
    ∃ t work, work ≤ 13 ∧
      run (queryPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t 0).val = blockAnswer shape first target i ∧ t.data = s.data ∧
      (∀ r : Fin 15, 7 ≤ r.val → reg t r = reg s r) := by
  let code := queryCode (hi := hi) (hw := hw)
  obtain ⟨a, add, apc, sum, ka, da⟩ := step_add15_at (input := input)
    (code := code) (s := Phase.initial s) (d := 2) (lhs := 2) (rhs := 5) rfl (by change 1 < 14; decide)
  change a.pc = 1 at apc
  change ∀ r : Fin 15, r ≠ 2 → reg a r = reg s r at ka
  have sumA : (reg a 2).val = target + width := by
    have carry : (reg (Phase.initial s) 2).val + (reg (Phase.initial s) 5).val < 2 ^ bits := by
      change (reg s 2).val + (reg s 5).val < 2 ^ bits
      rwa [r2, r5]
    rw [sum, WordOps.add_no_wrap _ _ carry]
    change (reg s 2).val + (reg s 5).val = _
    rw [r2, r5]
  have firstA : (reg a 4).val = first := by rw [ka 4 (by decide), r4]
  have localHalt (t : State M) (atEnd : t.pc = 13) :
      step code input t = some (.halted t) := step_halt_at (by rw [atEnd]; rfl)
  have distinct (r d : Fin 15) (live : 7 ≤ r.val) (low : d.val < 7) : r ≠ d := by
    intro eq
    subst r
    omega
  by_cases low : target + width < first
  · obtain ⟨b, br, bpc, kb, db⟩ := step_branchLt_true (input := input) (code := code) (s := a)
      (x := 2) (y := 4) (yesPC := 12) (noPC := 2)
      (by rw [apc]; rfl) (by rw [sumA, firstA]; exact low) (by change 12 < 14; decide)
    obtain ⟨t, path, tpc, zero, data, keep⟩ := reject input b bpc
    have trace : Steps code input 3 (Phase.initial s) t := .cons add (.cons br path)
    refine ⟨t, 4, by decide, trace.halts (localHalt t tpc),
      by simp [zero, blockAnswer, normalized, low], data.trans (db.trans da), ?_⟩
    intro r live
    rw [keep r (distinct r 0 live (by decide)), kb r, ka r (distinct r 2 live (by decide))]
  · obtain ⟨b, br, bpc, kb, db⟩ := step_branchLt_false (input := input) (code := code) (s := a)
      (x := 2) (y := 4) (yesPC := 12) (noPC := 2)
      (by rw [apc]; rfl) (by rw [sumA, firstA]; exact Nat.le_of_not_gt low) (by change 2 < 14; decide)
    obtain ⟨c, sub, cpc, diff, kc, dc⟩ := step_sub15_at (input := input)
      (code := code) (s := b) (d := 2) (lhs := 2) (rhs := 4)
      (by rw [bpc]; rfl) (by rw [bpc]; change 3 < 14; decide)
    obtain ⟨d, cap, dpc, doubled, kd, dd⟩ := step_add15_at (input := input)
      (code := code) (s := c) (d := 6) (lhs := 5) (rhs := 5)
      (by rw [cpc, bpc]; rfl) (by rw [cpc, bpc]; change 4 < 14; decide)
    have atFour : d.pc = 4 := by rw [dpc, cpc, bpc]
    have widthC : (reg c 5).val = width := by rw [kc 5 (by decide), kb 5, ka 5 (by decide), r5]
    have limitD : (reg d 6).val = 2 * width := by
      have noWrap : (reg c 5).val + (reg c 5).val < 2 ^ bits := by rw [widthC]; exact span
      rw [doubled, WordOps.add_no_wrap _ _ noWrap, widthC, Nat.two_mul]
    have normD : (reg d 2).val = target + width - first := by
      have ordered : (reg b 4).val ≤ (reg b 2).val := by rw [kb 4, kb 2, firstA, sumA]; omega
      rw [kd 2 (by decide), diff, sub_val_exact ordered, kb 2, kb 4, sumA, firstA]
    have trace : Steps code input 4 (Phase.initial s) d :=
      .cons add (.cons br (.cons sub (.cons cap (.zero d))))
    have frame : d.data = s.data := dd.trans (dc.trans (db.trans da))
    by_cases high : 2 * width < target + width - first
    · obtain ⟨e, out, epc, ke, de⟩ := step_branchLt_true (input := input) (code := code) (s := d)
        (x := 6) (y := 2) (yesPC := 12) (noPC := 5)
        (by rw [atFour]; rfl) (by rw [limitD, normD]; exact high) (by change 12 < 14; decide)
      obtain ⟨t, path, tpc, zero, data, keep⟩ := reject input e epc
      have rejectTrace : Steps code input 6 (Phase.initial s) t := trace.append (.cons out path)
      have failed : ¬ target + width - first < 2 * width + 1 := by omega
      refine ⟨t, 7, by decide, rejectTrace.halts (localHalt t tpc),
        by simp [zero, blockAnswer, normalized, low, failed], data.trans (de.trans frame), ?_⟩
      intro r live
      rw [keep r (distinct r 0 live (by decide)), ke r, kd r (distinct r 6 live (by decide)),
        kc r (distinct r 2 live (by decide)), kb r, ka r (distinct r 2 live (by decide))]
    · have room : target + width - first < 2 * width + 1 := by omega
      let level : Fin (levels width) := ⟨target + width - first, room⟩
      obtain ⟨e, ok, epc, ke, de⟩ := step_branchLt_false (input := input) (code := code) (s := d)
        (x := 6) (y := 2) (yesPC := 12) (noPC := 5)
        (by rw [atFour]; rfl) (by rw [normD, limitD]; exact Nat.le_of_not_gt high)
        (by change 5 < 14; decide)
      have live (r : Fin 15) (h₂ : r ≠ 2) (h₆ : r ≠ 6) : reg e r = reg s r :=
        (ke r).trans ((kd r h₆).trans ((kc r h₂).trans ((kb r).trans (ka r h₂))))
      obtain ⟨t, get, tpc, value, data, keep⟩ := lookup input T shape level i e epc
        (by rw [live 0 (by decide) (by decide), r0])
        (by rw [live 1 (by decide) (by decide), r1])
        (by rw [ke 2, normD])
        (by rw [live 3 (by decide) (by decide), r3])
      have full : Steps code input 12 (Phase.initial s) t := trace.append (.cons ok get)
      refine ⟨t, 13, by decide, full.halts (localHalt t tpc),
        by simpa only [blockAnswer, normalized, low, ite_false, room, dite_true, level, levels] using value,
        data.trans (de.trans frame), ?_⟩
      intro r alive
      rw [keep r (distinct r 0 alive (by decide)),
        live r (distinct r 2 alive (by decide)) (distinct r 6 alive (by decide))]

/-- Relate the physical result to the last matching original depth in
    the clipped block prefix, including a shortened final block. -/
theorem run_block (input : Input M) {base n width length start : Nat}
    (T : Payload input base width) (values : Fin n → Nat) (startFit : start < n)
    (fit : start + length ≤ n) (small : length ≤ width)
    (shape : Fin (2 ^ width))
    (steps : ∀ i (_ : i + 1 < length),
      let v := values ⟨start + i, by omega⟩
      let w := values ⟨start + i + 1, by omega⟩
      if shape.val.testBit i then w = v + 1 else v = w + 1)
    (target : Nat) (i : Fin width) (inside : i.val < length)
    (s : State M) (fits : target + width < 2 ^ bits) (span : width + width < 2 ^ bits)
    (r0 : (reg s 0).val = base) (r1 : (reg s 1).val = shape.val)
    (r2 : (reg s 2).val = target) (r3 : (reg s 3).val = i.val)
    (r4 : (reg s 4).val = values ⟨start, startFit⟩) (r5 : (reg s 5).val = width) :
    ∃ t states work, work ≤ 13 ∧
      run (queryPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (queryPhase (hi := hi) (hw := hw)).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      Latest (fun j => if room : start + j < n then values ⟨start + j, room⟩ else 0)
        target (i.val + 1) (reg t 0).val ∧ t.data = s.data ∧
      (∀ r : Fin 15, 7 ≤ r.val → reg t r = reg s r) := by
  obtain ⟨t, work, bound, ran, result, memory, caller⟩ :=
    run_queryPhase input T shape i (values ⟨start, startFit⟩) target s fits span r0 r1 r2 r3 r4 r5
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  exact ⟨t, states, work, bound, ran, trace, trace.peak_eq,
    result ▸ blockAnswer_exact values startFit fit small shape steps target i inside, memory, caller⟩

end PaperB.StaticLookup.MicroLevel.Ram
