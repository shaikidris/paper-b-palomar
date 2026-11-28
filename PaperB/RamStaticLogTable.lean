module

public import PaperB.RamForestSweepBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
A shared floor-logarithm column for the static tree indexes. The builder
visits each cell once and uses a one-bit shift to address an earlier
cell. A query reads the column with one indexed word load.
-/

namespace PaperB.StaticLookup.RamLogTable

open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open PaperB.RamForestProgram.Sweep
open PaperB.WordOps (add_no_wrap)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Registers 0 and 1 supply the data base and number of cells. -/
def buildCode (wide : 2 < 2 ^ bits) : Program M :=
  #[.imm 2 0, .imm 3 ⟨1, by omega⟩, .imm 4 ⟨2, wide⟩,
    .branchLt 2 1 4 15, .branchLt 2 4 5 7,
    .imm 5 0, .goto 11, .shr1 5 2,
    .add 5 0 5, .loadData 5 5, .add 5 5 3,
    .add 6 0 2, .storeData 6 5, .add 2 2 3, .goto 3, .halt]

def buildPhase (wide : 2 < 2 ^ bits) : Phase M :=
  Phase.ofLast (buildCode (hi := hi) (hw := hw) wide) 15 rfl rfl rfl

/-- Base, count, and registers 7–14 survive the log scan. -/
abbrev callerRegister (r : Fin 15) : Prop := r.val < 2 ∨ 7 ≤ r.val

private theorem caller_ne {r written : Fin 15} (p : callerRegister r)
    (lower : 2 ≤ written.val) (upper : written.val < 7) : r ≠ written := by
  intro same
  subst r
  unfold callerRegister at p
  omega

private structure ScanAt (base count i : Nat) (s : State M) : Prop where
  pc : s.pc = 3
  baseReg : (reg s 0).val = base
  countReg : (reg s 1).val = count
  cursor : (reg s 2).val = i
  one : (reg s 3).val = 1
  two : (reg s 4).val = 2
  rows : ∀ j < i, (s.data[base + j]?).map Fin.val = some j.log2

private theorem init_scan (wide : 2 < 2 ^ bits) (input : Input M)
    (s : State M) :
    ∃ t, Steps (buildCode (hi := hi) (hw := hw) wide) input 3 (Phase.initial s) t ∧
      ScanAt (reg s 0).val (reg s 1).val 0 t ∧ t.data = s.data ∧
      (∀ r, callerRegister r → reg t r = reg s r) := by
  let code := buildCode (hi := hi) (hw := hw) wide
  obtain ⟨a, stepA, pcA, rA, keepA, dA⟩ := step_imm_at (input := input)
    (code := code) (s := Phase.initial s) (d := 2) (w := 0) (by rfl) (by change 1 < 16; decide)
  obtain ⟨b, stepB, pcB, rB, keepB, dB⟩ := step_imm_at (input := input)
    (code := code) (s := a) (d := 3) (w := ⟨1, by omega⟩)
    (by rw [pcA]; rfl) (by rw [pcA]; change 2 < 16; decide)
  obtain ⟨c, stepC, pcC, rC, keepC, dC⟩ := step_imm_at (input := input)
    (code := code) (s := b) (d := 4) (w := ⟨2, wide⟩)
    (by rw [pcB, pcA]; rfl) (by rw [pcB, pcA]; change 3 < 16; decide)
  have keep (r : Fin 15) (p : callerRegister r) : reg c r = reg s r :=
    (keepC r (caller_ne p (by decide) (by decide))).trans
      ((keepB r (caller_ne p (by decide) (by decide))).trans (keepA r (caller_ne p (by decide) (by decide))))
  refine ⟨c, .cons stepA (.cons stepB (.cons stepC (.zero c))), ?_, dC.trans (dB.trans dA), keep⟩
  refine ⟨pcC.trans (by rw [pcB, pcA]; rfl), ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [keepC 0 (by decide), keepB 0 (by decide), keepA 0 (by decide)]; rfl
  · rw [keepC 1 (by decide), keepB 1 (by decide), keepA 1 (by decide)]; rfl
  · rw [keepC 2 (by decide), keepB 2 (by decide), rA]; rfl
  · rw [keepC 3 (by decide), rB]
  · rw [rC]

private theorem scan_row (wide : 2 < 2 ^ bits) (input : Input M)
    {s : State M} {base count i : Nat} (atRow : ScanAt base count i s)
    (more : i < count) (fits : base + count ≤ workCap) :
    ∃ t steps, Steps (buildCode (hi := hi) (hw := hw) wide) input steps s t ∧
      steps ≤ 10 ∧ ScanAt base count (i + 1) t ∧
      (∀ addr, addr ≠ base + i → t.data[addr]? = s.data[addr]?) ∧
      (∀ r, callerRegister r → reg t r = reg s r) := by
  let code := buildCode (hi := hi) (hw := hw) wide
  have size : code.size = 16 := rfl
  obtain ⟨a, go, pcA, keepA, dA⟩ := step_branchLt_true (input := input) (code := code)
    (x := 2) (y := 1) (yesPC := 4) (noPC := 15)
    (by rw [atRow.pc]; rfl) (by rw [atRow.cursor, atRow.countReg]; exact more) (by rw [size]; decide)
  obtain ⟨v, work, arrive, workBound, pcV, rV, keepV, dV⟩ :
      ∃ v work, Steps code input work s v ∧ work ≤ 6 ∧ v.pc = 11 ∧
        (reg v 5).val = i.log2 ∧ (∀ r : Fin 15, r ≠ 5 → reg v r = reg s r) ∧ v.data = s.data := by
    by_cases low : i < 2
    · obtain ⟨b, stB, pcB, keepB, dB⟩ :=
        step_branchLt_true (input := input) (code := code) (s := a)
          (x := 2) (y := 4) (yesPC := 5) (noPC := 7)
          (by rw [pcA]; rfl)
          (by rw [keepA, keepA, atRow.cursor, atRow.two]; exact low) (by rw [size]; decide)
      obtain ⟨c, stC, pcC, zero, keepC, dC⟩ :=
        step_imm_at (input := input) (code := code) (s := b) (d := 5) (w := 0)
          (by rw [pcB]; rfl) (by rw [pcB, size]; decide)
      let v : State M := { c with pc := 11 }
      have goV : step code input c = some (.next v) := step_goto_at
        (by rw [pcC, pcB]; rfl) (by rw [size]; decide)
      refine ⟨v, 4, .cons go (.cons stB (.cons stC (.cons goV (.zero v)))), by decide, rfl,
        ?_, ?_, dC.trans (dB.trans dA)⟩
      · change (reg c 5).val = i.log2
        rw [zero, Nat.log2_def, ite_eq_right (by omega : ¬ 2 ≤ i)]
        rfl
      · intro r other
        exact (keepC r other).trans ((keepB r).trans (keepA r))
    · obtain ⟨b, stB, pcB, keepB, dB⟩ :=
        step_branchLt_false (input := input) (code := code) (s := a)
          (x := 2) (y := 4) (yesPC := 5) (noPC := 7)
          (by rw [pcA]; rfl)
          (by rw [keepA, keepA, atRow.cursor, atRow.two]; omega) (by rw [size]; decide)
      obtain ⟨c, stC, pcC, half, keepC, dC⟩ :=
        step_shr15_at (input := input) (code := code) (s := b) (d := 5) (src := 2)
          (by rw [pcB]; rfl) (by rw [pcB, size]; decide)
      rw [keepB, keepA, atRow.cursor] at half
      have prior : i / 2 < i := Nat.log2_terminates i (by omega)
      have placed : Placed code 8 (indexedDataRead 5 0 5) := by
        intro k op atOp
        have bound : k < 2 := by
          have hi := (List.getElem?_eq_some_iff.mp atOp).1
          simpa [indexedDataRead] using hi
        have kCases : k = 0 ∨ k = 1 := by omega
        rcases kCases with rfl | rfl
        · change some (.add 5 0 5) = some op
          exact atOp
        · change some (.loadData 5 5) = some op
          exact atOp
      obtain ⟨d, stD, pcD, loadD, keepD, dD⟩ := indexedDataRead_steps (input := input)
        placed (by rw [pcC, pcB]) (by rw [size]; decide)
        (by
          change (reg c 0).val + (reg c 5).val < workCap
          rw [half, keepC 0 (by decide), keepB, keepA, atRow.baseReg]
          omega)
      rw [half, keepC 0 (by decide), keepB, keepA, atRow.baseReg, dC, dB, dA] at loadD
      have logVal : (reg d 5).val = (i / 2).log2 := by
        have value := congrArg (Option.map Fin.val) loadD
        rw [atRow.rows _ prior] at value
        exact Option.some.inj value
      have oneD : (reg d 3).val = 1 := by
        rw [keepD 3 (by decide : (3 : Fin 15) ≠ 5), keepC 3 (by decide), keepB, keepA, atRow.one]
      obtain ⟨v, stV, pcV, valueV, keepV, dV⟩ := step_add15_at
        (input := input) (code := code) (s := d) (d := 5) (lhs := 5) (rhs := 3)
        (by rw [pcD]; rfl) (by rw [pcD, size]; decide)
      have width : i < 2 ^ bits := by have := (reg s 2).isLt; rw [atRow.cursor] at this; exact this
      have logWidth : (reg d 5).val + (reg d 3).val < 2 ^ bits := by
        rw [logVal, oneD]
        have := Nat.log2_le_self (i / 2)
        omega
      have logV : (reg v 5).val = i.log2 := by
        rw [valueV, add_no_wrap _ _ logWidth, oneD, logVal, Nat.log2_def i,
          ite_eq_left (show 2 ≤ i by omega)]
      refine ⟨v, 6, ?_, by decide, by rw [pcV, pcD], logV, ?_, dV.trans (dD.trans (dC.trans (dB.trans dA)))⟩
      · exact (Steps.cons go (Steps.cons stB (Steps.cons stC (.zero c)))).append
          (stD.append (Steps.cons stV (.zero v)))
      · intro r other
        exact (keepV r other).trans ((keepD r other).trans
          ((keepC r other).trans ((keepB r).trans (keepA r))))
  obtain ⟨w, addrStep, pcW, addrW, keepW, dW⟩ := step_add15_at
    (input := input) (code := code) (s := v) (d := 6) (lhs := 0) (rhs := 2)
    (by rw [pcV]; rfl) (by rw [pcV, size]; decide)
  have offset : (reg w 6).val = base + i := by
    have sumFit : (reg v 0).val + (reg v 2).val < 2 ^ bits := by
      rw [keepV 0 (by decide), keepV 2 (by decide), atRow.baseReg, atRow.cursor]
      omega
    rw [addrW, add_no_wrap _ _ sumFit, keepV 0 (by decide), keepV 2 (by decide),
      atRow.baseReg, atRow.cursor]
  obtain ⟨x, store, pcX, cell, frame, keepX⟩ := step_storeData_val
    (input := input) (code := code) (s := w) (addrReg := 6) (src := 5)
    (by rw [pcW, pcV]; rfl) (by rw [pcW, pcV, size]; decide) (by rw [offset]; omega)
  obtain ⟨y, bump, pcY, cursor, keepY, dY⟩ := step_add15_at
    (input := input) (code := code) (s := x) (d := 2) (lhs := 2) (rhs := 3)
    (by rw [pcX, pcW, pcV]; rfl) (by rw [pcX, pcW, pcV, size]; decide)
  let t : State M := { y with pc := 3 }
  have again : step code input y = some (.next t) := step_goto_at
    (by rw [pcY, pcX, pcW, pcV]; rfl) (by rw [size]; decide)
  have hold (r : Fin 15) (not2 : r ≠ 2) (not5 : r ≠ 5) (not6 : r ≠ 6) :
      reg t r = reg s r :=
    (keepY r not2).trans ((keepX r).trans ((keepW r not6).trans (keepV r not5)))
  have newCursor : (reg t 2).val = i + 1 := by
    have iX : (reg x 2).val = i := by rw [keepX, keepW 2 (by decide), keepV 2 (by decide), atRow.cursor]
    have oneX : (reg x 3).val = 1 := by rw [keepX, keepW 3 (by decide), keepV 3 (by decide), atRow.one]
    have bound := (reg s 1).isLt
    rw [atRow.countReg] at bound
    have sumFit : (reg x 2).val + (reg x 3).val < 2 ^ bits := by rw [iX, oneX]; omega
    change (reg y 2).val = _
    rw [cursor, add_no_wrap _ _ sumFit, iX, oneX]
  have unaffected (addr : Nat) (notCell : addr ≠ base + i) : t.data[addr]? = s.data[addr]? := by
    change y.data[addr]? = _
    rw [dY, frame addr (by rw [offset]; exact notCell), dW, dV]
  refine ⟨t, work + 4, arrive.append
    (.cons addrStep (.cons store (.cons bump (.cons again (.zero t))))), by omega,
    ⟨rfl, ?_, ?_, newCursor, ?_, ?_, ?_⟩, unaffected, fun r p =>
      hold r (caller_ne p (by decide) (by decide)) (caller_ne p (by decide) (by decide))
        (caller_ne p (by decide) (by decide))⟩
  · rw [hold 0 (by decide) (by decide) (by decide), atRow.baseReg]
  · rw [hold 1 (by decide) (by decide) (by decide), atRow.countReg]
  · rw [hold 3 (by decide) (by decide) (by decide), atRow.one]
  · rw [hold 4 (by decide) (by decide) (by decide), atRow.two]
  · intro j hj
    by_cases eq : j = i
    · subst j
      change (y.data[base + i]?).map Fin.val = _
      rw [dY, ← offset, cell, keepW 5 (by decide), rV]
    · rw [unaffected (base + j) (by omega)]
      exact atRow.rows j (by omega)

/-- The fixed program fills precisely the requested column. Its proof
charges every branch, word read, word write and the final halt. -/
theorem run_buildPhase (wide : 2 < 2 ^ bits) (input : Input M)
    (s : State M) (base count : Nat)
    (baseReg : (reg s 0).val = base) (countReg : (reg s 1).val = count)
    (fits : base + count ≤ workCap) :
    ∃ t states steps, steps ≤ 10 * count + 5 ∧
      run (buildCode (hi := hi) (hw := hw) wide) input steps (Phase.initial s) = some ⟨t, steps⟩ ∧
      SuccessfulTrace (buildCode (hi := hi) (hw := hw) wide) input (Phase.initial s) states ⟨t, steps⟩ ∧
      tracePeakWords input states = inputCap + workCap + 15 ∧
      t.pc = 15 ∧
      (∀ j < count, (t.data[base + j]?).map Fin.val = some j.log2) ∧
      (∀ a, (a < base ∨ base + count ≤ a) → t.data[a]? = s.data[a]?) ∧
      (∀ r, callerRegister r → reg t r = reg s r) := by
  let code := buildCode (hi := hi) (hw := hw) wide
  have size : code.size = 16 := rfl
  obtain ⟨init, initSteps, start, initFrame, initKeep⟩ := init_scan wide input s
  rw [baseReg, countReg] at start
  have scans : ∀ i ≤ count, ∃ u steps, steps ≤ 10 * i + 3 ∧
      Steps code input steps (Phase.initial s) u ∧ ScanAt base count i u ∧
      (∀ a, (a < base ∨ base + i ≤ a) → u.data[a]? = s.data[a]?) ∧
      (∀ r, callerRegister r → reg u r = reg s r) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨init, 3, by omega, initSteps, start, fun _ _ => by rw [initFrame], initKeep⟩
    | succ i ih =>
      intro le
      obtain ⟨u, work, bound, path, atRow, prevFrame, prevKeep⟩ := ih (by omega)
      obtain ⟨v, localWork, row, localBound, next, rowFrame, rowKeep⟩ :=
        scan_row wide input atRow (by omega) fits
      refine ⟨v, work + localWork, by omega, path.append row, next, ?_,
        fun r p => (rowKeep r p).trans (prevKeep r p)⟩
      intro a out
      rw [rowFrame a (by omega)]
      exact prevFrame a (by omega)
  obtain ⟨u, body, bound, path, last, frame, keep⟩ := scans count (Nat.le_refl _)
  obtain ⟨t, exit, pc, keepExit, memory⟩ := step_branchLt_false
    (input := input) (code := code) (s := u) (x := 2) (y := 1) (yesPC := 4) (noPC := 15)
    (by rw [last.pc]; rfl) (by rw [last.cursor, last.countReg]; exact Nat.le_refl _) (by rw [size]; decide)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [pc]; rfl)
  have run := (path.append (Steps.cons exit (.zero t))).halts halt
  obtain ⟨trace, replay⟩ := run_has_successfulTrace run
  refine ⟨t, trace, body + 2, by omega, run, replay, ?_, pc, ?_, ?_,
    fun r p => (keepExit r).trans (keep r p)⟩
  · simpa only [footprint, layout] using replay.peak_eq
  · intro j hj
    rw [memory]
    exact last.rows j hj
  · intro a out
    rw [memory]
    exact frame a out

theorem run_buildCode (wide : 2 < 2 ^ bits) (input : Input M)
    (s : State M) (base count : Nat)
    (baseReg : (reg s 0).val = base) (countReg : (reg s 1).val = count)
    (fits : base + count ≤ workCap) :
    ∃ t states steps, steps ≤ 10 * count + 5 ∧
      run (buildCode (hi := hi) (hw := hw) wide) input steps (Phase.initial s) = some ⟨t, steps⟩ ∧
      SuccessfulTrace (buildCode (hi := hi) (hw := hw) wide) input (Phase.initial s) states ⟨t, steps⟩ ∧
      tracePeakWords input states = inputCap + workCap + 15 ∧ t.pc = 15 ∧
      (∀ j < count, (t.data[base + j]?).map Fin.val = some j.log2) ∧
      (∀ a, (a < base ∨ base + count ≤ a) → t.data[a]? = s.data[a]?) := by
  obtain ⟨t, states, steps, bound, ran, replay, peak, pc, rows, frame, _⟩ :=
    run_buildPhase wide input s base count baseReg countReg fits
  exact ⟨t, states, steps, bound, ran, replay, peak, pc, rows, frame⟩

/-- After sealing, the reader addresses the immutable log column with one
addition and one input load. It allocates no query cells. -/
theorem readLog_steps {R : Layout bits} {code : Program R} {input : Input R}
    {entry : Nat} {s : State R} {dst base index : Fin R.registerCount}
    (placed : Placed code entry (indexedInputRead dst base index))
    (pc : s.pc = entry) (exit : entry + 2 < code.size)
    (fits : (reg s base).val + (reg s index).val < R.inputCap)
    (column : (input.words[(reg s base).val + (reg s index).val]?).map Fin.val =
      some (reg s index).val.log2) :
    ∃ t, Steps code input 2 s t ∧ t.pc = entry + 2 ∧
      (reg t dst).val = (reg s index).val.log2 ∧
      (∀ r, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, run, next, cell, keep, frame⟩ := indexedInputRead_steps placed pc exit fits
  have value := congrArg (Option.map Fin.val) cell
  rw [column] at value
  exact ⟨t, run, next, Option.some.inj value, keep, frame⟩

end PaperB.StaticLookup.RamLogTable
