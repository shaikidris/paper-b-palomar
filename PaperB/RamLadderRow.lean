module

public import PaperB.RamLadderHeights

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace PaperB.StaticLookup.RamLadder

open LabelledQuotient LadderHeights ExtendedLadder
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (step_branchLt_true step_branchLt_false step_storeData_val sub_val_exact)
open WordOps (add_no_wrap)
open Machine (Word)

variable {bits inputCap workCap N : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The directory stores a row pointer indexed by the bottom vertex.
    Both output banks follow the input columns. -/
structure RowBanks (N capacity : Nat) where
  directory : Nat
  base : Nat
  directoryBefore : directory + N ≤ base
  storageFits : base + 2 * N ≤ capacity

def rowBody (entry : Nat) : List (Instr bits 15) :=
  indexedDataWrite 12 0 10 9 ++
    [.branchLt 5 11 (entry + 3) (entry + 9),
      .storeData 9 10, .add 9 9 7, .add 10 1 10, .loadData 10 10,
      .sub 11 11 7, .goto (entry + 2)]

def rowCode : Program M := ((rowBody 0 : List (Instr bits 15)) ++ ([.halt] : List (Instr bits 15))).toArray

def rowPhase : Phase M :=
  Phase.ofLast (rowCode (hi := hi) (hw := hw)) 9 rfl rfl rfl

def ParentAt (parentBase : Nat) (parent : Fin N → Fin N) (data : Array (Word bits)) : Prop :=
  ∀ v : Fin N, atCell data (parentBase + v.val) (parent v).val

def RowWritten (data : Array (Word bits)) (start : Nat) (xs : List (Fin N)) : Prop :=
  ∀ i : Fin xs.length, atCell data (start + i.val) (xs[i.val]'i.isLt).val

private structure RowLoopAt (parentBase start left : Nat) (current : Fin N) (s : State M) : Prop where
  output : (reg s 9).val = start
  vertex : (reg s 10).val = current.val
  remaining : (reg s 11).val = left
  parentBase : (reg s 1).val = parentBase
  zero : (reg s 5).val = 0
  one : (reg s 7).val = 1

def RowLive (r : Fin 15) : Prop := r.val < 9 ∨ 13 ≤ r.val

private theorem rowLive_ne (r d : Fin 15) (live : RowLive r) (lo : 9 ≤ d.val) (hiBound : d.val < 13) :
    r ≠ d := by
  intro eq
  subst r
  rcases live with live | live <;> omega

private theorem row_iteration (input : Input M) {code : Program M} {entry parentBase start k : Nat}
    {current : Fin N} {parent : Fin N → Fin N} {s : State M}
    (place : Placed code entry (rowBody entry))
    (pc : s.pc = entry + 2) (exit : entry + 9 < code.size)
    (bounds : start + (k + 1) ≤ workCap) (nextWord : start + (k + 1) < 2 ^ bits)
    (parentsBefore : parentBase + N ≤ start)
    (init : RowLoopAt parentBase start (k + 1) current s)
    (parents : ParentAt parentBase parent s.data) :
    ∃ t, Steps code input 7 s t ∧ t.pc = entry + 2 ∧
      RowLoopAt parentBase (start + 1) k (parent current) t ∧
      atCell t.data start current.val ∧
      (∀ j, j ≠ start → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, RowLive r → reg t r = reg s r) := by
  have fits := current.isLt
  obtain ⟨a, choose, apc, keepA, dataA⟩ := step_branchLt_true (input := input) (code := code) (s := s)
    (by rw [pc]; exact place 2 _ rfl)
    (by rw [init.zero, init.remaining]; omega) (by omega)
  have cellA : (reg a 9).val = start := by rw [keepA 9, init.output]
  obtain ⟨b, write, bpc, valueB, frameB, keepB⟩ := step_storeData_val (input := input)
    (code := code) (s := a) (addrReg := 9) (src := 10)
    (by rw [apc]; exact place 3 _ rfl) (by omega) (by rw [cellA]; omega)
  have saved : atCell b.data start current.val := by
    unfold atCell
    rw [cellA, keepA 10, init.vertex] at valueB
    exact valueB
  have memory (j : Nat) (other : j ≠ start) : b.data[j]? = s.data[j]? := by
    rw [frameB j (by rwa [cellA]), dataA]
  obtain ⟨c, bump, cpc, addrC, keepC, dataC⟩ := step_add_at (input := input)
    (code := code) (s := b) (dst := 9) (lhs := 9) (rhs := 7)
    (by rw [bpc, apc]; exact place 4 _ rfl) (by omega)
  have outputC : (reg c 9).val = start + 1 := by
    have base : (reg b 9).val = start := by rw [keepB 9, cellA]
    have one : (reg b 7).val = 1 := by rw [keepB 7, keepA 7, init.one]
    rw [addrC, add_no_wrap _ _ (by rw [base, one]; omega), base, one]
  have readPlace : Placed code (entry + 5) (indexedDataRead 10 1 10) := by
    apply placedTwo
    · exact place 5 _ rfl
    · rw [Nat.add_assoc]
      exact place 6 _ rfl
  have preserveC (r : Fin 15) (other : r ≠ 9) : reg c r = reg s r := by
    rw [keepC r other, keepB r, keepA r]
  obtain ⟨d, parentLoad, dpc, idD, keepD, dataD⟩ := readOfCells input (s := c) (base := parentBase)
    (index := current.val) (value := (parent current).val) readPlace
    (by omega) (by omega) (by rw [preserveC 1 (by decide : (1 : Fin 15) ≠ 9), init.parentBase])
    (by rw [preserveC 10 (by decide : (10 : Fin 15) ≠ 9), init.vertex]) (by omega)
    (by
      unfold atCell
      rw [dataC, memory _ (by omega)]
      exact parents current)
  obtain ⟨e, reduce, epc, changeE, keepE, dataE⟩ := step_sub_at (input := input)
    (code := code) (s := d) (dst := 11) (lhs := 11) (rhs := 7)
    (by rw [dpc, Nat.add_assoc]; exact place 7 _ rfl) (by omega)
  let t : State M := {e with pc := entry + 2}
  have goto : step code input e = some (.next t) :=
    step_goto_at (by rw [epc, dpc, Nat.add_assoc, Nat.add_assoc]; exact place 8 _ rfl) (by omega)
  have path : Steps code input 7 s t :=
    ((Steps.cons choose (Steps.cons write (Steps.cons bump (.zero c)))).append parentLoad).append
      (.cons reduce (.cons goto (.zero t)))
  have liveD (r : Fin 15) (other9 : r ≠ 9) (other10 : r ≠ 10) : reg d r = reg s r := by
    rw [keepD r other10, preserveC r other9]
  refine ⟨t, path, rfl, ?_, ?_, ?_, ?_⟩
  · constructor
    · change (reg e 9).val = start + 1
      rw [keepE 9 (by decide : (9 : Fin 15) ≠ 11), keepD 9 (by decide : (9 : Fin 15) ≠ 10), outputC]
    · change (reg e 10).val = (parent current).val
      rw [keepE 10 (by decide : (10 : Fin 15) ≠ 11), idD]
    · change (reg e 11).val = k
      have before : (reg d 11).val = k + 1 := by
        rw [liveD 11 (by decide) (by decide), init.remaining]
      have one : (reg d 7).val = 1 := by rw [liveD 7 (by decide) (by decide), init.one]
      rw [changeE, sub_val_exact (by rw [one, before]; omega), before, one]
      exact Nat.add_sub_cancel _ _
    · change (reg e 1).val = parentBase
      rw [keepE 1 (by decide : (1 : Fin 15) ≠ 11), liveD 1 (by decide) (by decide), init.parentBase]
    · change (reg e 5).val = 0
      rw [keepE 5 (by decide : (5 : Fin 15) ≠ 11), liveD 5 (by decide) (by decide), init.zero]
    · change (reg e 7).val = 1
      rw [keepE 7 (by decide : (7 : Fin 15) ≠ 11), liveD 7 (by decide) (by decide), init.one]
  · change atCell e.data start current.val
    rw [dataE, dataD, dataC]
    exact saved
  · intro j other
    change e.data[j]? = s.data[j]?
    rw [dataE, dataD, dataC, memory j other]
  · intro r live
    change reg e r = reg s r
    rw [keepE r (rowLive_ne r 11 live (by decide) (by decide)),
      liveD r (rowLive_ne r 9 live (by decide) (by decide))
        (rowLive_ne r 10 live (by decide) (by decide))]

private theorem row_loop (input : Input M) {code : Program M} {entry parentBase : Nat}
    {parent : Fin N → Fin N} (place : Placed code entry (rowBody entry))
    (exit : entry + 9 < code.size) (left : Nat)
    {start : Nat} {current : Fin N} {s : State M}
    (pc : s.pc = entry + 2) (bounds : start + left ≤ workCap) (nextWord : start + left < 2 ^ bits)
    (parentsBefore : parentBase + N ≤ start)
    (init : RowLoopAt parentBase start left current s)
    (parents : ParentAt parentBase parent s.data) :
    ∃ t, Steps code input (7 * left + 1) s t ∧ t.pc = entry + 9 ∧
      (reg t 9).val = start + left ∧
      RowWritten t.data start (upRow parent left current) ∧
      (∀ j, j < start ∨ start + left ≤ j → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, RowLive r → reg t r = reg s r) := by
  induction left generalizing start current s with
  | zero =>
    obtain ⟨t, finish, loc, keep, data⟩ := step_branchLt_false (input := input) (code := code)
      (s := s) (by rw [pc]; exact place 2 _ rfl)
      (by rw [init.zero, init.remaining]; exact Nat.le_refl _) exit
    refine ⟨t, .cons finish (.zero t), loc, by rw [keep 9, init.output, Nat.add_zero], ?_, ?_, ?_⟩
    · intro i
      exact False.elim (Nat.not_lt_zero _ i.isLt)
    · intro j _
      rw [data]
    · intro r _
      exact keep r
  | succ k ih =>
    obtain ⟨u, first, loc, cursor, stored, frame, preserve⟩ :=
      row_iteration input place pc exit bounds nextWord parentsBefore init parents
    have parentsU : ParentAt parentBase parent u.data := by
      intro v
      unfold atCell
      rw [frame _ (by have := v.isLt; omega)]
      exact parents v
    obtain ⟨t, tail, locT, last, filled, outside, live⟩ :=
      ih loc (by omega) (by omega) (by omega) cursor parentsU
    have exactWork : 7 + (7 * k + 1) = 7 * (k + 1) + 1 := by omega
    refine ⟨t, exactWork ▸ first.append tail, locT, by omega, ?_, ?_, ?_⟩
    · rintro ⟨i, valid⟩
      cases i with
      | zero =>
        change atCell t.data start current.val
        unfold atCell
        rw [outside _ (Or.inl (Nat.lt_succ_self _))]
        exact stored
      | succ j =>
        have fit : j < (upRow parent k (parent current)).length :=
          Nat.lt_of_succ_lt_succ valid
        change atCell t.data (start + (j + 1))
          ((upRow parent k (parent current))[j]'fit).val
        rw [show start + (j + 1) = start + 1 + j by omega]
        exact filled ⟨j, fit⟩
    · intro j h
      have outsideTail : j < start + 1 ∨ (start + 1) + k ≤ j := by
        rcases h with low | high
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have untouched : j ≠ start := by
        rcases h with low | high <;> omega
      rw [outside j outsideTail, frame j untouched]
    · intro r kept
      rw [live r kept, preserve r kept]

/-- One row and its directory entry, in the physical memory layout. -/
structure RowAt (B : RowBanks N workCap) (parent : Fin N → Fin N) (rows : Rows N)
    (depth : Fin N → Nat) (a : Fin N) (start : Nat) (data : Array (Word bits)) : Prop where
  pointer : atCell data (B.directory + (rows[a.val]'a.isLt).bottom.val) start
  values : RowWritten data start (rowList parent rows depth a)

theorem RowAt.keep {B : RowBanks N workCap} {parent : Fin N → Fin N} {rows : Rows N}
    {depth : Fin N → Nat} {a : Fin N} {start : Nat} {before after : Array (Word bits)}
    (old : RowAt B parent rows depth a start before)
    (keepDir : after[B.directory + (rows[a.val]'a.isLt).bottom.val]? =
      before[B.directory + (rows[a.val]'a.isLt).bottom.val]?)
    (keepRow : ∀ j : Nat, start ≤ j → j < start + cells rows depth a →
      after[j]? = before[j]?) :
    RowAt B parent rows depth a start after where
  pointer := by unfold atCell; rw [keepDir]; exact old.pointer
  values i := by
    have fit := i.isLt
    have length : (rowList parent rows depth a).length = cells rows depth a := by
      simpa only [rowArray, List.size_toArray] using rowArray_size parent rows depth a
    have below := Nat.lt_of_lt_of_le fit (Nat.le_of_eq length)
    unfold atCell
    rw [keepRow _ (by omega) (by omega)]
    exact old.values i

/-- The row pointer and its serialized cells are read from the same
    memory image. A valid offset needs no search in the directory. -/
theorem RowAt.read_cell {B : RowBanks N workCap} {parent : Fin N → Fin N} {rows : Rows N}
    {depth : Fin N → Nat} {a : Fin N} {start : Nat} {data : Array (Word bits)}
    (row : RowAt B parent rows depth a start data) (i : Fin (rowArray parent rows depth a).size) :
    atCell data (start + i.val) ((rowArray parent rows depth a)[i.val]'i.isLt).val := by
  have fit : i.val < (rowList parent rows depth a).length := by
    simpa only [rowArray, List.size_toArray] using i.isLt
  simpa only [rowArray, List.getElem_toArray] using row.values ⟨i.val, fit⟩

/-- Emit one extended ladder and publish its pointer in bounded work.
    Registers 0, 1, 5 and 7 hold directory base, parent base, zero and
    one. Register 9 advances to the next free cell. -/
theorem emit_row (input : Input M) {code : Program M} {entry parentBase start : Nat}
    {parent : Fin N → Fin N} {rows : Rows N} {depth : Fin N → Nat} {a : Fin N}
    {B : RowBanks N workCap} {s : State M}
    (place : Placed code entry (rowBody entry)) (exit : entry + 9 < code.size)
    (pc : s.pc = entry) (parents : ParentAt parentBase parent s.data)
    (sourceBeforeDirectory : parentBase + N ≤ B.directory)
    (rowStart : B.base ≤ start) (rowFits : start + cells rows depth a ≤ B.base + 2 * N)
    (pointerFits : start + cells rows depth a < 2 ^ bits)
    (directoryReg : (reg s 0).val = B.directory)
    (outputReg : (reg s 9).val = start)
    (bottomReg : (reg s 10).val = rows[a.val].bottom.val)
    (countReg : (reg s 11).val = cells rows depth a)
    (parentsReg : (reg s 1).val = parentBase)
    (zeroReg : (reg s 5).val = 0) (oneReg : (reg s 7).val = 1) :
    ∃ t, Steps code input (7 * cells rows depth a + 3) s t ∧ t.pc = entry + 9 ∧
      (reg t 9).val = start + cells rows depth a ∧ RowAt B parent rows depth a start t.data ∧
      (∀ addr, addr ≠ B.directory + rows[a.val].bottom.val →
        (addr < start ∨ start + cells rows depth a ≤ addr) → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, RowLive r → reg t r = reg s r) := by
  let b := rows[a.val].bottom
  let width := cells rows depth a
  have bottomFit := b.isLt
  have before := B.directoryBefore
  have cellsFit := B.storageFits
  have placeStore : Placed code entry (indexedDataWrite 12 0 10 9) := by
    apply placedTwo
    · exact (Nat.add_zero entry) ▸ place 0 _ rfl
    · exact place 1 _ rfl
  obtain ⟨u, pointerWrite, upc, pointer, keep, dataFrame⟩ :=
    writeToCells input placeStore pc (by omega) (by decide : (9 : Fin 15) ≠ 12)
      directoryReg bottomReg outputReg (by omega)
  have source : ParentAt parentBase parent u.data := by
    intro v
    unfold atCell
    rw [dataFrame _ (by have := v.isLt; omega)]
    exact parents v
  have inLoop : RowLoopAt parentBase start width b u := {
    output := by rw [keep 9 (by decide : (9 : Fin 15) ≠ 12), outputReg]
    vertex := by rw [keep 10 (by decide : (10 : Fin 15) ≠ 12), bottomReg]
    remaining := by rw [keep 11 (by decide : (11 : Fin 15) ≠ 12), countReg]
    parentBase := by rw [keep 1 (by decide : (1 : Fin 15) ≠ 12), parentsReg]
    zero := by rw [keep 5 (by decide : (5 : Fin 15) ≠ 12), zeroReg]
    one := by rw [keep 7 (by decide : (7 : Fin 15) ≠ 12), oneReg] }
  obtain ⟨t, written, tpc, advanced, payload, outside, live⟩ :=
    row_loop input place exit width upc (by omega) pointerFits (by omega) inLoop source
  have stepCount : 2 + (7 * width + 1) = 7 * width + 3 := by omega
  refine ⟨t, stepCount ▸ pointerWrite.append written, tpc, advanced, ?_, ?_, ?_⟩
  · refine ⟨?_, payload⟩
    unfold atCell
    rw [outside _ (Or.inl (by omega))]
    exact pointer
  · intro addr other outsideRow
    rw [outside addr outsideRow, dataFrame addr other]
  · intro r kept
    rw [live r kept, keep r (rowLive_ne r 12 kept (by decide) (by decide))]

private theorem standalone_placed : Placed (rowCode (hi := hi) (hw := hw)) 0 (rowBody 0) := by
  intro i op got
  have lt : i < (rowBody (bits := bits) 0).length := (List.getElem?_eq_some_iff.mp got).1
  unfold rowCode
  rwa [Nat.zero_add, List.getElem?_toArray, List.getElem?_append_left lt]

/-- Standalone row writer using the same ROM body as the inlined scan. -/
theorem run_rowPhase (input : Input M) {parentBase start : Nat}
    {parent : Fin N → Fin N} {rows : Rows N} {depth : Fin N → Nat} {a : Fin N}
    {B : RowBanks N workCap} (s : State M)
    (parents : ParentAt parentBase parent s.data)
    (sourceBeforeDirectory : parentBase + N ≤ B.directory)
    (rowStart : B.base ≤ start) (rowFits : start + cells rows depth a ≤ B.base + 2 * N)
    (pointerFits : start + cells rows depth a < 2 ^ bits)
    (directoryReg : (reg s 0).val = B.directory) (outputReg : (reg s 9).val = start)
    (bottomReg : (reg s 10).val = rows[a.val].bottom.val) (countReg : (reg s 11).val = cells rows depth a)
    (parentsReg : (reg s 1).val = parentBase) (zeroReg : (reg s 5).val = 0) (oneReg : (reg s 7).val = 1) :
    ∃ t, run (rowPhase (hi := hi) (hw := hw)).code input (7 * cells rows depth a + 4)
        (Phase.initial s) = some ⟨t, 7 * cells rows depth a + 4⟩ ∧
      (reg t 9).val = start + cells rows depth a ∧ RowAt B parent rows depth a start t.data ∧
      (∀ addr, addr ≠ B.directory + rows[a.val].bottom.val →
        (addr < start ∨ start + cells rows depth a ≤ addr) → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, RowLive r → reg t r = reg s r) := by
  obtain ⟨t, path, pc, out, written, stable, live⟩ :=
    emit_row input (s := Phase.initial s) standalone_placed (by change 9 < 10; decide) rfl
      parents sourceBeforeDirectory rowStart rowFits pointerFits directoryReg outputReg
      bottomReg countReg parentsReg zeroReg oneReg
  have halt : step rowCode input t = some (.halted t) := step_halt_at (by rw [pc]; rfl)
  exact ⟨t, path.halts halt, out, written, stable, live⟩

end PaperB.StaticLookup.RamLadder
