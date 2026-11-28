module

public import PaperB.RamMicroLevelShape
public import PaperB.RamMicroTableSetup
public import PaperB.RamStaticEulerSeal

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace PaperB.StaticLookup.MicroLevel.TableBuild

open MicroLevel.Ram (levels shapeWords payloadWords shapeStart rowStart)
open ShapeSweep (ShapeBanks ShapeCells)
open Machine (Word)

variable {bits cap b : Nat}

/-- All shape payloads share one scratch height column. The descriptor
stores its address, the width, current code, shape count and table base. -/
structure Banks (b cap : Nat) where
  base : Nat
  heights : Nat
  descriptor : Nat
  tableBefore : base + payloadWords b ≤ heights
  heightsBefore : heights + b ≤ descriptor
  fits : descriptor + 5 ≤ cap

namespace Banks

private theorem blockBefore (T : Banks b cap) (c : Fin (2 ^ b)) :
    shapeStart T.base b c.val + shapeWords b ≤ T.heights := by
  have fits := Nat.mul_le_mul_right (shapeWords b) (Nat.succ_le_of_lt c.isLt)
  simp only [Nat.succ_mul] at fits
  have table := T.tableBefore
  unfold payloadWords at table
  unfold shapeStart
  omega

/-- The exact per-code slice expected by the verified shape worker. -/
def shape (T : Banks b cap) (c : Fin (2 ^ b)) : ShapeBanks b cap where
  shapeBase := shapeStart T.base b c.val
  heightBase := T.heights
  descriptor := T.descriptor
  beforeHeight := T.blockBefore c
  beforeDescriptor := T.heightsBefore
  fits := by have := T.fits; omega

private theorem sliceEnd (B : ShapeBanks b cap) :
    B.answerRow (levels b) = B.shapeBase + shapeWords b := by
  simp only [ShapeBanks.answerRow, shapeWords, Nat.add_assoc]

theorem start_next (T : Banks b cap) (c : Fin (2 ^ b)) :
    (T.shape c).answerRow (levels b) = shapeStart T.base b (c.val + 1) := by
  rw [sliceEnd]
  change shapeStart T.base b c.val + shapeWords b = shapeStart T.base b (c.val + 1)
  unfold shapeStart
  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

theorem start_first (T : Banks b cap) : shapeStart T.base b 0 = T.base + 2 ^ b := by
  simp [shapeStart]

private theorem earlier_end (T : Banks b cap) {a c : Fin (2 ^ b)} (before : a.val < c.val) :
    (T.shape a).answerRow (levels b) ≤ (T.shape c).shapeBase := by
  rw [T.start_next]
  have mul := Nat.mul_le_mul_right (shapeWords b) (Nat.succ_le_of_lt before)
  simp only [Nat.succ_eq_add_one] at mul
  change shapeStart T.base b (a.val + 1) ≤ shapeStart T.base b c.val
  unfold shapeStart
  omega

theorem directory_before (T : Banks b cap) (a c : Fin (2 ^ b)) :
    T.base + a.val < (T.shape c).shapeBase := by
  change T.base + a.val < shapeStart T.base b c.val
  have := a.isLt
  unfold shapeStart
  omega

private theorem row_address_fits (T : Banks b cap) (c : Fin (2 ^ b)) (i : Fin (levels b)) (j : Fin b) :
    (T.shape c).answerRow i.val + j.val < (T.shape c).answerRow (levels b) := by
  have upper := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at upper
  have := j.isLt
  unfold ShapeBanks.answerRow
  omega

end Banks

/-- The shape publication step consumes the actual shape-worker data and
writes one pointer. Previous shapes and pointers are kept in the same
arena by its write frame. -/
structure Completed {b cap : Nat} (T : Banks b cap) (atCode : Nat)
    (data : Array (Word bits)) : Prop where
  pointer : ∀ c : Fin (2 ^ b), c.val < atCode →
    (data[T.base + c.val]?).map Fin.val = some (shapeStart T.base b c.val)
  shape : ∀ c : Fin (2 ^ b), c.val < atCode → ShapeCells (T.shape c) c data

theorem Completed.empty (T : Banks b cap) (data : Array (Word bits)) : Completed T 0 data :=
  ⟨fun c tooEarly => (Nat.not_lt_zero c.val tooEarly).elim,
    fun c tooEarly => (Nat.not_lt_zero c.val tooEarly).elim⟩

/-- Advance the exact global construction invariant using the stamp and
the verified single-shape write. No copy or rescan of earlier shapes is
needed, and the memory argument is the worker's resulting arena. -/
theorem Completed.publish {T : Banks b cap} {c : Fin (2 ^ b)}
    {data after : Array (Word bits)} (before : Completed T c.val data)
    (stamp : (after[T.base + c.val]?).map Fin.val = some (shapeStart T.base b c.val))
    (shape : ShapeCells (T.shape c) c after)
    (verify : ∀ addr, addr ≠ T.base + c.val →
      addr < (T.shape c).shapeBase → after[addr]? = data[addr]?) :
    Completed T (c.val + 1) after := by
  constructor
  · intro a age
    by_cases eq : a = c
    · subst a
      exact stamp
    · have different : a.val ≠ c.val := fun v => eq (Fin.ext v)
      rw [verify _ (by omega) (T.directory_before a c)]
      exact before.pointer a (by omega)
  · intro a age
    by_cases eq : a = c
    · subst a
      exact shape
    · have different : a.val ≠ c.val := fun v => eq (Fin.ext v)
      have past : a.val < c.val := by omega
      have stored := before.shape a past
      have endBefore := T.earlier_end past
      have rootBefore := T.directory_before c a
      constructor
      · intro i
        have headBefore : (T.shape a).shapeBase + i.val < (T.shape a).answerRow (levels b) := by
          unfold ShapeBanks.answerRow
          have := i.isLt
          omega
        rw [verify _ (by omega) (Nat.lt_of_lt_of_le headBefore endBefore)]
        exact stored.directory i
      · intro i j
        have inside := T.row_address_fits a i j
        have rootBeforeRow : T.base + c.val < (T.shape a).answerRow i.val + j.val := by
          unfold ShapeBanks.answerRow
          omega
        rw [verify _ (Ne.symm (Nat.ne_of_lt rootBeforeRow)) (Nat.lt_of_lt_of_le inside endBefore)]
        exact stored.answer i j

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (step_imm_at step_mov_at step_loadData_reg step_storeData_at step_branchLt_true
    step_branchLt_false mapHaltToGoto linked_return_of_halt_map)
open WordOps (add_no_wrap)

variable {inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def headCode (wide : 2 < 2 ^ bits) : Program M :=
  #[.imm 10 ⟨1, by omega⟩, .imm 9 ⟨2, wide⟩, .add 7 14 9, .loadData 12 7,
    .add 8 7 10, .loadData 8 8, .branchLt 12 8 7 78, .add 6 14 10, .loadData 6 6,
    .add 11 6 6, .add 11 11 10, .add 11 13 11, .add 0 7 9, .loadData 0 0, .add 0 0 12, .storeData 0 13]

private def tailCode (wide : 2 < 2 ^ bits) : Program M :=
  #[.mov 13 11, .imm 10 ⟨1, by omega⟩, .imm 9 ⟨2, wide⟩, .add 12 14 9,
    .loadData 11 12, .add 11 11 10, .storeData 12 11, .goto 0, .halt]

/-- The root directory is filled in increasing code order. Each shape
returns its end pointer, and the next call starts at that pointer. -/
def tableCode (wide : 2 < 2 ^ bits) : Program M :=
  headCode (hi := hi) (hw := hw) wide ++
    (ShapeSweep.sweepCode (hi := hi) (hw := hw) (by omega)).map (mapHaltToGoto 16 70) ++
    tailCode (hi := hi) (hw := hw) wide

private theorem middle_size (wide : 2 < 2 ^ bits) :
    (headCode (hi := hi) (hw := hw) wide ++
      (ShapeSweep.sweepCode (hi := hi) (hw := hw) (by omega)).map (mapHaltToGoto 16 70)).size = 70 := by
  simp only [Array.size_append, Array.size_map]
  rw [ShapeSweep.sweep_size (hi := hi) (hw := hw) (by omega)]
  rfl

private theorem table_size (wide : 2 < 2 ^ bits) :
    (tableCode (hi := hi) (hw := hw) wide).size = 79 := by
  unfold tableCode
  rw [Array.size_append, middle_size]
  rfl

private theorem fetchHead (wide : 2 < 2 ^ bits) (j : Nat) (fit : j < 16) :
    (tableCode (hi := hi) (hw := hw) wide)[j]? = (headCode (hi := hi) (hw := hw) wide)[j]? := by
  unfold tableCode
  rw [Array.getElem?_append_left (by rw [middle_size]; omega), Array.getElem?_append_left fit]

private theorem fetchTail (wide : 2 < 2 ^ bits) (j : Nat) :
    (tableCode (hi := hi) (hw := hw) wide)[70 + j]? = (tailCode (hi := hi) (hw := hw) wide)[j]? := by
  unfold tableCode
  rw [Array.getElem?_append_right (by rw [middle_size]; omega), middle_size,
    show 70 + j - 70 = j by omega]

private theorem fetchWorker (wide : 2 < 2 ^ bits) (j : Nat) (op : Instr bits 15)
    (fetch : (ShapeSweep.sweepCode (hi := hi) (hw := hw) (by omega))[j]? = some op) :
    (tableCode (hi := hi) (hw := hw) wide)[16 + j]? = some (mapHaltToGoto 16 70 op) := by
  have fit := (Array.getElem?_eq_some_iff.mp fetch).1
  rw [ShapeSweep.sweep_size] at fit
  unfold tableCode
  rw [Array.getElem?_append_left (by rw [middle_size]; omega),
    Array.getElem?_append_right (by change 16 ≤ 16 + j; omega)]
  rw [show 16 + j - (headCode (hi := hi) (hw := hw) wide).size = j by
    change 16 + j - 16 = j
    omega]
  rw [Array.getElem?_map, fetch]
  rfl

/-- The sweep is a fixed phase with a single terminal halt. -/
def tablePhase (wide : 2 < 2 ^ bits) : Phase M :=
  Phase.ofLast (tableCode (hi := hi) (hw := hw) wide) 78 (table_size wide)
    ((fetchTail wide 8).trans rfl) (by
      let first := headCode (hi := hi) (hw := hw) wide
      let worker := (ShapeSweep.sweepCode (hi := hi) (hw := hw) (by omega)).map
        (mapHaltToGoto 16 70)
      let last := tailCode (hi := hi) (hw := hw) wide
      have room : (first ++ worker).toList.length = 70 := by
        rw [Array.length_toList]
        exact middle_size wide
      have takeAll : (first ++ worker).toList.take 78 = (first ++ worker).toList :=
        List.take_of_length_le (by rw [room]; decide)
      have calls : worker.toList.all (@nonHalt bits M) = true := by
        apply List.all_eq_true.mpr
        intro op membership
        change op ∈ ((ShapeSweep.sweepCode (hi := hi) (hw := hw) (by omega)).map
          (mapHaltToGoto 16 70)).toList at membership
        rw [Array.toList_map] at membership
        obtain ⟨old, _, rfl⟩ := List.mem_map.mp membership
        cases old <;> rfl
      have early : first.toList.all (@nonHalt bits M) = true := rfl
      have suffix : (last.toList.take 8).all (@nonHalt bits M) = true := rfl
      change (((first ++ worker) ++ last).toList.take 78).all (@nonHalt bits M) = true
      rw [Array.toList_append, List.take_append, room, takeAll, Array.toList_append]
      simp only [List.all_append, early, calls]
      exact suffix)

/-- The mutable descriptor contains the current code. The other four
fields remain constant through all calls. -/
structure DescriptorAt (T : Banks b workCap) (c : Nat) (data : Array (Word bits)) : Prop where
  heights : (data[T.descriptor]?).map Fin.val = some T.heights
  width : (data[T.descriptor + 1]?).map Fin.val = some b
  code : (data[T.descriptor + 2]?).map Fin.val = some c
  count : (data[T.descriptor + 3]?).map Fin.val = some (2 ^ b)
  base : (data[T.descriptor + 4]?).map Fin.val = some T.base

private theorem DescriptorAt.frame {T : Banks b workCap} {c : Nat} {data after : Array (Word bits)}
    (D : DescriptorAt T c data)
    (frame : ∀ addr, T.descriptor ≤ addr → after[addr]? = data[addr]?) :
    DescriptorAt T c after :=
  ⟨by rw [frame _ (by omega)]; exact D.heights,
    by rw [frame _ (by omega)]; exact D.width,
    by rw [frame _ (by omega)]; exact D.code,
    by rw [frame _ (by omega)]; exact D.count,
    by rw [frame _ (by omega)]; exact D.base⟩

private structure AtShape (T : Banks b workCap) (c : Nat) (s : State M) : Prop where
  pc : s.pc = 0
  shape : (reg s 13).val = shapeStart T.base b c
  descriptor : (reg s 14).val = T.descriptor

private theorem read_fixed (wide : 2 < 2 ^ bits) (input : Input M) {s : State M}
    {d a : Fin 15} {j v : Nat} (pc : s.pc = j)
    (fetch : (tableCode (hi := hi) (hw := hw) wide)[j]? = some (.loadData d a))
    (next : j + 1 < 79) (fit : (reg s a).val < workCap)
    (cell : (s.data[(reg s a).val]?).map Fin.val = some v) :
    ∃ t, step (tableCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = j + 1 ∧
      (reg t d).val = v ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, read, loc, value, keep, frame⟩ := step_loadData_reg (input := input)
    (code := tableCode (hi := hi) (hw := hw) wide) (dst := d) (addrReg := a) (pc.symm ▸ fetch)
    (by rw [pc, table_size]; exact next) fit cell
  exact ⟨t, read, pc ▸ loc, value, keep, frame⟩

private theorem add_fixed (wide : 2 < 2 ^ bits) (input : Input M) {s : State M}
    {d a b : Fin 15} {j x y : Nat} (pc : s.pc = j)
    (fetch : (tableCode (hi := hi) (hw := hw) wide)[j]? = some (.add d a b))
    (next : j + 1 < 79) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (fit : x + y < 2 ^ bits) :
    ∃ t, step (tableCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = j + 1 ∧
      (reg t d).val = x + y ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, add, loc, value, keep, frame⟩ := step_add_at (input := input)
    (code := tableCode (hi := hi) (hw := hw) wide) (s := s) (dst := d) (lhs := a) (rhs := b)
    (pc.symm ▸ fetch) (by rw [pc, table_size]; exact next)
  have fit' : (reg s a).val + (reg s b).val < 2 ^ bits := by rwa [left, right]
  refine ⟨t, add, pc ▸ loc, ?_, keep, frame⟩
  rw [value, add_no_wrap _ _ fit', left, right]

private theorem table_guard {T : Banks b workCap} {c : Nat}
    (wide : 2 < 2 ^ bits) (input : Input M) {s : State M} (atShape : AtShape T c s)
    (descriptor : DescriptorAt T c s.data) :
    ∃ t, Steps (tableCode (hi := hi) (hw := hw) wide) input 6 s t ∧ t.pc = 6 ∧
      (reg t 7).val = T.descriptor + 2 ∧ (reg t 8).val = 2 ^ b ∧
      (reg t 9).val = 2 ∧ (reg t 10).val = 1 ∧ (reg t 12).val = c ∧
      (reg t 13).val = shapeStart T.base b c ∧ (reg t 14).val = T.descriptor ∧
      t.data = s.data := by
  let code := tableCode (hi := hi) (hw := hw) wide
  have size : code.size = 79 := table_size wide
  have room := T.fits
  obtain ⟨a, unit, apc, one, ak, ad⟩ := step_imm_at (input := input) (code := code)
    (s := s) (d := 10) (w := ⟨1, by omega⟩)
    (by rw [atShape.pc]; exact (fetchHead wide 0 (by decide)).trans rfl) (by rw [atShape.pc, size]; decide)
  obtain ⟨v, set2, vpc, two, vk, vd⟩ := step_imm_at (input := input) (code := code)
    (s := a) (d := 9) (w := ⟨2, wide⟩)
    (by rw [apc, atShape.pc]; exact (fetchHead wide 1 (by decide)).trans rfl)
    (by rw [apc, atShape.pc, size]; decide)
  have vPC : v.pc = 2 := by rw [vpc, apc, atShape.pc]
  have descV : (reg v 14).val = T.descriptor := by rw [vk 14 (by decide), ak 14 (by decide), atShape.descriptor]
  have twoV : (reg v 9).val = 2 := by rw [two]
  obtain ⟨w, toCode, wpc, addr, wk, wd⟩ := add_fixed wide input (d := 7) (a := 14) (b := 9)
    vPC ((fetchHead wide 2 (by decide)).trans rfl) (by decide) descV twoV (by omega)
  have memW := wd.trans (vd.trans ad)
  obtain ⟨p, readCode, ppc, gotCode, pk, pd⟩ := read_fixed wide input (d := 12) (a := 7)
    wpc ((fetchHead wide 3 (by decide)).trans rfl) (by decide)
    (by rw [addr]; omega) (by rw [addr, memW]; exact descriptor.code)
  have addrP : (reg p 7).val = T.descriptor + 2 := by rw [pk 7 (by decide), addr]
  have unitP : (reg p 10).val = 1 := by
    rw [pk 10 (by decide), wk 10 (by decide), vk 10 (by decide), one]
  obtain ⟨q, toCount, qpc, countAddr, qk, qd⟩ := add_fixed wide input (d := 8) (a := 7) (b := 10)
    ppc ((fetchHead wide 4 (by decide)).trans rfl) (by decide) addrP unitP (by omega)
  have dataQ := qd.trans (pd.trans memW)
  obtain ⟨t, readCount, tpc, gotCount, tk, td⟩ := read_fixed wide input (d := 8) (a := 8)
    qpc ((fetchHead wide 5 (by decide)).trans rfl) (by decide) (by rw [countAddr]; omega)
    (by rw [countAddr, dataQ]; exact descriptor.count)
  refine ⟨t, .cons unit (.cons set2 (.cons toCode (.cons readCode (.cons toCount
    (.cons readCount (.zero t)))))), tpc, ?_, gotCount, ?_, ?_, ?_, ?_, ?_, td.trans dataQ⟩
  · rw [tk 7 (by decide), qk 7 (by decide), addrP]
  · rw [tk 9 (by decide), qk 9 (by decide), pk 9 (by decide), wk 9 (by decide), twoV]
  · rw [tk 10 (by decide), qk 10 (by decide), unitP]
  · rw [tk 12 (by decide), qk 12 (by decide), gotCode]
  · rw [tk 13 (by decide), qk 13 (by decide), pk 13 (by decide), wk 13 (by decide),
      vk 13 (by decide), ak 13 (by decide), atShape.shape]
  · rw [tk 14 (by decide), qk 14 (by decide), pk 14 (by decide), wk 14 (by decide), descV]

private theorem Banks.countFits (T : Banks b workCap) (capacity : workCap ≤ 2 ^ bits) : 2 ^ b < 2 ^ bits := by
  have room := T.fits
  have linear := T.tableBefore
  have height := T.heightsBefore
  unfold payloadWords at linear
  omega

private theorem finish_shape {T : Banks b workCap} (c : Fin (2 ^ b))
    (wide : 2 < 2 ^ bits) (input : Input M) {s : State M} (pc : s.pc = 70)
    (root : (reg s 11).val = (T.shape c).answerRow (levels b)) (desc : (reg s 14).val = T.descriptor)
    (D : DescriptorAt T c.val s.data) :
    ∃ t, Steps (tableCode (hi := hi) (hw := hw) wide) input 8 s t ∧
      AtShape T (c.val + 1) t ∧ DescriptorAt T (c.val + 1) t.data ∧
      (∀ addr, addr ≠ T.descriptor + 2 → t.data[addr]? = s.data[addr]?) := by
  let code := tableCode (hi := hi) (hw := hw) wide
  have size : code.size = 79 := table_size wide
  have room := T.fits
  obtain ⟨a, pointer, apc, moved, ak, ad⟩ := step_mov_at (input := input) (code := code)
    (s := s) (d := 13) (src := 11)
    (by rw [pc]; exact (fetchTail wide 0).trans rfl) (by rw [pc, size]; decide)
  obtain ⟨v, unit, vpc, one, vk, vd⟩ := step_imm_at (input := input) (code := code)
    (s := a) (d := 10) (w := ⟨1, by omega⟩)
    (by rw [apc, pc]; exact (fetchTail wide 1).trans rfl) (by rw [apc, pc, size]; decide)
  obtain ⟨w, set2, wpc, two, wk, wd⟩ := step_imm_at (input := input) (code := code)
    (s := v) (d := 9) (w := ⟨2, wide⟩)
    (by rw [vpc, apc, pc]; exact (fetchTail wide 2).trans rfl) (by rw [vpc, apc, pc, size]; decide)
  have wPC : w.pc = 73 := by rw [wpc, vpc, apc, pc]
  have descW : (reg w 14).val = T.descriptor := by rw [wk 14 (by decide), vk 14 (by decide), ak 14 (by decide), desc]
  have twoW : (reg w 9).val = 2 := by rw [two]
  obtain ⟨p, toCode, ppc, index, pk, pd⟩ := add_fixed wide input (d := 12) (a := 14) (b := 9)
    wPC ((fetchTail wide 3).trans rfl) (by decide) descW twoW (by omega)
  have memP := pd.trans (wd.trans (vd.trans ad))
  obtain ⟨q, readCode, qpc, got, qk, qd⟩ := read_fixed wide input (d := 11) (a := 12)
    ppc ((fetchTail wide 4).trans rfl) (by decide) (by rw [index]; omega)
    (by rw [index, memP]; exact D.code)
  have oneQ : (reg q 10).val = 1 := by rw [qk 10 (by decide), pk 10 (by decide), wk 10 (by decide), one]
  have range := c.isLt
  obtain ⟨e, bump, epc, count, ek, ed⟩ := add_fixed wide input (d := 11) (a := 11) (b := 10)
    qpc ((fetchTail wide 5).trans rfl) (by decide) got oneQ
    (Nat.lt_of_le_of_lt range (T.countFits hw))
  have address : (reg e 12).val = T.descriptor + 2 := by rw [ek 12 (by decide), qk 12 (by decide), index]
  have safe : (reg e 12).val < workCap := by rw [address]; omega
  obtain ⟨f, write, fpc, written, fk⟩ := step_storeData_at (input := input) (code := code)
    (s := e) (addr := 12) (src := 11)
    (by rw [epc]; exact (fetchTail wide 6).trans rfl) (by rw [epc, size]; decide) safe
  let t : State M := {f with pc := 0}
  have loc : f.pc = 77 := by rw [fpc, epc]
  have back : step code input f = some (.next t) :=
    step_goto_at (by rw [loc]; exact (fetchTail wide 7).trans rfl) (by rw [size]; decide)
  have dataE := ed.trans (qd.trans memP)
  have frame (j : Nat) (other : j ≠ T.descriptor + 2) : t.data[j]? = s.data[j]? := by
    change f.data[j]? = _
    rw [written, Array.getElem?_set_ne (by rw [e.data_size]; exact safe) (by rwa [address, ne_comm]), dataE]
  refine ⟨t, .cons pointer (.cons unit (.cons set2 (.cons toCode (.cons readCode (.cons bump
    (.cons write (.cons back (.zero t)))))))), ⟨rfl, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, frame⟩
  · change (reg f 13).val = _
    rw [fk 13, ek 13 (by decide), qk 13 (by decide), pk 13 (by decide), wk 13 (by decide),
      vk 13 (by decide), moved, root, T.start_next]
  · change (reg f 14).val = _
    rw [fk 14, ek 14 (by decide), qk 14 (by decide), pk 14 (by decide), descW]
  · rw [frame _ (by omega)]; exact D.heights
  · rw [frame _ (by omega)]; exact D.width
  · change (f.data[T.descriptor + 2]?).map Fin.val = _
    rw [← address, written, Array.getElem?_set_self (by rw [e.data_size]; exact safe)]
    exact congrArg some count
  · rw [frame _ (by omega)]; exact D.count
  · rw [frame _ (by omega)]; exact D.base

private theorem shape_iteration {T : Banks b workCap} (c : Fin (2 ^ b))
    (wide : 2 < 2 ^ bits) (input : Input M) {s : State M}
    (atShape : AtShape T c.val s) (D : DescriptorAt T c.val s.data) (unsigned : 2 * b < 2 ^ bits) :
    ∃ t work, work ≤ (22 * b + 31) * levels b + 33 ∧ Steps (tableCode (hi := hi) (hw := hw) wide) input work s t ∧
      AtShape T (c.val + 1) t ∧ DescriptorAt T (c.val + 1) t.data ∧
      (t.data[T.base + c.val]?).map Fin.val = some (shapeStart T.base b c.val) ∧
      ShapeCells (T.shape c) c t.data ∧
      (∀ addr, addr ≠ T.base + c.val → addr < (T.shape c).shapeBase → t.data[addr]? = s.data[addr]?) ∧
      (∀ addr, (addr < T.base ∨ T.base + payloadWords b ≤ addr) →
        (addr < T.heights ∨ T.heights + b ≤ addr) → addr ≠ T.descriptor + 2 →
        t.data[addr]? = s.data[addr]?) := by
  let code := tableCode (hi := hi) (hw := hw) wide
  have size : code.size = 79 := table_size wide
  let B := T.shape c
  have countBound := c.isLt
  have tableEnd := T.tableBefore
  have heightEnd := T.heightsBefore
  have room := T.fits
  have blockEnd : B.shapeBase + shapeWords b ≤ T.heights := T.blockBefore c
  have pointerBefore : T.base + c.val < B.shapeBase := T.directory_before c c
  have rootInTable : T.base + c.val < T.base + payloadWords b := by
    unfold payloadWords
    omega
  obtain ⟨a, read, apc, codeAddr, count, two, one, codeRegister, root, desc, dataA⟩ :=
    table_guard wide input atShape D
  obtain ⟨v, test, vpc, vk, vd⟩ := step_branchLt_true (input := input) (code := code)
    (s := a) (x := 12) (y := 8) (yesPC := 7) (noPC := 78)
    (by rw [apc]; exact (fetchHead wide 6 (by decide)).trans rfl)
    (by rw [codeRegister, count]; exact countBound) (by rw [size]; decide)
  have descV : (reg v 14).val = T.descriptor := by rw [vk 14, desc]
  have unitV : (reg v 10).val = 1 := by rw [vk 10, one]
  obtain ⟨w, toWidth, wpc, widthAddr, wk, wd⟩ := add_fixed wide input (d := 6) (a := 14) (b := 10)
    vpc ((fetchHead wide 7 (by decide)).trans rfl) (by decide) descV unitV (by omega)
  have dataW := wd.trans (vd.trans dataA)
  obtain ⟨p, readWidth, ppc, width, pk, pd⟩ := read_fixed wide input (d := 6) (a := 6)
    wpc ((fetchHead wide 8 (by decide)).trans rfl) (by decide) (by rw [widthAddr]; omega)
    (by rw [widthAddr, dataW]; exact D.width)
  have rootP : (reg p 13).val = B.shapeBase := by
    rw [pk 13 (by decide), wk 13 (by decide), vk 13]
    exact root
  have registerOne : (reg p 10).val = 1 := by rw [pk 10 (by decide), wk 10 (by decide), unitV]
  have countFit : levels b < 2 ^ bits := by
    have whole := T.fits
    have height := T.heightsBefore
    have block := T.blockBefore c
    unfold shapeWords at block
    omega
  obtain ⟨double, twoWidth, dpc, doubled, dk, dd⟩ := add_fixed wide input (d := 11) (a := 6) (b := 6)
    ppc ((fetchHead wide 9 (by decide)).trans rfl) (by decide) width width (by omega)
  have oneDouble : (reg double 10).val = 1 := by rw [dk 10 (by decide), registerOne]
  obtain ⟨sizeRow, extra, lpc, countRows, lk, ld⟩ := add_fixed wide input (d := 11) (a := 11) (b := 10)
    dpc ((fetchHead wide 10 (by decide)).trans rfl) (by decide) doubled oneDouble
    (by simpa only [levels, Nat.two_mul] using countFit)
  have rows : (reg sizeRow 11).val = levels b := by rw [countRows, levels, Nat.two_mul]
  have rootSize : (reg sizeRow 13).val = B.shapeBase := by rw [lk 13 (by decide), dk 13 (by decide), rootP]
  obtain ⟨q, toRows, qpc, firstRow, qk, qd⟩ := add_fixed wide input (d := 11) (a := 13) (b := 11)
    lpc ((fetchHead wide 11 (by decide)).trans rfl) (by decide) rootSize rows
    (by have block := T.blockBefore c; change B.shapeBase + shapeWords b ≤ T.heights at block
        unfold shapeWords at block; omega)
  have sameQ (r : Fin 15) (other : r ≠ 11) : reg q r = reg p r :=
    (qk r other).trans ((lk r other).trans (dk r other))
  have codeAddrQ : (reg q 7).val = T.descriptor + 2 := by
    rw [sameQ 7 (by decide), pk 7 (by decide), wk 7 (by decide), vk 7, codeAddr]
  have twoQ : (reg q 9).val = 2 := by rw [sameQ 9 (by decide), pk 9 (by decide), wk 9 (by decide), vk 9, two]
  obtain ⟨r, toBase, rpc, baseAddr, rk, rd⟩ := add_fixed wide input (d := 0) (a := 7) (b := 9)
    qpc ((fetchHead wide 12 (by decide)).trans rfl) (by decide) codeAddrQ twoQ (by omega)
  have dataR := rd.trans (qd.trans (ld.trans (dd.trans (pd.trans dataW))))
  obtain ⟨x, readBase, xpc, originalBase, xk, xd⟩ := read_fixed wide input (d := 0) (a := 0)
    rpc ((fetchHead wide 13 (by decide)).trans rfl) (by decide) (by rw [baseAddr]; omega)
    (by rw [baseAddr, dataR]; exact D.base)
  have codeX : (reg x 12).val = c.val := by
    rw [xk 12 (by decide), rk 12 (by decide), sameQ 12 (by decide), pk 12 (by decide),
      wk 12 (by decide), vk 12, codeRegister]
  obtain ⟨y, addCode, ypc, index, yk, yd⟩ := add_fixed wide input (d := 0) (a := 0) (b := 12)
    xpc ((fetchHead wide 14 (by decide)).trans rfl) (by decide) originalBase codeX (by omega)
  have dirFits : (reg y 0).val < workCap := by rw [index]; omega
  obtain ⟨z, write, zpc, written, zk⟩ := step_storeData_at (input := input) (code := code)
    (s := y) (addr := 0) (src := 13)
    (by rw [ypc]; exact (fetchHead wide 15 (by decide)).trans rfl) (by rw [ypc, size]; decide) dirFits
  have rooted : (reg y 13).val = B.shapeBase := by
    rw [yk 13 (by decide), xk 13 (by decide), rk 13 (by decide), sameQ 13 (by decide), rootP]
  have dataY := yd.trans (xd.trans dataR)
  have rootWord : (z.data[T.base + c.val]?).map Fin.val = some (shapeStart T.base b c.val) := by
    rw [← index, written, Array.getElem?_set_self (by rw [y.data_size]; exact dirFits)]
    exact congrArg some rooted
  have frameRoot (addr : Nat) (other : addr ≠ T.base + c.val) : z.data[addr]? = s.data[addr]? := by
    rw [written, Array.getElem?_set_ne (by rw [y.data_size]; exact dirFits)
      (by rwa [index, ne_comm]), dataY]
  have firstZ : (reg z 11).val = B.answerRow 0 := by
    rw [zk 11, yk 11 (by decide), xk 11 (by decide), rk 11 (by decide), firstRow]
    simp only [ShapeBanks.answerRow, Nat.zero_mul, Nat.add_zero]
  have rootZ : (reg z 13).val = B.shapeBase := by rw [zk 13, rooted]
  have descZ : (reg z 14).val = B.descriptor := by
    rw [zk 14, yk 14 (by decide), xk 14 (by decide), rk 14 (by decide), sameQ 14 (by decide),
      pk 14 (by decide), wk 14 (by decide), descV]
    rfl
  have DZ : DescriptorAt T c.val z.data := D.frame (fun addr past => frameRoot addr (by omega))
  have shapeD : ShapeSweep.ShapeDescriptor B c z.data := ⟨DZ.heights, DZ.width, DZ.code⟩
  have wide' : 1 < 2 ^ bits := by omega
  obtain ⟨u, _, work, bound, ran, _, _, complete, frameShape, endReg, descU⟩ :=
    ShapeSweep.run_sweepCode B c wide' input z firstZ rootZ descZ shapeD unsigned
  have body : Steps code input work (relocateStatePC 16 (Phase.initial z)) {u with pc := 70} :=
    linked_return_of_halt_map (entry := 16) (ret := 70) ran (fetchWorker wide) (by rw [size]; decide)
  have at16 : z.pc = 16 := by rw [zpc, ypc]
  have origin : relocateStatePC 16 (Phase.initial z) = z := by
    change {z with pc := 16} = z
    rw [← at16]
  rw [origin] at body
  let returned : State M := {u with pc := 70}
  have descRet : DescriptorAt T c.val returned.data := DZ.frame (fun addr past => by
    change u.data[addr]? = z.data[addr]?
    have atBlock : B.shapeBase + shapeWords b ≤ addr := by omega
    exact frameShape addr (Or.inr atBlock) (Or.inr (by change T.heights + b ≤ addr; omega)))
  obtain ⟨t, finish, next, nextD, frameFinish⟩ :=
    finish_shape c wide input (s := returned) rfl endReg descU descRet
  have setup : Steps code input 16 s z := read.append
    (.cons test (.cons toWidth (.cons readWidth (.cons twoWidth (.cons extra (.cons toRows (.cons toBase
      (.cons readBase (.cons addCode (.cons write (.zero z)))))))))))
  refine ⟨t, 16 + work + 8, by omega, (setup.append body).append finish, next, nextD, ?_, ?_, ?_, ?_⟩
  · rw [frameFinish _ (by omega)]
    change (u.data[T.base + c.val]?).map Fin.val = _
    rw [frameShape _ (Or.inl pointerBefore) (Or.inl (by change T.base + c.val < T.heights; omega))]
    exact rootWord
  · change ShapeCells B c t.data
    constructor
    · intro i
      have inside := i.isLt
      have below : B.shapeBase + i.val < T.heights := by unfold shapeWords at blockEnd; omega
      rw [frameFinish _ (by omega)]
      exact complete.directory i
    · intro i j
      have within := T.row_address_fits c i j
      change B.answerRow i.val + j.val < B.answerRow (levels b) at within
      rw [Banks.sliceEnd] at within
      rw [frameFinish _ (by omega)]
      exact complete.answer i j
  · intro addr other past
    change addr < B.shapeBase at past
    rw [frameFinish _ (by omega)]
    change u.data[addr]? = _
    rw [frameShape addr (Or.inl past) (Or.inl (by change addr < T.heights; omega)), frameRoot _ other]
  · intro addr outsideTable outsideHeight other
    have outsideShape : addr < B.shapeBase ∨ B.shapeBase + shapeWords b ≤ addr := by
      rcases outsideTable with left | right
      · apply Or.inl
        have := T.directory_before c c
        omega
      · apply Or.inr
        have power := Nat.mul_le_mul_right (shapeWords b) (Nat.succ_le_of_lt c.isLt)
        simp only [Nat.succ_mul] at power
        change shapeStart T.base b c.val + shapeWords b ≤ addr
        unfold shapeStart
        unfold payloadWords at right
        omega
    rw [frameFinish _ other]
    change u.data[addr]? = _
    rw [frameShape _ outsideShape outsideHeight, frameRoot _ (by omega)]

/-- From an initialized descriptor and the first shape pointer, fill the
entire shared table. This execution includes all directory stamps,
the per-shape work, advancing the pointer and code, and the final guard. -/
theorem run_tableCode (T : Banks b workCap) (wide : 2 < 2 ^ bits)
    (input : Input M) (s : State M) (root : (reg s 13).val = T.base + 2 ^ b)
    (desc : (reg s 14).val = T.descriptor) (D : DescriptorAt T 0 s.data)
    (unsigned : 2 * b < 2 ^ bits) :
    ∃ t states work,
      work ≤ 2 ^ b * ((22 * b + 31) * levels b + 33) + 8 ∧
      run (tableCode (hi := hi) (hw := hw) wide) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (tableCode (hi := hi) (hw := hw) wide) input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      Completed T (2 ^ b) t.data ∧ DescriptorAt T (2 ^ b) t.data ∧
      (reg t 14).val = T.descriptor ∧
      (∀ addr, (addr < T.base ∨ T.base + payloadWords b ≤ addr) →
        (addr < T.heights ∨ T.heights + b ≤ addr) → addr ≠ T.descriptor + 2 →
        t.data[addr]? = s.data[addr]?) := by
  let code := tableCode (hi := hi) (hw := hw) wide
  have size : code.size = 79 := table_size wide
  let start := Phase.initial s
  have initial : AtShape T 0 start := ⟨rfl, root.trans T.start_first.symm, desc⟩
  let price := (22 * b + 31) * levels b + 33
  have scan : ∀ k ≤ 2 ^ b, ∃ t work, work ≤ k * price ∧ Steps code input work start t ∧
      AtShape T k t ∧ DescriptorAt T k t.data ∧ Completed T k t.data ∧
      (∀ addr, (addr < T.base ∨ T.base + payloadWords b ≤ addr) →
        (addr < T.heights ∨ T.heights + b ≤ addr) → addr ≠ T.descriptor + 2 →
        t.data[addr]? = s.data[addr]?) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨start, 0, Nat.zero_le _, .zero start, initial, D, Completed.empty T _, fun _ _ _ _ => rfl⟩
    | succ k ih =>
      intro bound
      obtain ⟨u, work, workBound, path, atShape, du, done, keep⟩ := ih (by omega)
      let c : Fin (2 ^ b) := ⟨k, bound⟩
      obtain ⟨v, cost, costBound, more, next, nextD, pointer, block, frame, allFrame⟩ :=
        shape_iteration c wide input atShape du unsigned
      have costFits : cost ≤ price := costBound
      have bound' : work + cost ≤ (k + 1) * price := by rw [Nat.succ_mul]; omega
      exact ⟨v, work + cost, bound', path.append more, next, nextD,
        done.publish pointer block frame, fun addr a h other => (allFrame addr a h other).trans (keep addr a h other)⟩
  obtain ⟨u, work, bound, path, atShape, du, done, keep⟩ := scan (2 ^ b) (Nat.le_refl _)
  obtain ⟨a, get, apc, _, count, _, _, codeReg, _, returnPtr, data⟩ := table_guard wide input atShape du
  obtain ⟨t, stop, loc, keepLast, finalData⟩ := step_branchLt_false (input := input) (code := code)
    (s := a) (x := 12) (y := 8) (yesPC := 7) (noPC := 78)
    (by rw [apc]; exact (fetchHead wide 6 (by decide)).trans rfl)
    (by rw [count, codeReg]; exact Nat.le_refl _) (by rw [size]; decide)
  have halt : step code input t = some (.halted t) :=
    step_halt_at (by rw [loc]; exact (fetchTail wide 8).trans rfl)
  have ran := ((path.append get).append (.cons stop (.zero t))).halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  have same := finalData.trans data
  refine ⟨t, states, work + 6 + 1 + 1, by dsimp [price] at bound; omega, ran, trace, trace.peak_eq, ?_, ?_, ?_, ?_⟩
  · rw [same]; exact done
  · rw [same]; exact du
  · rw [keepLast 14, returnPtr]
  · intro addr outside outsideHeights other
    rw [same, keep addr outside outsideHeights other]

/-- Apply the verified static query contract to a sealed copy of this
table. The shape and row addresses are the addresses already built by
the table sweep. -/
theorem Completed.sealed_payload {arenaCap : Nat} {T : Banks b arenaCap} (input : Input M)
    (fits : T.base + payloadWords b ≤ inputCap)
    (complete : Completed T (2 ^ b) input.words) :
    Ram.Payload input T.base b :=
  ShapeSweep.payload_of_shapeCells input T.shape (fun _ => rfl) fits
    (fun c => complete.pointer c c.isLt) (fun c => complete.shape c c.isLt)

omit hi hw in
/-- The existing descriptor initializer only needs a table region large
    enough to hold its counter and first shape pointer. Its smaller
    payload bound follows from the level table's larger region. -/
private def setupBanks (T : Banks b cap) : MicroTableBuild.Banks b cap where
  base := T.base
  heights := T.heights
  descriptor := T.descriptor
  tableBefore := by
    have rows : b ≤ levels b :=
      Nat.le_trans (Nat.le_mul_of_pos_left b (by decide : 0 < 2)) (Nat.le_add_right _ _)
    have slab : b + b * b ≤ shapeWords b :=
      Nat.add_le_add rows (Nat.mul_le_mul_right b rows)
    calc
      T.base + RamMicroMinimum.payloadWords b = T.base + 2 ^ b * (1 + (b + b * b)) :=
        congrArg (fun slab => T.base + 2 ^ b * slab) (Nat.add_assoc 1 b (b * b))
      _ = T.base + 2 ^ b + 2 ^ b * (b + b * b) := by
        rw [Nat.mul_add (2 ^ b) 1 (b + b * b), Nat.mul_one, Nat.add_assoc]
      _ ≤ T.base + 2 ^ b + 2 ^ b * shapeWords b :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ b) slab) (T.base + 2 ^ b)
      _ = T.base + payloadWords b := by rw [payloadWords, Nat.add_assoc]
      _ ≤ T.heights := T.tableBefore
  heightsBefore := T.heightsBefore
  fits := T.fits

/-- Initialize and build the table from bank bases and width. -/
def buildPhase (wide : 2 < 2 ^ bits) : Phase M :=
  (MicroTableBuild.setupPhase (hi := hi) (hw := hw) (by omega)).link (tablePhase wide)

theorem run_buildPhase (T : Banks b workCap) (wide : 2 < 2 ^ bits) (input : Input M) (s : State M)
    (base : (reg s 0).val = T.base) (width : (reg s 1).val = b)
    (heights : (reg s 2).val = T.heights) (desc : (reg s 14).val = T.descriptor) :
    ∃ t states work, work ≤ 2 ^ b * ((22 * b + 31) * levels b + 33) + (4 * b + 25) ∧
      run (buildPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase (hi := hi) (hw := hw) wide).code input
        (Phase.initial s) states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Completed T (2 ^ b) t.data ∧ (reg t 14).val = T.descriptor ∧
      (∀ addr, (addr < T.base ∨ T.base + payloadWords b ≤ addr) →
        (addr < T.heights ∨ T.heights + b ≤ addr) →
        (addr < T.descriptor ∨ T.descriptor + 5 ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  have wide' : 1 < 2 ^ bits := by omega
  obtain ⟨u, setup, root, ptr, init, setupFrame⟩ :=
    MicroTableBuild.run_setupCode (setupBanks T) wide' input s base width heights desc
  have initialized : DescriptorAt T 0 u.data := ⟨init.heights, init.width, init.code, init.count, init.base⟩
  obtain ⟨v, _, work, bound, sweep, _, _, complete, _, returnPtr, sweepFrame⟩ :=
    run_tableCode T wide input u root ptr initialized ((setupBanks T).widthFits hw)
  let table := tablePhase (hi := hi) (hw := hw) wide
  have ran : run table.code input work (Phase.initial u) = some ⟨v, work⟩ := sweep
  obtain ⟨t, states, regs, same, execution, trace, peak⟩ :=
    run_linked_pair (MicroTableBuild.setupPhase (hi := hi) (hw := hw) wide') table.code
      (Nat.zero_lt_of_lt table.haltFits) setup ran
  exact ⟨t, states, 4 * b + 17 + work, by omega, execution, trace, peak,
    by rw [same]; exact complete,
    by rw [MicroTableBuild.linked_register_eq regs, returnPtr],
    fun addr outsideTable outsideHeights outsideDescriptor => by rw [same,
      sweepFrame addr outsideTable outsideHeights (by omega), setupFrame addr outsideDescriptor]⟩

/-- Export a reader contract for the same retained addresses. The
    descriptor and the temporary height column lie beyond the payload. -/
theorem Completed.copy_payload {arenaCap : Nat} {T : Banks b arenaCap} {data : Array (Word bits)}
    (complete : Completed T (2 ^ b) data) (input : Input M)
    (retains : T.base + payloadWords b ≤ inputCap)
    (copy : ∀ a < T.base + payloadWords b, input.words[a]? = data[a]?) :
    Ram.Payload input T.base b := by
  have shapeEnd (c : Fin (2 ^ b)) : shapeStart T.base b c.val + shapeWords b ≤ T.base + payloadWords b := by
    have bound := Nat.mul_le_mul_right (shapeWords b) (Nat.succ_le_of_lt c.isLt)
    rw [Nat.succ_mul] at bound
    unfold shapeStart payloadWords
    omega
  refine ⟨retains, ?_, ?_, ?_⟩
  · intro c
    have inside := c.isLt
    rw [copy _ (by unfold payloadWords; omega)]
    exact complete.pointer c c.isLt
  · intro c i
    have stop := shapeEnd c
    have bounds := i.isLt
    rw [copy _ (by unfold shapeWords at stop; omega)]
    exact (complete.shape c c.isLt).directory i
  · intro c i j
    have stop := shapeEnd c
    have inside := T.row_address_fits c i j
    rw [Banks.sliceEnd] at inside
    change rowStart T.base b c.val i.val + j.val < shapeStart T.base b c.val + shapeWords b at inside
    rw [copy _ (Nat.lt_of_lt_of_le inside stop)]
    exact (complete.shape c c.isLt).answer i j

/-- Seal the completed table in an address-preserving input prefix. -/
theorem Completed.prefix_payload {arenaCap : Nat} {T : Banks b arenaCap} {data : Array (Word bits)}
    (complete : Completed T (2 ^ b) data) (fits : inputCap ≤ data.size)
    (retains : T.base + payloadWords b ≤ inputCap) :
    Ram.Payload (RamStaticEulerSeal.prefixInput (hi := hi) (hw := hw) data fits) T.base b :=
  complete.copy_payload _ retains fun _ below =>
    RamStaticEulerSeal.prefix_read data fits (Nat.lt_of_lt_of_le below retains)

theorem build_work_linear (n : Nat) :
    let w := blockWidth n
    2 ^ w * ((22 * w + 31) * levels w + 33) + (4 * w + 25) ≤ 6148 * (n + 1) + 25 := by
  intro w
  have pos : 0 < w := blockWidth_pos n
  have wide : w ≤ w * w := Nat.le_mul_of_pos_right w pos
  have row := Nat.mul_le_mul (show 22 * w + 31 ≤ 53 * w by omega)
    (show levels w ≤ 3 * w by unfold levels; omega)
  have mulEq : 53 * w * (3 * w) = 159 * (w * w) := by ac_rfl
  rw [mulEq] at row
  have all : (22 * w + 31) * levels w + 33 ≤ 192 * (w * w) := by omega
  have bank : 2 ^ w * (w * w) ≤ 32 * (n + 1) := by
    simpa only [Nat.pow_two] using micro_table_entries_bound n
  have work : 2 ^ w * ((22 * w + 31) * levels w + 33) ≤ 6144 * (n + 1) := calc
    _ ≤ 2 ^ w * (192 * (w * w)) := Nat.mul_le_mul_left _ all
    _ = 192 * (2 ^ w * (w * w)) := by ac_rfl
    _ ≤ 192 * (32 * (n + 1)) := Nat.mul_le_mul_left _ bank
    _ = _ := by rw [← Nat.mul_assoc]
  have logBound : OracleContract.L n ≤ n + 1 := by
    unfold OracleContract.L
    have smaller : Nat.log2 (n + 1) < 2 ^ Nat.log2 (n + 1) := Nat.lt_two_pow_self
    exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le smaller (Nat.log2_self_le (by omega)))
  have length : w ≤ n + 1 := by unfold w blockWidth; omega
  omega

end PaperB.StaticLookup.MicroLevel.TableBuild
