module

public import PaperB.RamMicroLevelRow

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.MicroLevel.ShapeSweep

open RamProgram RamProgram.FixedROM
open MicroLevel.Ram (levels shapeWords)
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (step_imm_at step_loadData_reg step_storeData_at step_branchLt_true
    step_branchLt_false mapHaltToGoto linked_return_of_halt_map)
open WordOps (add_no_wrap)
open Machine (Word)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def headCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 12 0, .imm 10 ⟨1, wide⟩, .loadData 0 14, .add 2 14 10, .loadData 1 2,
    .add 9 1 1, .add 9 9 10, .branchLt 12 9 8 53, .add 2 2 10, .loadData 2 2, .storeData 13 11]

private def tailCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 10 ⟨1, wide⟩, .add 0 14 10, .loadData 0 0, .add 11 11 0,
    .add 12 12 10, .add 13 13 10, .goto 1, .halt]

/-- Fill every row pointer and row for a single shape. The fixed row
worker returns to the pointer updates at PC 46. -/
def sweepCode (wide : 1 < 2 ^ bits) : Program M :=
  headCode (hi := hi) (hw := hw) wide ++
    (Ram.decodeRowPhase (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 11 46) ++
    tailCode (hi := hi) (hw := hw) wide

private theorem row_worker_size (wide : 1 < 2 ^ bits) :
    (Ram.decodeRowPhase (hi := hi) (hw := hw) wide).code.size = 35 := by
  simp only [Ram.decodeRowPhase, Phase.link, join, Array.size_append, Array.size_set, Array.size_map]
  change (MicroDecode.shapeCode (hi := hi) (hw := hw) wide).size + (4 + 14) = 35
  unfold MicroDecode.shapeCode
  simp only [Array.size_append, Array.size_map, Array.size_extract]
  rfl

private theorem middle_size (wide : 1 < 2 ^ bits) :
    (headCode (hi := hi) (hw := hw) wide ++
      (Ram.decodeRowPhase (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 11 46)).size = 46 := by
  simp only [Array.size_append, Array.size_map]
  rw [row_worker_size (hi := hi) (hw := hw) wide]
  rfl

theorem sweep_size (wide : 1 < 2 ^ bits) : (sweepCode (hi := hi) (hw := hw) wide).size = 54 := by
  unfold sweepCode
  rw [Array.size_append, middle_size]
  rfl

private theorem fetchHead (wide : 1 < 2 ^ bits) (j : Nat) (fit : j < 11) :
    (sweepCode (hi := hi) (hw := hw) wide)[j]? = (headCode (hi := hi) (hw := hw) wide)[j]? := by
  unfold sweepCode
  rw [Array.getElem?_append_left (by rw [middle_size]; omega), Array.getElem?_append_left fit]

private theorem fetchTail (wide : 1 < 2 ^ bits) (j : Nat) :
    (sweepCode (hi := hi) (hw := hw) wide)[46 + j]? = (tailCode (hi := hi) (hw := hw) wide)[j]? := by
  unfold sweepCode
  rw [Array.getElem?_append_right (by rw [middle_size]; omega), middle_size,
    show 46 + j - 46 = j by omega]

private theorem fetchWorker (wide : 1 < 2 ^ bits) (j : Nat) (op : Instr bits 15)
    (fetch : (Ram.decodeRowPhase (hi := hi) (hw := hw) wide).code[j]? = some op) :
    (sweepCode (hi := hi) (hw := hw) wide)[11 + j]? = some (mapHaltToGoto 11 46 op) := by
  have fit := (Array.getElem?_eq_some_iff.mp fetch).1
  rw [row_worker_size] at fit
  unfold sweepCode
  rw [Array.getElem?_append_left (by rw [middle_size]; omega),
    Array.getElem?_append_right (by change 11 ≤ 11 + j; omega)]
  rw [show 11 + j - (headCode (hi := hi) (hw := hw) wide).size = j by
    change 11 + j - 11 = j
    omega]
  rw [Array.getElem?_map, fetch]
  rfl

/-- The shape occupies its directory followed by the answer rows.
One reusable height bank and the three-word descriptor sit after it. -/
structure ShapeBanks (b cap : Nat) where
  shapeBase : Nat
  heightBase : Nat
  descriptor : Nat
  beforeHeight : shapeBase + shapeWords b ≤ heightBase
  beforeDescriptor : heightBase + b ≤ descriptor
  fits : descriptor + 3 ≤ cap

def ShapeBanks.answerRow {b cap : Nat} (B : ShapeBanks b cap) (i : Nat) : Nat :=
  B.shapeBase + levels b + i * b

private theorem ShapeBanks.row_stop {b cap : Nat} (B : ShapeBanks b cap) (i : Fin (levels b)) :
    B.answerRow i.val + b ≤ B.heightBase := by
  have last := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at last
  have := B.beforeHeight
  unfold answerRow
  unfold shapeWords at *
  omega

private theorem ShapeBanks.heightFits {b cap : Nat} (B : ShapeBanks b cap) : B.heightBase + b ≤ cap := by
  have := B.beforeDescriptor
  have := B.fits
  omega

private def ShapeBanks.rowBanks {b cap : Nat} (B : ShapeBanks b cap) (i : Fin (levels b)) :
    MicroRow.RowBanks b cap :=
  ⟨B.heightBase, B.answerRow i.val, B.heightFits, Nat.le_trans (B.row_stop i) (Nat.le_trans
    (Nat.le_add_right _ _) B.heightFits), Or.inr (B.row_stop i)⟩

/-- The descriptor is loaded by the machine, including the actual shape ID. -/
structure ShapeDescriptor {b : Nat} (B : ShapeBanks b workCap) (c : Fin (2 ^ b))
    (data : Array (Word bits)) : Prop where
  heights : (data[B.descriptor]?).map Fin.val = some B.heightBase
  width : (data[B.descriptor + 1]?).map Fin.val = some b
  code : (data[B.descriptor + 2]?).map Fin.val = some c.val

private structure AtRow {b : Nat} (B : ShapeBanks b workCap) (i : Nat) (s : State M) : Prop where
  pc : s.pc = 1
  answerBase : (reg s 11).val = B.answerRow i
  lower : (reg s 12).val = i
  rowAddress : (reg s 13).val = B.shapeBase + i
  descriptor : (reg s 14).val = B.descriptor

private theorem read_fixed (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {d a : Fin 15} {j v : Nat} (pc : s.pc = j)
    (fetch : (sweepCode (hi := hi) (hw := hw) wide)[j]? = some (.loadData d a))
    (next : j + 1 < 54) (fit : (reg s a).val < workCap)
    (cell : (s.data[(reg s a).val]?).map Fin.val = some v) :
    ∃ t, step (sweepCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = j + 1 ∧
      (reg t d).val = v ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, read, loc, value, keep, frame⟩ := step_loadData_reg (input := input)
    (code := sweepCode (hi := hi) (hw := hw) wide) (dst := d) (addrReg := a) (pc.symm ▸ fetch)
    (by rw [pc, sweep_size]; exact next) fit cell
  exact ⟨t, read, pc ▸ loc, value, keep, frame⟩

private theorem add_fixed (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {d a b : Fin 15} {j x y : Nat} (pc : s.pc = j)
    (fetch : (sweepCode (hi := hi) (hw := hw) wide)[j]? = some (.add d a b))
    (next : j + 1 < 54) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (fit : x + y < 2 ^ bits) :
    ∃ t, step (sweepCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = j + 1 ∧
      (reg t d).val = x + y ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, add, loc, value, keep, frame⟩ := step_add_at (input := input)
    (code := sweepCode (hi := hi) (hw := hw) wide) (s := s) (dst := d) (lhs := a) (rhs := b)
    (pc.symm ▸ fetch) (by rw [pc, sweep_size]; exact next)
  have fit' : (reg s a).val + (reg s b).val < 2 ^ bits := by rwa [left, right]
  refine ⟨t, add, pc ▸ loc, ?_, keep, frame⟩
  rw [value, add_no_wrap _ _ fit', left, right]

/-- Read the shape width and height base before the final guard, without
altering the descriptor or the saved loop state. -/
private theorem before_guard {b i : Nat} {B : ShapeBanks b workCap} {c : Fin (2 ^ b)}
    (wide : 1 < 2 ^ bits) (input : Input M) {s : State M} (atRow : AtRow B i s)
    (descriptor : ShapeDescriptor B c s.data) (unsigned : 2 * b < 2 ^ bits) :
    ∃ t, Steps (sweepCode (hi := hi) (hw := hw) wide) input 6 s t ∧ t.pc = 7 ∧
      (reg t 0).val = B.heightBase ∧ (reg t 1).val = b ∧ (reg t 9).val = levels b ∧
      (reg t 2).val = B.descriptor + 1 ∧ (reg t 10).val = 1 ∧
      (∀ r : Fin 15, r.val ≥ 11 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := sweepCode (hi := hi) (hw := hw) wide
  have size : code.size = 54 := sweep_size wide
  have room := B.fits
  obtain ⟨a, one, apc, unit, ak, ad⟩ := step_imm_at (input := input) (code := code)
    (s := s) (d := 10) (w := ⟨1, wide⟩)
    (by rw [atRow.pc]; exact (fetchHead wide 1 (by decide)).trans rfl) (by rw [atRow.pc, size]; decide)
  have pA : a.pc = 2 := by rw [apc, atRow.pc]
  have descA : (reg a 14).val = B.descriptor := by rw [ak 14 (by decide), atRow.descriptor]
  obtain ⟨v, readHeight, vpc, hBase, vk, vd⟩ := read_fixed wide input (d := 0) (a := 14)
    pA ((fetchHead wide 2 (by decide)).trans rfl) (by decide) (by rw [descA]; omega)
    (by rw [descA, ad]; exact descriptor.heights)
  have descV : (reg v 14).val = B.descriptor := by rw [vk 14 (by decide), descA]
  have unitV : (reg v 10).val = 1 := by rw [vk 10 (by decide), unit]
  have below : B.descriptor + 1 < 2 ^ bits := by omega
  obtain ⟨w, offset, wpc, index, wk, wd⟩ := add_fixed wide input (d := 2) (a := 14) (b := 10)
    vpc ((fetchHead wide 3 (by decide)).trans rfl) (by decide) descV unitV below
  have memW : w.data = s.data := wd.trans (vd.trans ad)
  obtain ⟨t, readWidth, tpc, width, tk, td⟩ := read_fixed wide input (d := 1) (a := 2)
    wpc ((fetchHead wide 4 (by decide)).trans rfl) (by decide) (by rw [index]; omega)
    (by rw [index, memW]; exact descriptor.width)
  obtain ⟨p, double, ppc, twice, kp, dp⟩ := add_fixed wide input (d := 9) (a := 1) (b := 1)
    tpc ((fetchHead wide 5 (by decide)).trans rfl) (by decide) width width (by omega)
  have oneP : (reg p 10).val = 1 := by rw [kp 10 (by decide), tk 10 (by decide), wk 10 (by decide), unitV]
  obtain ⟨q, finish, qpc, count, kq, dq⟩ := add_fixed wide input (d := 9) (a := 9) (b := 10)
    ppc ((fetchHead wide 6 (by decide)).trans rfl) (by decide) twice oneP (by
      have before := B.beforeHeight
      have height := B.beforeDescriptor
      unfold shapeWords at before
      unfold levels at before
      omega)
  refine ⟨q, .cons one (.cons readHeight (.cons offset (.cons readWidth (.cons double (.cons finish (.zero q)))))),
    qpc, ?_, ?_, by rw [count, levels, Nat.two_mul], ?_, ?_, ?_, dq.trans (dp.trans (td.trans memW))⟩
  · rw [kq 0 (by decide), kp 0 (by decide), tk 0 (by decide), wk 0 (by decide), hBase]
  · rw [kq 1 (by decide), kp 1 (by decide), width]
  · rw [kq 2 (by decide), kp 2 (by decide), tk 2 (by decide), index]
  · rw [kq 10 (by decide), oneP]
  · intro r saved
    have distinct (x : Fin 15) (below : x.val < 11) : r ≠ x := fun eq => by subst r; omega
    rw [kq r (distinct 9 (by decide)), kp r (distinct 9 (by decide)),
      tk r (distinct 1 (by decide)), wk r (distinct 2 (by decide)),
      vk r (distinct 0 (by decide)), ak r (distinct 10 (by decide))]

private theorem after_worker {b : Nat} {B : ShapeBanks b workCap} {c : Fin (2 ^ b)} {i : Fin (levels b)}
    (wide : 1 < 2 ^ bits) (input : Input M) {s : State M} (pc : s.pc = 46)
    (r11 : (reg s 11).val = B.answerRow i.val) (r12 : (reg s 12).val = i.val)
    (r13 : (reg s 13).val = B.shapeBase + i.val) (r14 : (reg s 14).val = B.descriptor)
    (descriptor : ShapeDescriptor B c s.data) :
    ∃ t, Steps (sweepCode (hi := hi) (hw := hw) wide) input 7 s t ∧
      AtRow B (i.val + 1) t ∧ t.data = s.data := by
  let code := sweepCode (hi := hi) (hw := hw) wide
  have size : code.size = 54 := sweep_size wide
  have room := B.fits
  have order := B.beforeDescriptor
  have shapeFits := B.beforeHeight
  unfold shapeWords at shapeFits
  have rowFits := B.row_stop i
  have widthFit := i.isLt
  obtain ⟨a, setOne, apc, unit, ak, ad⟩ := step_imm_at (input := input) (code := code)
    (s := s) (d := 10) (w := ⟨1, wide⟩)
    (by rw [pc]; exact (fetchTail wide 0).trans rfl) (by rw [pc, size]; decide)
  have aPC : a.pc = 47 := by rw [apc, pc]
  have unitA : (reg a 10).val = 1 := by rw [unit]
  have descA : (reg a 14).val = B.descriptor := by rw [ak 14 (by decide), r14]
  obtain ⟨v, addr, vpc, index, vk, vd⟩ := add_fixed wide input (d := 0) (a := 14) (b := 10)
    aPC ((fetchTail wide 1).trans rfl) (by decide) descA unitA (by omega)
  obtain ⟨w, read, wpc, width, wk, wd⟩ := read_fixed wide input (d := 0) (a := 0)
    vpc ((fetchTail wide 2).trans rfl) (by decide) (by rw [index]; omega)
    (by rw [index, vd, ad]; exact descriptor.width)
  have nextBase : B.answerRow (i.val + 1) = B.answerRow i.val + b := by
    unfold ShapeBanks.answerRow
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have oldBase : (reg w 11).val = B.answerRow i.val := by
    rw [wk 11 (by decide), vk 11 (by decide), ak 11 (by decide), r11]
  obtain ⟨p, bumpBase, ppc, newBase, pk, pd⟩ := add_fixed wide input (d := 11) (a := 11) (b := 0)
    wpc ((fetchTail wide 3).trans rfl) (by decide) oldBase width (by omega)
  have oldRow : (reg p 12).val = i.val := by
    rw [pk 12 (by decide), wk 12 (by decide), vk 12 (by decide), ak 12 (by decide), r12]
  have oneP : (reg p 10).val = 1 := by
    rw [pk 10 (by decide), wk 10 (by decide), vk 10 (by decide), unitA]
  obtain ⟨q, bumpRow, qpc, newRow, qk, qd⟩ := add_fixed wide input (d := 12) (a := 12) (b := 10)
    ppc ((fetchTail wide 4).trans rfl) (by decide) oldRow oneP (by omega)
  have oldPtr : (reg q 13).val = B.shapeBase + i.val := by
    rw [qk 13 (by decide), pk 13 (by decide), wk 13 (by decide), vk 13 (by decide), ak 13 (by decide), r13]
  have oneQ : (reg q 10).val = 1 := by rw [qk 10 (by decide), oneP]
  obtain ⟨f, bumpPtr, fpc, newPtr, fk, fd⟩ := add_fixed wide input (d := 13) (a := 13) (b := 10)
    qpc ((fetchTail wide 5).trans rfl) (by decide) oldPtr oneQ (by omega)
  let t : State M := {f with pc := 1}
  have back : step code input f = some (.next t) :=
    step_goto_at (by rw [fpc]; exact (fetchTail wide 6).trans rfl) (by rw [size]; decide)
  refine ⟨t, .cons setOne (.cons addr (.cons read (.cons bumpBase (.cons bumpRow
    (.cons bumpPtr (.cons back (.zero t))))))), ⟨rfl, ?_, ?_, ?_, ?_⟩,
    fd.trans (qd.trans (pd.trans (wd.trans (vd.trans ad))))⟩
  · change (reg f 11).val = _
    rw [fk 11 (by decide), qk 11 (by decide), newBase, nextBase]
  · change (reg f 12).val = _
    rw [fk 12 (by decide), newRow]
  · change (reg f 13).val = _
    rw [newPtr, Nat.add_assoc]
  · change (reg f 14).val = _
    rw [fk 14 (by decide), qk 14 (by decide), pk 14 (by decide), wk 14 (by decide),
      vk 14 (by decide), descA]

/-- An address outside this one row, its directory cell, and the common
height scratch still has its starting word after the iteration. -/
private def ShapeBanks.outsideRow {b cap : Nat} (B : ShapeBanks b cap) (i addr : Nat) : Prop :=
  addr ≠ B.shapeBase + i ∧
  (addr < B.answerRow i ∨ B.answerRow i + b ≤ addr) ∧
  (addr < B.heightBase ∨ B.heightBase + b ≤ addr)

private theorem ShapeDescriptor.frame {b : Nat} {B : ShapeBanks b workCap} {c : Fin (2 ^ b)}
    {data after : Array (Word bits)} (D : ShapeDescriptor B c data)
    (kept : ∀ j, B.descriptor ≤ j → after[j]? = data[j]?) :
    ShapeDescriptor B c after := by
  constructor
  · rw [kept _ (Nat.le_refl _)]
    exact D.heights
  · rw [kept _ (by omega)]
    exact D.width
  · rw [kept _ (by omega)]
    exact D.code

private theorem sweep_row {b : Nat} {B : ShapeBanks b workCap} {c : Fin (2 ^ b)}
    (wide : 1 < 2 ^ bits) (input : Input M) {s : State M} (i : Fin (levels b))
    (atRow : AtRow B i.val s) (descriptor : ShapeDescriptor B c s.data)
    (unsigned : 2 * b < 2 ^ bits) :
    ∃ t work, work ≤ 22 * b + 31 ∧ Steps (sweepCode (hi := hi) (hw := hw) wide) input work s t ∧
      AtRow B (i.val + 1) t ∧
      (t.data[B.shapeBase + i.val]?).map Fin.val = some (B.answerRow i.val) ∧
      (∀ j : Fin b, (t.data[B.answerRow i.val + j.val]?).map Fin.val =
        some (answer c i j)) ∧
      (∀ addr, B.outsideRow i.val addr → t.data[addr]? = s.data[addr]?) := by
  let code := sweepCode (hi := hi) (hw := hw) wide
  have size : code.size = 54 := sweep_size wide
  have room := B.fits
  have below := B.beforeHeight
  unfold shapeWords at below
  have desc := B.beforeDescriptor
  have iLt := i.isLt
  obtain ⟨a, prepare, apc, heights, width, count, address, unit, ak, ad⟩ := before_guard wide input atRow descriptor unsigned
  obtain ⟨v, guard, vpc, vk, vd⟩ := step_branchLt_true (input := input) (code := code)
    (s := a) (x := 12) (y := 9) (yesPC := 8) (noPC := 53)
    (by rw [apc]; exact (fetchHead wide 7 (by decide)).trans rfl)
    (by rw [count, ak 12 (by decide), atRow.lower]; exact iLt) (by rw [size]; decide)
  have oldAddr : (reg v 2).val = B.descriptor + 1 := by rw [vk 2, address]
  have oneV : (reg v 10).val = 1 := by rw [vk 10, unit]
  obtain ⟨w, toCode, wpc, codeAddr, wk, wd⟩ := add_fixed wide input (d := 2) (a := 2) (b := 10)
    vpc ((fetchHead wide 8 (by decide)).trans rfl) (by decide) oldAddr oneV (by omega)
  have dataW := wd.trans (vd.trans ad)
  obtain ⟨p, readCode, ppc, shapeCode, pk, pd⟩ := read_fixed wide input (d := 2) (a := 2)
    wpc ((fetchHead wide 9 (by decide)).trans rfl) (by decide)
    (by rw [codeAddr]; omega) (by rw [codeAddr, dataW]; exact descriptor.code)
  have ptrP : (reg p 13).val = B.shapeBase + i.val := by
    rw [pk 13 (by decide), wk 13 (by decide), vk 13, ak 13 (by decide), atRow.rowAddress]
  have baseP : (reg p 11).val = B.answerRow i.val := by
    rw [pk 11 (by decide), wk 11 (by decide), vk 11, ak 11 (by decide), atRow.answerBase]
  have pointerFits : (reg p 13).val < workCap := by rw [ptrP]; omega
  obtain ⟨q, store, qpc, changed, qk⟩ := step_storeData_at (input := input) (code := code)
    (s := p) (addr := 13) (src := 11)
    (by rw [ppc]; exact (fetchHead wide 10 (by decide)).trans rfl)
    (by rw [ppc, size]; decide) pointerFits
  have dataP := pd.trans dataW
  have pointer : (q.data[B.shapeBase + i.val]?).map Fin.val = some (B.answerRow i.val) := by
    rw [← ptrP, changed, Array.getElem?_set_self (by rw [p.data_size]; exact pointerFits)]
    simp only [Option.map_some]
    rw [baseP]
  have pointerFrame (addr : Nat) (other : addr ≠ B.shapeBase + i.val) : q.data[addr]? = s.data[addr]? := by
    rw [changed, Array.getElem?_set_ne (by rw [p.data_size]; exact pointerFits)
      (by rwa [ptrP, ne_comm]), dataP]
  have qKeep (r : Fin 15) (live : 11 ≤ r.val) : reg q r = reg s r := by
    have ne2 : r ≠ 2 := fun eq => by subst r; exact (by decide : ¬ 11 ≤ (2 : Fin 15).val) live
    rw [qk r, pk r ne2, wk r ne2, vk r, ak r live]
  have heightQ : (reg q 0).val = B.heightBase := by
    rw [qk 0, pk 0 (by decide), wk 0 (by decide), vk 0, heights]
  have widthQ : (reg q 1).val = b := by rw [qk 1, pk 1 (by decide), wk 1 (by decide), vk 1, width]
  have shapeQ : (reg q 2).val = c.val := by rw [qk 2, shapeCode]
  have baseQ : (reg q 11).val = B.answerRow i.val := by rw [qKeep 11 (by decide), atRow.answerBase]
  have rowQ : (reg q 12).val = i.val := by rw [qKeep 12 (by decide), atRow.lower]
  obtain ⟨u, _, cost, costBound, ran, _, _, answers, bodyFrame⟩ :=
    Ram.run_decodeRowPhase (B.rowBanks i) c i wide input q unsigned heightQ widthQ shapeQ baseQ rowQ
  have body : Steps code input cost (relocateStatePC 11 (Phase.initial q)) {u with pc := 46} :=
    linked_return_of_halt_map (entry := 11) (ret := 46) ran (fetchWorker wide) (by rw [size]; decide)
  have origin : relocateStatePC 11 (Phase.initial q) = q := by
    change {q with pc := 11} = q
    have at11 : q.pc = 11 := by rw [qpc, ppc]
    rw [← at11]
  rw [origin] at body
  let returned : State M := {u with pc := 46}
  have returnedReg (r : Fin 15) (live : 11 ≤ r.val) : reg returned r = reg s r :=
    (Ram.decodeRow_register_frame wide input ran r live).trans (qKeep r live)
  have kept (addr : Nat) (outside : B.outsideRow i.val addr) :
      returned.data[addr]? = s.data[addr]? :=
    (bodyFrame addr outside.2.1 outside.2.2).trans (pointerFrame addr outside.1)
  have descReturned : ShapeDescriptor B c returned.data := descriptor.frame (fun addr after =>
    kept addr ⟨by omega, Or.inr (by have := B.row_stop i; omega), Or.inr (by omega)⟩)
  obtain ⟨t, advance, nextRow, finalData⟩ := after_worker (i := i) wide input (s := returned) rfl
    (by rw [returnedReg 11 (by decide), atRow.answerBase])
    (by rw [returnedReg 12 (by decide), atRow.lower])
    (by rw [returnedReg 13 (by decide), atRow.rowAddress])
    (by rw [returnedReg 14 (by decide), atRow.descriptor]) descReturned
  have setup : Steps code input 10 s q :=
    prepare.append (.cons guard (.cons toCode (.cons readCode (.cons store (.zero q)))))
  refine ⟨t, 10 + cost + 7, by omega, (setup.append body).append advance, nextRow, ?_, ?_, ?_⟩
  · have ptrBefore : B.shapeBase + i.val < B.answerRow i.val := by
      unfold ShapeBanks.answerRow
      omega
    rw [finalData]
    change (u.data[B.shapeBase + i.val]?).map Fin.val = _
    rw [bodyFrame _ (Or.inl ptrBefore) (Or.inl (by change B.shapeBase + i.val < B.heightBase; omega))]
    exact pointer
  · intro j
    rw [finalData]
    exact answers j
  · intro addr outside
    rw [finalData, kept addr outside]

/-- The directory and every answer row of a completed shape. These are
the two per-shape banks read by the constant-time micro lookup. -/
structure ShapeCells {b : Nat} (B : ShapeBanks b workCap) (c : Fin (2 ^ b))
    (data : Array (Word bits)) : Prop where
  directory : ∀ i : Fin (levels b), (data[B.shapeBase + i.val]?).map Fin.val = some (B.answerRow i.val)
  answer : ∀ (i : Fin (levels b)) (j : Fin b), (data[B.answerRow i.val + j.val]?).map Fin.val =
    some (MicroLevel.answer c i j)

private theorem rowEnd {b cap : Nat} (B : ShapeBanks b cap) (i : Fin (levels b)) :
    B.answerRow i.val + b ≤ B.shapeBase + shapeWords b := by
  have last := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at last
  unfold ShapeBanks.answerRow shapeWords
  omega

private theorem before_row {b cap : Nat} (B : ShapeBanks b cap) (old current : Fin (levels b))
    (earlier : old.val < current.val) :
    B.answerRow old.val + b ≤ B.answerRow current.val := by
  have product := Nat.mul_le_mul_right b (Nat.succ_le_of_lt earlier)
  rw [Nat.succ_mul] at product
  unfold ShapeBanks.answerRow
  omega

/-- Build all rows for one shape on the fixed word RAM. The constructor
writes both indirection levels inside the shape (row pointers and row
cells), touches only the shape and reusable height banks, and gives
the exact peak for the witnessed execution. -/
theorem run_sweepCode {b : Nat} (B : ShapeBanks b workCap) (c : Fin (2 ^ b))
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (head : (reg s 11).val = B.answerRow 0)
    (output : (reg s 13).val = B.shapeBase) (descriptorReg : (reg s 14).val = B.descriptor)
    (descriptor : ShapeDescriptor B c s.data) (unsigned : 2 * b < 2 ^ bits) :
    ∃ t states work, work ≤ (22 * b + 31) * levels b + 9 ∧
      run (sweepCode (hi := hi) (hw := hw) wide) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (sweepCode (hi := hi) (hw := hw) wide) input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ ShapeCells B c t.data ∧
      (∀ addr, (addr < B.shapeBase ∨ B.shapeBase + shapeWords b ≤ addr) →
        (addr < B.heightBase ∨ B.heightBase + b ≤ addr) → t.data[addr]? = s.data[addr]?) ∧
      (reg t 11).val = B.answerRow (levels b) ∧ (reg t 14).val = B.descriptor := by
  let code := sweepCode (hi := hi) (hw := hw) wide
  have size : code.size = 54 := sweep_size wide
  let start := Phase.initial s
  have startPC : start.pc = 0 := rfl
  obtain ⟨init, zero, initPC, cursor, keep, initData⟩ := step_imm_at
    (input := input) (code := code) (s := start) (d := 12) (w := 0)
    ((fetchHead wide 0 (by decide)).trans rfl) (by rw [startPC, size]; decide)
  have first : AtRow B 0 init := by
    refine ⟨by rw [initPC, startPC], ?_, ?_, ?_, ?_⟩
    · rw [keep 11 (by decide)]; exact head
    · rw [cursor]; rfl
    · rw [keep 13 (by decide), Nat.add_zero]; exact output
    · rw [keep 14 (by decide)]; exact descriptorReg
  have scan : ∀ k ≤ levels b, ∃ t work, work ≤ (22 * b + 31) * k + 1 ∧
      Steps code input work start t ∧ AtRow B k t ∧
      (∀ i : Fin (levels b), i.val < k → (t.data[B.shapeBase + i.val]?).map Fin.val = some (B.answerRow i.val)) ∧
      (∀ (i : Fin (levels b)) (j : Fin b), i.val < k → (t.data[B.answerRow i.val + j.val]?).map Fin.val =
        some (answer c i j)) ∧
      (∀ addr, (addr < B.shapeBase ∨ B.shapeBase + shapeWords b ≤ addr) →
        (addr < B.heightBase ∨ B.heightBase + b ≤ addr) → t.data[addr]? = s.data[addr]?) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨init, 1, by simp, .cons zero (.zero init), first,
        fun i impossible => False.elim (Nat.not_lt_zero i.val impossible),
        fun i _ impossible => False.elim (Nat.not_lt_zero i.val impossible),
        fun addr _ _ => by rw [initData]; rfl⟩
    | succ k ih =>
      intro bound
      obtain ⟨t, work, workBound, path, atRow, directory, cells, frame⟩ := ih (by omega)
      let i : Fin (levels b) := ⟨k, bound⟩
      have beforeHeight := B.beforeHeight
      have dirFits : B.shapeBase + levels b ≤ B.shapeBase + shapeWords b := by
        unfold shapeWords
        omega
      have beforeDesc := B.beforeDescriptor
      have src := descriptor.frame (fun addr after =>
        frame addr (Or.inr (by omega)) (Or.inr (by omega)))
      obtain ⟨u, cost, costBound, rowSteps, nextRow, pointer, rowValues, others⟩ :=
        sweep_row wide input i atRow src unsigned
      have advancedBudget : work + cost ≤ (22 * b + 31) * (k + 1) + 1 := by
        rw [Nat.mul_succ]
        omega
      have iVal : i.val = k := rfl
      have iLt := i.isLt
      refine ⟨u, work + cost, advancedBudget, path.append rowSteps, nextRow, ?_, ?_, ?_⟩
      · intro j past
        by_cases same : j = i
        · subst j
          exact pointer
        · have ne : j.val ≠ i.val := fun eq => same (Fin.ext eq)
          have jLt := j.isLt
          have addrBefore : B.shapeBase + j.val < B.answerRow i.val := by
            unfold ShapeBanks.answerRow
            omega
          rw [others _ ⟨by omega, Or.inl addrBefore, Or.inl (by omega)⟩]
          exact directory j (by omega)
      · intro j h past
        by_cases same : j = i
        · subst j
          exact rowValues h
        · have ne : j.val ≠ i.val := fun eq => same (Fin.ext eq)
          have earlier : j.val < i.val := by omega
          have disjoint := before_row B j i earlier
          have jEnd := rowEnd B j
          have hi := h.isLt
          have out : B.outsideRow i.val (B.answerRow j.val + h.val) := by
            refine ⟨?_, Or.inl (by omega), Or.inl (by omega)⟩
            unfold ShapeBanks.answerRow
            omega
          rw [others _ out]
          exact cells j h earlier
      · intro addr otherShape otherHeight
        have iEnd := rowEnd B i
        have out : B.outsideRow i.val addr := by
          refine ⟨?_, ?_, otherHeight⟩
          · omega
          · rcases otherShape with left | right
            · apply Or.inl
              unfold ShapeBanks.answerRow
              omega
            · exact Or.inr (Nat.le_trans iEnd right)
        rw [others addr out, frame addr otherShape otherHeight]
  obtain ⟨u, work, bound, path, atRow, directory, cells, frame⟩ := scan (levels b) (Nat.le_refl _)
  have src := descriptor.frame (fun addr after =>
    frame addr (Or.inr (by have := B.beforeHeight; have := B.beforeDescriptor; omega))
      (Or.inr (by have := B.beforeDescriptor; omega)))
  obtain ⟨a, refresh, apc, _, _, count, _, _, stable, reads⟩ := before_guard wide input atRow src unsigned
  obtain ⟨t, stop, loc, finalRegs, data⟩ := step_branchLt_false (input := input) (code := code)
    (s := a) (x := 12) (y := 9) (yesPC := 8) (noPC := 53)
    (by rw [apc]; exact (fetchHead wide 7 (by decide)).trans rfl)
    (by rw [count, stable 12 (by decide), atRow.lower]; exact Nat.le_refl _) (by rw [size]; decide)
  have halt : step code input t = some (.halted t) :=
    step_halt_at (by rw [loc]; exact (fetchTail wide 7).trans rfl)
  have ran := ((path.append refresh).append (.cons stop (.zero t))).halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  refine ⟨t, states, work + 6 + 1 + 1, by omega, ran, trace, trace.peak_eq, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [data, reads]
    exact directory i i.isLt
  · intro i j
    rw [data, reads]
    exact cells i j i.isLt
  · intro addr otherShape otherHeight
    rw [data, reads, frame addr otherShape otherHeight]
  · rw [finalRegs 11, stable 11 (by decide), atRow.answerBase]
  · rw [finalRegs 14, stable 14 (by decide), atRow.descriptor]

/-- The sealed microtable contract is obtained from the global shape
directory and the per-shape banks. Row addresses agree with the exact
three-load query layout, including all directory words. -/
theorem payload_of_shapeCells {b base arenaCap : Nat} (input : Input M)
    (B : Fin (2 ^ b) → ShapeBanks b arenaCap)
    (starts : ∀ c, (B c).shapeBase = Ram.shapeStart base b c.val)
    (fits : base + Ram.payloadWords b ≤ inputCap)
    (directory : ∀ c : Fin (2 ^ b), (input.words[base + c.val]?).map Fin.val =
      some (Ram.shapeStart base b c.val))
    (shapes : ∀ c, ShapeCells (B c) c input.words) :
    Ram.Payload input base b where
  fits := fits
  shape := directory
  row c i := by
    have packed := (shapes c).directory i
    simpa only [ShapeBanks.answerRow, starts, Ram.rowStart] using packed
  cell c i j := by
    have packed := (shapes c).answer i j
    simpa only [ShapeBanks.answerRow, starts, Ram.rowStart] using packed


end PaperB.StaticLookup.MicroLevel.ShapeSweep
