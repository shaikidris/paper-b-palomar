module

public import PaperB.RamOccurrenceSelect

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

namespace PaperB.StaticLookup.Occurrence

open PaperB.ExitMap
open PaperB.ExitMap.Retention (Block TagsFit decodeInterval)
open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamEndpointSelect (Pick)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

structure Words where
  parent : Nat
  kind : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def zeroWords : Words := ⟨0, 0, 0, 0⟩

def Cell.offset : Cell → Nat
  | .endpoint j => 4 * j.val
  | .drop j => 8 + 4 * j.val

theorem Cell.offset_bound (cell : Cell) : cell.offset ≤ 12 := by
  cases cell <;> simp only [Cell.offset] <;> omega

def fromWords {bits : Nat} (raw : Block bits 18) (source : Nat) : Words :=
  if source = 0 then zeroWords
  else
    let atOffset : Fin 16 := if source = 2 then 6 else 2
    ⟨4 * (raw 0).val + source,
      (raw ⟨atOffset.val, by omega⟩).val,
      (raw ⟨atOffset.val + 1, by omega⟩).val,
      (raw ⟨atOffset.val + 2, by omega⟩).val⟩

def rowSource {bits : Nat} (raw : Block bits 18) (cell : Cell) : Nat :=
  selectSource (raw 0).val (readSlotTag (raw 5).val) (readSlotTag (raw 9).val) cell

theorem rowSource_le {bits : Nat} (raw : Block bits 18) (cell : Cell) : rowSource raw cell ≤ 2 := by
  cases cell <;> simp only [rowSource, selectSource] <;>
    (repeat first | split | exact (by decide : 0 ≤ 2) | exact (by decide : 1 ≤ 2) | exact (by decide : 2 ≤ 2))

def Words.interval (w : Words) : Interval :=
  if w.kind = 1 then .span w.lo w.hi else .empty

theorem fromWords_exact {bits : Nat} (raw : Block bits 18) (cell : Cell) :
    let w := fromWords raw (rowSource raw cell)
    (w.parent, w.interval) = enteringWords raw cell := by
  let k := rowSource raw cell
  have small := rowSource_le raw cell
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by change k ≤ 2 at small; omega
  change ((fromWords raw k).parent, (fromWords raw k).interval) = _
  unfold enteringWords
  rw [show selectSource (raw 0).val (readSlotTag (raw 5).val) (readSlotTag (raw 9).val) cell = k from rfl]
  rcases casesK with h | h | h <;> rw [h] <;> rfl

structure Written {bits : Nat} (addr : Nat) (w : Words) (data : Array (Word bits)) : Prop where
  parent : atCell data addr w.parent
  kind : atCell data (addr + 1) w.kind
  lo : atCell data (addr + 2) w.lo
  hi : atCell data (addr + 3) w.hi

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def image (s : State M) : Image :=
  ⟨fun j => (reg s j).val, fun a => (s.data[a]?).map Fin.val⟩

private theorem val_reg (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem keep_reg (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem keep_cell (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem store_reg (I : Image) (addr v : Nat) (r : Fin 15) :
    (I.setCell addr v).reg r = I.reg r := rfl

private theorem same_words {a b : Array (Word bits)}
    (pointwise : ∀ j : Nat, (a[j]?).map Fin.val = (b[j]?).map Fin.val) : a = b := by
  apply Array.ext_getElem?
  intro j
  exact Option.map_injective (f := (Fin.val : Word bits → Nat))
    (fun _ _ e => Fin.ext e) (pointwise j)

private def lit (wide : 16 < 2 ^ bits) (v : Nat) (h : v ≤ 16) : Word bits :=
  ⟨v, Nat.lt_of_le_of_lt h wide⟩

private def loadOps (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.read 2 11, .constant 13 (lit wide 5 (by decide)), .add 13 11 13, .read 5 13,
    .constant 13 (lit wide 9 (by decide)), .add 13 11 13, .read 6 13,
    .constant 8 (lit wide 1 (by decide)), .constant 9 (lit wide 2 (by decide)),
    .constant 12 0, .constant 10 (lit wide 6 (by decide))]

private def loadPhase (wide : 16 < 2 ^ bits) : Phase M :=
  RamLayoutStraight.phase (loadOps wide)

private structure Loaded (p left right : Nat) (s : State M) : Prop where
  parent : (reg s 2).val = p
  leftSlot : (reg s 5).val = left
  rightSlot : (reg s 6).val = right
  one : (reg s 8).val = 1
  two : (reg s 9).val = 2
  six : (reg s 10).val = 6
  zero : (reg s 12).val = 0

set_option linter.unusedSimpArgs false in
private theorem run_load (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (raw : Block bits 18) (fit : (reg s 11).val + 18 ≤ workCap)
    (source : ∀ j : Fin 18, atCell s.data ((reg s 11).val + j.val) (raw j).val) :
    ∃ t, run (loadPhase wide).code input 12 (Phase.initial s) = some ⟨t, 12⟩ ∧
      Loaded (raw 0).val (raw 5).val (raw 9).val t ∧
      (∀ r, r ∈ ([0, 1, 11, 14] : List (Fin 15)) → reg t r = reg s r) ∧ t.data = s.data := by
  let I := image s
  have cell0 : I.cell (I.reg 11) = some (raw 0).val := by
    dsimp only [I, image]
    simpa only [Fin.val_zero, Nat.add_zero] using (show (s.data[(reg s 11).val + (0 : Fin 18).val]?).map Fin.val = _ from source 0)
  have cell5 : I.cell (I.reg 11 + 5) = some (raw 5).val := source 5
  have cell9 : I.cell (I.reg 11 + 9) = some (raw 9).val := source 9
  have hfit : I.reg 11 + 18 ≤ workCap := fit
  have safe : Fits workCap (loadOps wide) I := by
    simp (disch := decide) only [loadOps, Fits, Op.fits, Op.eval, val_reg, keep_reg, keep_cell,
      lit, Fin.val_mk, cell0, cell5, cell9, Option.isSome_some, Option.getD_some, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (loadOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, same_words out.2⟩
  all_goals try
    rw [out.1]
    simp (disch := decide) only [eval, loadOps, List.foldl_cons, List.foldl_nil, Op.eval,
      val_reg, keep_reg, keep_cell, lit, Fin.val_mk, cell0, cell5, cell9, Fin.val_zero, Option.getD_some] <;> rfl
  · intro r mem
    apply Fin.ext
    rw [out.1, RamLayoutStraight.eval_reg_eq]
    · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h | h <;> subst r <;> simp [loadOps, Op.destination]

private def offsetPick : Pick := ⟨true, 7, 9, 13, 10, 9⟩

private def payloadOps : List (Op bits) :=
  [.add 13 11 13, .read 5 13, .add 13 13 8, .read 6 13, .add 13 13 8, .read 10 13,
    .add 4 2 2, .add 4 4 4, .add 4 4 7]

private def payloadPhase : Phase M := RamLayoutStraight.phase payloadOps

private def maskPicks : List Pick :=
  [⟨true, 7, 12, 4, 12, 4⟩, ⟨true, 7, 12, 5, 12, 5⟩,
    ⟨true, 7, 12, 6, 12, 6⟩, ⟨true, 7, 12, 10, 12, 10⟩]

private structure Ready (w : Words) (s : State M) : Prop where
  parent : (reg s 4).val = w.parent
  kind : (reg s 5).val = w.kind
  lo : (reg s 6).val = w.lo
  hi : (reg s 10).val = w.hi

private def cursorRegs : List (Fin 15) := [0, 1, 11, 14]

private theorem kept_step {s t : State M} (regEq : t.regs = s.regs) (r : Fin 15) :
    reg t r = reg s r := by
  exact MicroTableBuild.linked_register_eq regEq r

private theorem offset_val (v : Nat) :
    ((if v = 2 then (6 : Fin 16) else 2) : Fin 16).val = if v = 2 then 6 else 2 := by
  by_cases isTwo : v = 2 <;> simp only [isTwo, ite_true, ite_false] <;> rfl

set_option linter.unusedSimpArgs false in
private theorem run_payload (input : Input M) (s : State M)
    (raw : Block bits 18) (source : Nat) (fit : (reg s 11).val + 18 ≤ workCap)
    (data : ∀ j : Fin 18, atCell s.data ((reg s 11).val + j.val) (raw j).val)
    (p : (reg s 2).val = (raw 0).val) (pick : (reg s 7).val = source)
    (offset : (reg s 13).val = if source = 2 then 6 else 2)
    (one : (reg s 8).val = 1)
    (bound : 4 * (raw 0).val + source < 2 ^ bits) :
    ∃ t, run (payloadPhase (hi := hi) (hw := hw)).code input 10 (Phase.initial s) = some ⟨t, 10⟩ ∧
      (let w := fromWords raw (if source = 0 then 1 else source)
       (reg t 4).val = 4 * (raw 0).val + source ∧
       (reg t 5).val = w.kind ∧ (reg t 6).val = w.lo ∧ (reg t 10).val = w.hi) ∧
      (∀ r, r ∈ (7 :: 12 :: cursorRegs) → reg t r = reg s r) ∧ t.data = s.data := by
  let I := image s
  let j : Fin 16 := if source = 2 then 6 else 2
  have pos : (reg s 13).val = j.val := offset.trans (offset_val source).symm
  have hfit : I.reg 11 + 18 ≤ workCap := fit
  have fitj : j.val ≤ 6 := by rw [show j.val = _ from offset_val source]; split <;> omega
  have pa : I.reg 2 = (raw 0).val := p
  have se : I.reg 7 = source := pick
  have jo : I.reg 13 = j.val := pos
  have on : I.reg 8 = 1 := one
  have c0 : I.cell (I.reg 11 + j.val) = some (raw ⟨j.val, by omega⟩).val := data ⟨j.val, by omega⟩
  have c1 : I.cell (I.reg 11 + j.val + 1) = some (raw ⟨j.val + 1, by omega⟩).val := by
    dsimp only [I, image]
    simpa only [Nat.add_assoc, atCell] using data ⟨j.val + 1, by omega⟩
  have c2 : I.cell (I.reg 11 + j.val + 1 + 1) = some (raw ⟨j.val + 2, by omega⟩).val := by
    dsimp only [I, image]
    simpa only [Nat.add_assoc, atCell] using data ⟨j.val + 2, by omega⟩
  have safe : Fits workCap (payloadOps (bits := bits)) I := by
    simp (disch := decide) only [payloadOps, Fits, Op.fits, Op.eval, val_reg, keep_reg, keep_cell,
      pa, se, jo, on, c0, c1, c2, Option.isSome_some, Option.getD_some, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s payloadOps
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ?_, ?_, same_words out.2⟩
  · dsimp only
    have shape : (if (if source = 0 then 1 else source) = 2 then (6 : Fin 16) else 2) = j := by
      by_cases z : source = 0 <;> simp [j, z]
    have present : (if source = 0 then 1 else source) ≠ 0 := by
      by_cases z : source = 0 <;> simp [z]
    simp only [fromWords, ite_eq_right present, shape]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [out.1] <;>
      simp (disch := decide) only [eval, payloadOps, List.foldl_cons, List.foldl_nil, Op.eval,
        val_reg, keep_reg, keep_cell, pa, se, jo, on, c0, c1, c2, Option.getD_some]
    all_goals first | rfl | omega
  · intro r mem
    apply Fin.ext
    rw [out.1, RamLayoutStraight.eval_reg_eq]
    · rfl
    · simp only [cursorRegs, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h | h | h | h <;> subst r <;> simp [payloadOps, Op.destination]

private def storeOps (wide : 16 < 2 ^ bits) (cell : Cell) : List (Op bits) :=
  [.constant 13 (lit wide cell.offset (Nat.le_trans cell.offset_bound (by decide))),
    .add 13 14 13, .store 13 4, .constant 8 (lit wide 1 (by decide)),
    .add 13 13 8, .store 13 5, .add 13 13 8, .store 13 6, .add 13 13 8, .store 13 10]

private def storePhase (wide : 16 < 2 ^ bits) (cell : Cell) : Phase M :=
  RamLayoutStraight.phase (storeOps wide cell)

set_option linter.unusedSimpArgs false in
private theorem run_store (wide : 16 < 2 ^ bits) (input : Input M) {s : State M}
    (cell : Cell) (w : Words) (ready : Ready w s)
    (fit : (reg s 14).val + 16 ≤ workCap) :
    let addr := (reg s 14).val + cell.offset
    ∃ t, run (storePhase wide cell).code input 11 (Phase.initial s) = some ⟨t, 11⟩ ∧
      Written addr w t.data ∧
      (∀ r, r ∈ cursorRegs → reg t r = reg s r) ∧
      (∀ a, a < addr ∨ addr + 4 ≤ a → t.data[a]? = s.data[a]?) := by
  intro addr
  let I := image s
  have place : I.reg 14 + cell.offset = addr := rfl
  have fitA : addr + 4 ≤ workCap := by
    have := cell.offset_bound
    dsimp only [addr]; omega
  have p : I.reg 4 = w.parent := ready.parent
  have k : I.reg 5 = w.kind := ready.kind
  have l : I.reg 6 = w.lo := ready.lo
  have h : I.reg 10 = w.hi := ready.hi
  have safe : Fits workCap (storeOps wide cell) I := by
    simp (disch := decide) only [storeOps, Fits, Op.fits, Op.eval, val_reg, keep_reg,
      keep_cell, store_reg, lit, Fin.val_mk, place, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (storeOps wide cell)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  have cells (a : Nat) : (t.data[a]?).map Fin.val =
      ((((I.setCell addr w.parent).setCell (addr + 1) w.kind).setCell
        (addr + 2) w.lo).setCell (addr + 3) w.hi).cell a := by
    rw [out.2]
    simp (disch := decide) only [eval, storeOps, List.foldl_cons, List.foldl_nil, Op.eval,
      val_reg, keep_reg, store_reg, lit, Fin.val_mk, place, p, k, l, h]
    rfl
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change (t.data[addr]?).map Fin.val = _
    rw [cells]; simp (disch := omega) [Image.setCell]
  · change (t.data[addr+1]?).map Fin.val = _
    rw [cells]; simp (disch := omega) [Image.setCell]
  · change (t.data[addr+2]?).map Fin.val = _
    rw [cells]; simp (disch := omega) [Image.setCell]
  · change (t.data[addr+3]?).map Fin.val = _
    rw [cells]; simp (disch := omega) [Image.setCell]
  · intro r mem
    apply Fin.ext
    rw [out.1, RamLayoutStraight.eval_reg_eq]
    · rfl
    · simp only [cursorRegs, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h | h <;> subst r <;> simp [storeOps, Op.destination]
  · intro a outside
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ e => Fin.ext e)
    rw [cells]
    have n0 : a ≠ addr := by omega
    have n1 : a ≠ addr + 1 := by omega
    have n2 : a ≠ addr + 2 := by omega
    have n3 : a ≠ addr + 3 := by omega
    simp only [Image.setCell, n0, n1, n2, n3, ite_false]
    rfl

private def pickPhase (xs : List Pick) : Phase M :=
  pipelinePhase (xs.map Pick.phase)

private theorem run_linked_picks (input : Input M) {s t : State M} {xs : List Pick}
    {work : Nat} (exec : PhasesRun input (xs.map (Pick.phase (hi := hi) (hw := hw))) s t work) :
    ∃ u, run (pickPhase (hi := hi) (hw := hw) xs).code input work (Phase.initial s) =
        some ⟨u, work⟩ ∧ u.regs = t.regs ∧ u.data = t.data := by
  obtain ⟨u, _, regs, data, runs, _, _⟩ := run_pipeline exec
  exact ⟨u, by simpa only [pickPhase, pipelinePhase_code] using runs, regs, data⟩

private theorem run_mask (input : Input M) (s : State M)
    (raw : Block bits 18) (source : Nat)
    (sel : (reg s 7).val = source) (zero : (reg s 12).val = 0)
    (p : (reg s 4).val = 4 * (raw 0).val + source)
    (letWords : let w := fromWords raw (if source = 0 then 1 else source)
      (reg s 5).val = w.kind ∧ (reg s 6).val = w.lo ∧ (reg s 10).val = w.hi) :
    ∃ t work, work ≤ 21 ∧
      run (pickPhase (hi := hi) (hw := hw) maskPicks).code input work (Phase.initial s) =
        some ⟨t, work⟩ ∧ Ready (fromWords raw source) t ∧
      (∀ r, r ∈ cursorRegs → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨a, work, cost, exec, regs, data⟩ := RamEndpointSelect.run_picks input s maskPicks
  obtain ⟨t, ran, regsT, dataT⟩ := run_linked_picks input exec
  refine ⟨t, work, cost, ran, ⟨?_, ?_, ?_, ?_⟩, ?_, dataT.trans data⟩
  · rw [kept_step regsT, regs 4]
    by_cases h : source = 0
    · simp [maskPicks, Pick.eval, sel, zero, h, fromWords, zeroWords]
    · simp [maskPicks, Pick.eval, sel, zero, h, p, fromWords]
  · rw [kept_step regsT, regs 5]
    by_cases h : source = 0
    · simp [maskPicks, Pick.eval, sel, zero, h, fromWords, zeroWords]
    · simp [maskPicks, Pick.eval, sel, zero, h] at letWords ⊢
      exact letWords.1
  · rw [kept_step regsT, regs 6]
    by_cases h : source = 0
    · simp [maskPicks, Pick.eval, sel, zero, h, fromWords, zeroWords]
    · simp [maskPicks, Pick.eval, sel, zero, h] at letWords ⊢
      exact letWords.2.1
  · rw [kept_step regsT, regs 10]
    by_cases h : source = 0
    · simp [maskPicks, Pick.eval, sel, zero, h, fromWords, zeroWords]
    · simp [maskPicks, Pick.eval, sel, zero, h] at letWords ⊢
      exact letWords.2.2
  · intro r mem
    apply Fin.ext
    rw [kept_step regsT, regs r]
    simp only [cursorRegs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h | h | h <;> subst r <;> rfl

def entryPhase (wide : 16 < 2 ^ bits) (cell : Cell) : Phase M :=
  pipelinePhase [loadPhase wide, pickPhase (selectorPicks cell), offsetPick.phase,
    payloadPhase, pickPhase maskPicks, storePhase wide cell]

/-- Load the parent and slot words, pick the contributing interval,
compute the dense parent ID, and write the four output words. The
input and output pointers and the scan's counters are preserved. -/
theorem run_entry (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (raw : Block bits 18) (cell : Cell) (sourceFit : (reg s 11).val + 18 ≤ workCap)
    (destFit : (reg s 14).val + 16 ≤ workCap)
    (source : ∀ j : Fin 18, atCell s.data ((reg s 11).val + j.val) (raw j).val)
    (idFit : 4 * (raw 0).val + 2 < 2 ^ bits) :
    let addr := (reg s 14).val + cell.offset
    ∃ t work, work ≤ 76 ∧
      run (entryPhase wide cell).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Written addr (fromWords raw (rowSource raw cell)) t.data ∧
      (∀ r, r ∈ ([0, 1, 11, 14] : List (Fin 15)) → reg t r = reg s r) ∧
      (∀ a, a < addr ∨ addr + 4 ≤ a → t.data[a]? = s.data[a]?) := by
  intro addr
  let k := rowSource raw cell
  obtain ⟨a, rA, loaded, keepA, dataA⟩ := run_load wide input s raw sourceFit source
  obtain ⟨b, wb, costB, picksB, chosen, keepB, dataB⟩ :=
    run_selector input a cell loaded.one loaded.two loaded.zero
  obtain ⟨u, rU, regU, dataU⟩ := run_linked_picks input picksB
  have selected : (reg u 7).val = k := by
    rw [kept_step regU, chosen, loaded.parent, loaded.leftSlot, loaded.rightSlot]
    rfl
  have toA (r : Fin 15) (ne : r ≠ 7) : reg u r = reg a r :=
    (kept_step regU r).trans (keepB r ne)
  obtain ⟨v, wv, costV, rV, off, dataV, keepV⟩ :=
    RamEndpointSelect.run_equal input u 7 9 13 10 9
  have rv : run (offsetPick.phase (hi := hi) (hw := hw)).code input wv (Phase.initial u) =
      some ⟨v, wv⟩ := rV
  have offV : (reg v 13).val = if k = 2 then 6 else 2 := by
    rw [off, selected, toA 9 (by decide), loaded.two]
    by_cases eq : k = 2
    · rw [ite_eq_left eq, ite_eq_left eq, toA 10 (by decide), loaded.six]
    · rw [ite_eq_right eq, ite_eq_right eq, toA 9 (by decide), loaded.two]
  have vCursor (r : Fin 15) (mem : r ∈ cursorRegs) : reg v r = reg s r := by
    have ne13 : r ≠ 13 := by rintro rfl; exact (by decide : 13 ∉ cursorRegs) mem
    have ne7 : r ≠ 7 := by rintro rfl; exact (by decide : 7 ∉ cursorRegs) mem
    exact (keepV r ne13).trans ((toA r ne7).trans (keepA r mem))
  have si : (reg v 11).val + 18 ≤ workCap := by
    rw [vCursor 11 (by decide)]
    exact sourceFit
  have srcV : ∀ j : Fin 18, atCell v.data ((reg v 11).val + j.val) (raw j).val := by
    intro j
    rw [dataV, dataU, dataB, dataA, vCursor 11 (by decide)]
    exact source j
  have bound : 4 * (raw 0).val + k < 2 ^ bits :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (rowSource_le raw cell) _) idFit
  obtain ⟨d, rD, values, keepD, dataD⟩ := run_payload input v raw k si srcV
    (by rw [keepV 2 (by decide), toA 2 (by decide), loaded.parent])
    (by rw [keepV 7 (by decide), selected]) offV
    (by rw [keepV 8 (by decide), toA 8 (by decide), loaded.one]) bound
  have kD : (reg d 7).val = k := by rw [keepD 7 (by decide), keepV 7 (by decide), selected]
  have zeroD : (reg d 12).val = 0 := by
    rw [keepD 12 (by decide), keepV 12 (by decide), toA 12 (by decide), loaded.zero]
  obtain ⟨m, wm, costM, rM, ready, keepM, dataM⟩ :=
    run_mask input d raw k kD zeroD values.1 ⟨values.2.1, values.2.2.1, values.2.2.2⟩
  have mCursor (r : Fin 15) (mem : r ∈ cursorRegs) : reg m r = reg s r :=
    (keepM r mem).trans ((keepD r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))).trans (vCursor r mem))
  have outFit : (reg m 14).val + 16 ≤ workCap := by
    rw [mCursor 14 (by decide)]
    exact destFit
  obtain ⟨f, rF, filled, keepF, frameF⟩ := run_store wide input cell _ ready outFit
  have exec : PhasesRun input [loadPhase wide, pickPhase (selectorPicks cell), offsetPick.phase,
      payloadPhase, pickPhase maskPicks, storePhase wide cell] s (Phase.initial f)
      (12 + (wb + (wv + (10 + (wm + (11 + 1)))))) :=
    .cons rA (.cons rU (.cons rv (.cons rD (.cons rM (.cons rF .nil)))))
  obtain ⟨t, _, finalRegs, finalData, ran, _, _⟩ := run_pipeline exec
  refine ⟨t, 12 + (wb + (wv + (10 + (wm + (11 + 1))))), by omega, ?_, ?_, ?_, ?_⟩
  · simpa only [entryPhase, pipelinePhase_code] using ran
  · rw [finalData, Phase.initial_data]
    rw [mCursor 14 (by decide)] at filled
    exact filled
  · intro r mem
    exact (kept_step finalRegs r).trans ((keepF r mem).trans (mCursor r mem))
  · intro j outside
    rw [finalData, Phase.initial_data, frameF, dataM, dataD, dataV, dataU, dataB, dataA]
    rw [mCursor 14 (by decide)]
    exact outside

theorem Written.keep {bits : Nat} {addr : Nat} {w : Words}
    {before after : Array (Word bits)} (entry : Written addr w before)
    (same : ∀ a, addr ≤ a → a < addr + 4 → after[a]? = before[a]?) :
    Written addr w after := by
  constructor <;> unfold atCell at * <;> first
    | rw [same addr (by omega) (by omega)]; exact entry.parent
    | rw [same (addr + 1) (by omega) (by omega)]; exact entry.kind
    | rw [same (addr + 2) (by omega) (by omega)]; exact entry.lo
    | rw [same (addr + 3) (by omega) (by omega)]; exact entry.hi

def rowCells : List Cell :=
  [.endpoint 0, .endpoint 1, .drop 0, .drop 1]

theorem Cell.mem_rowCells (c : Cell) : c ∈ rowCells := by
  cases c with
  | endpoint j =>
    rcases PaperB.ExitMap.Retention.fin2_cases j with rfl | rfl <;> simp [rowCells]
  | drop j =>
    rcases PaperB.ExitMap.Retention.fin2_cases j with rfl | rfl <;> simp [rowCells]

private theorem ordered_rowCells : rowCells.Pairwise (fun a b => a.offset + 4 ≤ b.offset) := by
  simp [rowCells, Cell.offset]

private theorem run_entries (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (raw : Block bits 18) (cells : List Cell)
    (ordered : cells.Pairwise (fun c d => c.offset + 4 ≤ d.offset))
    (before : (reg s 11).val + 18 ≤ (reg s 14).val)
    (fit : (reg s 14).val + 16 ≤ workCap)
    (src : ∀ j : Fin 18, atCell s.data ((reg s 11).val + j.val) (raw j).val)
    (idFit : 4 * (raw 0).val + 2 < 2 ^ bits) :
    ∃ t work, work ≤ 76 * cells.length + 1 ∧
      PhasesRun input (cells.map (entryPhase (hi := hi) (hw := hw) wide)) s t work ∧
      (∀ r, r ∈ cursorRegs → reg t r = reg s r) ∧
      (∀ cell ∈ cells, Written ((reg s 14).val + cell.offset)
        (fromWords raw (rowSource raw cell)) t.data) ∧
      (∀ a, (∀ cell ∈ cells,
        a < (reg s 14).val + cell.offset ∨ (reg s 14).val + cell.offset + 4 ≤ a) →
        t.data[a]? = s.data[a]?) := by
  induction cells generalizing s with
  | nil => exact ⟨Phase.initial s, 1, by decide, .nil, fun _ _ => rfl,
      fun _ no => False.elim (List.not_mem_nil no), fun _ _ => rfl⟩
  | cons c tail ih =>
    rw [List.pairwise_cons] at ordered
    obtain ⟨a, wa, waBound, ranA, wA, keepA, frameA⟩ :=
      run_entry wide input s raw c (by omega) fit src idFit
    have sA : (reg a 11).val = (reg s 11).val := congrArg Fin.val (keepA 11 (by decide))
    have oA : (reg a 14).val = (reg s 14).val := congrArg Fin.val (keepA 14 (by decide))
    have srcA : ∀ j : Fin 18, atCell a.data ((reg a 11).val + j.val) (raw j).val := by
      intro j
      have jLt := j.isLt
      unfold atCell
      rw [sA, frameA _ (Or.inl (by omega))]
      exact src j
    obtain ⟨t, wb, wbBound, ranB, keepB, wB, frameB⟩ :=
      ih a ordered.2 (by rw [sA, oA]; exact before) (by rw [oA]; exact fit) srcA
    refine ⟨t, wa + wb, by simp only [List.length_cons]; omega, .cons ranA ranB,
      fun r h => (keepB r h).trans (keepA r h), ?_, ?_⟩
    · intro d mem
      rcases List.mem_cons.mp mem with h | h
      · subst d
        apply wA.keep
        intro j lo hi
        apply frameB
        intro other later
        have order := ordered.1 other later
        exact Or.inl (by omega)
      · rw [← oA]
        exact wB d h
    · intro j outside
      rw [frameB j (fun d h => by rw [oA]; exact outside d (List.mem_cons_of_mem _ h))]
      exact frameA j (outside c List.mem_cons_self)

def rowPhase (wide : 16 < 2 ^ bits) : Phase M :=
  pipelinePhase (rowCells.map (entryPhase (hi := hi) (hw := hw) wide))

/-- Emit the four occurrence entries of one packed pair row in the
same arena. Each output cell is written exactly once. -/
theorem run_row (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (raw : Block bits 18) (before : (reg s 11).val + 18 ≤ (reg s 14).val)
    (fit : (reg s 14).val + 16 ≤ workCap)
    (src : ∀ j : Fin 18, atCell s.data ((reg s 11).val + j.val) (raw j).val)
    (idFit : 4 * (raw 0).val + 2 < 2 ^ bits) :
    ∃ t work, work ≤ 305 ∧
      run (rowPhase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (∀ r, r ∈ ([0, 1, 11, 14] : List (Fin 15)) → reg t r = reg s r) ∧
      (∀ cell : Cell, Written ((reg s 14).val + cell.offset)
        (fromWords raw (rowSource raw cell)) t.data) ∧
      (∀ a, a < (reg s 14).val ∨ (reg s 14).val + 16 ≤ a → t.data[a]? = s.data[a]?) := by
  obtain ⟨a, count, cost, exec, kept, writes, frame⟩ :=
    run_entries wide input s raw rowCells ordered_rowCells before fit src idFit
  obtain ⟨t, _, regs, data, runs, _, _⟩ := run_pipeline exec
  refine ⟨t, count, cost, ?_, ?_, ?_, ?_⟩
  · simpa only [rowPhase, pipelinePhase_code] using runs
  · intro r mem
    exact (kept_step regs r).trans (kept r mem)
  · intro cell
    rw [data]
    exact writes cell cell.mem_rowCells
  · intro j outside
    rw [data]
    apply frame
    intro cell _
    have h := cell.offset_bound
    rcases outside with h' | h' <;> omega

end PaperB.StaticLookup.Occurrence
