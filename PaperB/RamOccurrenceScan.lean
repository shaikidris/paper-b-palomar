module

public import PaperB.RamOccurrenceWrite

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

namespace PaperB.StaticLookup.Occurrence.Scan

open PaperB.ExitMap.Retention (Block TagsFit)
open PaperB.StoredPacking (readStoredBlockAt readStoredAt storedCodec stored_offset_no_wrap)
open PaperB.ExitMap.JumpMapRoute.StoredExit (Region recordAt DecodedOccupied)
open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open PaperB.RamForestProgram.Sweep (step_branchLt_true step_branchLt_false mapHaltToGoto linked_return_of_halt_map)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Source records are followed by one artificial root and four
occurrence entries per row, all in the same RAM arena. -/
structure Banks (n cap : Nat) where
  records : Nat
  output : Nat
  separated : records + 18 * n ≤ output
  fits : output + 4 + 16 * n ≤ cap

def Banks.row {n cap : Nat} (B : Banks n cap) (i : Nat) : Nat :=
  B.output + 4 + 16 * i

def Sources {n : Nat} (B : Banks n workCap) (raw : Fin n → Block bits 18)
    (data : Array (Word bits)) : Prop :=
  ∀ (i : Fin n) (j : Fin 18), atCell data (B.records + 18 * i.val + j.val) (raw i j).val

structure Cursor {n : Nat} (B : Banks n workCap) (i : Nat) (s : State M) : Prop where
  index : (reg s 0).val = i
  count : (reg s 1).val = n
  source : (reg s 11).val = B.records + 18 * i
  dest : (reg s 14).val = B.row i

private def advanceOps (wide : 18 < 2 ^ bits) : List (Op bits) :=
  [.constant 13 ⟨1, Nat.lt_trans (show 1 < 18 from by decide) wide⟩, .add 0 0 13,
    .constant 13 ⟨18, wide⟩, .add 11 11 13,
    .constant 13 ⟨16, Nat.lt_trans (show 16 < 18 from by decide) wide⟩, .add 14 14 13]

private def advancePhase (wide : 18 < 2 ^ bits) : Phase M :=
  RamLayoutStraight.phase (advanceOps wide)

set_option linter.unusedSimpArgs false in
private theorem run_advance (wide : 18 < 2 ^ bits) (input : Input M) {s : State M}
    {n i : Nat} {B : Banks n workCap} (cursor : Cursor B i s) (inside : i < n)
    (endWord : B.row n < 2 ^ bits) :
    ∃ t, run (advancePhase wide).code input 7 (Phase.initial s) = some ⟨t, 7⟩ ∧
      Cursor B (i + 1) t ∧ t.data = s.data := by
  let I : Image := ⟨fun j => (reg s j).val, fun a => (s.data[a]?).map Fin.val⟩
  have index : I.reg 0 = i := cursor.index
  have count : I.reg 1 = n := cursor.count
  have src : I.reg 11 = B.records + 18 * i := cursor.source
  have dst : I.reg 14 = B.row i := cursor.dest
  have room := B.separated
  have safe : Fits workCap (advanceOps wide) I := by
    simp [advanceOps, Fits, Op.fits, Op.eval, Image.setReg, index, src, dst]
    unfold Banks.row at *
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (advanceOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [out.1]; simp [eval, advanceOps, Op.eval, Image.setReg, index]
  · rw [out.1]; exact count
  · rw [out.1]; simp [eval, advanceOps, Op.eval, Image.setReg, src]; omega
  · rw [out.1]; simp [eval, advanceOps, Op.eval, Image.setReg, dst, Banks.row]; omega
  · apply Array.ext_getElem?
    intro a
    exact Option.map_injective (f := (Fin.val : Word bits → Nat))
      (fun _ _ e => Fin.ext e) (out.2 a)

private def worker (wide : 18 < 2 ^ bits) : Phase M :=
  (rowPhase (by omega)).link (advancePhase wide)

private theorem run_worker (wide : 18 < 2 ^ bits) (input : Input M) {s : State M}
    {n i : Nat} {B : Banks n workCap} (cursor : Cursor B i s) (inside : i < n)
    (endWord : B.row n < 2 ^ bits)
    (raw : Fin n → Block bits 18) (src : Sources B raw s.data)
    (parentFit : 4 * (raw ⟨i, inside⟩ 0).val + 2 < 2 ^ bits) :
    ∃ t work, work ≤ 312 ∧ run (worker wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Cursor B (i+1) t ∧
      (∀ cell, Written (B.row i + cell.offset)
        (fromWords (raw ⟨i, inside⟩) (rowSource (raw ⟨i, inside⟩) cell)) t.data) ∧
      (∀ j, j < B.row i ∨ B.row (i+1) ≤ j → t.data[j]? = s.data[j]?) := by
  have sep := B.separated
  have fit := B.fits
  have before : (reg s 11).val + 18 ≤ (reg s 14).val := by
    rw [cursor.source, cursor.dest]; unfold Banks.row; omega
  have dstFit : (reg s 14).val + 16 ≤ workCap := by
    rw [cursor.dest]; unfold Banks.row; omega
  obtain ⟨a, wa, bound, ran, regs, filled, frame⟩ :=
    run_row (by omega) input s (raw ⟨i, inside⟩) before dstFit
      (fun j => by rw [cursor.source]; exact src ⟨i, inside⟩ j) parentFit
  have next : Cursor B i a := by
    constructor
    · rw [regs 0 (by decide), cursor.index]
    · rw [regs 1 (by decide), cursor.count]
    · rw [regs 11 (by decide), cursor.source]
    · rw [regs 14 (by decide), cursor.dest]
  obtain ⟨b, advance, atNext, same⟩ := run_advance wide input next inside endWord
  obtain ⟨t, _, tReg, tMem, exec, _, _⟩ :=
    run_linked_pair (rowPhase (by omega)) (advancePhase wide).code
      (Nat.zero_lt_of_lt (advancePhase (hi := hi) (hw := hw) wide).haltFits) ran advance
  have tr (r : Fin 15) := MicroTableBuild.linked_register_eq tReg r
  refine ⟨t, wa + 7, by omega, exec, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [tr, atNext.index]
  · rw [tr, atNext.count]
  · rw [tr, atNext.source]
  · rw [tr, atNext.dest]
  · intro c
    rw [tMem, same, ← cursor.dest]
    exact filled c
  · intro j outside
    rw [tMem, same]
    apply frame
    rw [cursor.dest]
    dsimp only [Banks.row] at *
    omega

private def endPC (wide : 18 < 2 ^ bits) : Nat :=
  1 + (worker (hi := hi) (hw := hw) wide).code.size

private def front (wide : 18 < 2 ^ bits) : Program M :=
  #[.branchLt 0 1 1 (endPC (hi := hi) (hw := hw) wide)] ++
    (worker (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 1 0)

def loopCode (wide : 18 < 2 ^ bits) : Program M :=
  front wide ++ #[.halt]

private theorem frontSize (wide : 18 < 2 ^ bits) :
    (front (hi := hi) (hw := hw) wide).size = endPC (hi := hi) (hw := hw) wide := by
  simp [front, endPC]

private theorem loopSize (wide : 18 < 2 ^ bits) :
    (loopCode (hi := hi) (hw := hw) wide).size = endPC (hi := hi) (hw := hw) wide + 1 := by
  rw [loopCode, Array.size_append, frontSize]; rfl

private theorem fetchGuard (wide : 18 < 2 ^ bits) :
    (loopCode (hi := hi) (hw := hw) wide)[0]? =
      some (.branchLt 0 1 1 (endPC (hi := hi) (hw := hw) wide)) := by
  unfold loopCode front
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by change 0 < 1; decide)]
  rfl

private theorem fetchHalt (wide : 18 < 2 ^ bits) :
    (loopCode (hi := hi) (hw := hw) wide)[endPC (hi := hi) (hw := hw) wide]? = some .halt := by
  unfold loopCode
  rw [Array.getElem?_append_right (by rw [frontSize]; omega), frontSize, Nat.sub_self]
  rfl

private theorem fetchWorker (wide : 18 < 2 ^ bits) (j : Nat) (op : Instr bits 15)
    (h : (worker (hi := hi) (hw := hw) wide).code[j]? = some op) :
    (loopCode (hi := hi) (hw := hw) wide)[1 + j]? = some (mapHaltToGoto 1 0 op) := by
  have fit := (Array.getElem?_eq_some_iff.mp h).1
  unfold loopCode
  rw [Array.getElem?_append_left (by rw [frontSize]; unfold endPC; omega)]
  unfold front
  rw [Array.getElem?_append_right (by change 1 ≤ 1+j; omega)]
  change ((worker (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 1 0))[1+j-1]? = _
  rw [Nat.add_sub_cancel_left, Array.getElem?_map, h]
  rfl

private def loopPhase (wide : 18 < 2 ^ bits) : Phase M :=
  Phase.ofLast (loopCode wide) (endPC (hi := hi) (hw := hw) wide) (loopSize wide)
    (fetchHalt wide) (by
      have take : (front (hi := hi) (hw := hw) wide).toList.length =
          endPC (hi := hi) (hw := hw) wide := by rw [Array.length_toList, frontSize]
      change ((front (hi := hi) (hw := hw) wide ++ #[Instr.halt]).toList.take _).all _ = true
      rw [Array.toList_append, ← take, List.take_left]
      unfold front
      rw [Array.toList_append, List.all_append]
      change (true && _) = true
      rw [Bool.true_and]
      apply List.all_eq_true.mpr
      intro op mem
      rw [Array.toList_map] at mem
      obtain ⟨raw, _, rfl⟩ := List.mem_map.mp mem
      cases raw <;> rfl)

private def PackedRow {n : Nat} (B : Banks n workCap) (raw : Fin n → Block bits 18)
    (i : Fin n) (data : Array (Word bits)) : Prop :=
  ∀ c : Cell, Written (B.row i.val + c.offset)
    (fromWords (raw i) (rowSource (raw i) c)) data

private theorem run_loop (wide : 18 < 2 ^ bits) (input : Input M) {n : Nat}
    (B : Banks n workCap) (raw : Fin n → Block bits 18) (endWord : B.row n < 2 ^ bits)
    (idFit : ∀ i, 4 * (raw i 0).val + 2 < 2 ^ bits)
    (remaining : Nat) {i : Nat} {s : State M} (counted : i + remaining = n)
    (pc : s.pc = 0) (cursor : Cursor B i s) (src : Sources B raw s.data)
    (doneRows : ∀ j : Fin n, j.val < i → PackedRow B raw j s.data) :
    ∃ t work, work ≤ 313 * remaining + 2 ∧
      run (loopCode wide) input work s = some ⟨t, work⟩ ∧
      (∀ j, PackedRow B raw j t.data) ∧
      (∀ j, j < B.row i ∨ B.row n ≤ j → t.data[j]? = s.data[j]?) := by
  induction remaining generalizing i s with
  | zero =>
    have done : i = n := by omega
    obtain ⟨t, guard, last, _, same⟩ := step_branchLt_false (input := input) (code := loopCode wide)
      (s := s) (x := 0) (y := 1) (yesPC := 1) (noPC := endPC (hi := hi) (hw := hw) wide)
      (by rw [pc]; exact fetchGuard wide) (by rw [cursor.index, cursor.count, done]; exact Nat.le_refl _)
      (by rw [loopSize]; omega)
    have halt := step_halt_at (input := input) (s := t) (by rw [last]; exact fetchHalt wide)
    refine ⟨t, 2, by omega, (Steps.cons guard (.zero t)).halts halt, ?_, fun j _ => by rw [same]⟩
    intro j
    rw [same]
    exact doneRows j (by have := j.isLt; omega)
  | succ rem ih =>
    have inside : i < n := by omega
    obtain ⟨a, guard, next, keep, mem⟩ := step_branchLt_true (input := input) (code := loopCode wide)
      (s := s) (x := 0) (y := 1) (yesPC := 1) (noPC := endPC (hi := hi) (hw := hw) wide)
      (by rw [pc]; exact fetchGuard wide) (by rw [cursor.index, cursor.count]; exact inside)
      (by rw [loopSize]; unfold endPC; have := (worker (hi := hi) (hw := hw) wide).haltFits; omega)
    have nextCursor : Cursor B i a := by
      constructor
      · rw [keep, cursor.index]
      · rw [keep, cursor.count]
      · rw [keep, cursor.source]
      · rw [keep, cursor.dest]
    obtain ⟨b, wb, costB, ranB, cb, rows, frameB⟩ :=
      run_worker wide input nextCursor inside endWord raw (by rw [mem]; exact src) (idFit ⟨i, inside⟩)
    let b0 : State M := {b with pc := 0}
    have linked : Steps (loopCode wide) input wb (relocateStatePC 1 (Phase.initial a)) b0 :=
      linked_return_of_halt_map ranB (fetchWorker wide) (by rw [loopSize]; omega)
    have atStart : relocateStatePC 1 (Phase.initial a) = a := by
      change {a with pc := 1} = a
      rw [← next]
    rw [atStart] at linked
    have original : Sources B raw b0.data := by
      intro j k
      have sep := B.separated
      have jLt := j.isLt
      have kLt := k.isLt
      unfold atCell
      rw [show b0.data = b.data from rfl, frameB _ (Or.inl (by unfold Banks.row; omega)), mem]
      exact src j k
    have past (j : Fin n) (before : j.val < i + 1) : PackedRow B raw j b0.data := by
      by_cases thisRow : j.val = i
      · have eq : j = ⟨i, inside⟩ := Fin.ext thisRow
        subst j
        exact rows
      · intro cell
        have bound := cell.offset_bound
        apply (doneRows j (by omega) cell).keep
        intro addr lo hi
        rw [show b0.data = b.data from rfl, frameB _ (Or.inl (by unfold Banks.row at *; omega)), mem]
    obtain ⟨t, wc, costC, ranC, filled, frameC⟩ :=
      ih (i := i+1) (s := b0) (by omega) rfl ⟨cb.index, cb.count, cb.source, cb.dest⟩ original past
    refine ⟨t, 1 + wb + wc, by omega, ((Steps.cons guard (.zero _)).append linked).thenRun ranC,
      filled, ?_⟩
    intro j outside
    have nextFrame : j < B.row (i + 1) ∨ B.row n ≤ j := by
      dsimp only [Banks.row] at *; omega
    have currentFrame : j < B.row i ∨ B.row (i + 1) ≤ j := by
      dsimp only [Banks.row] at *; omega
    rw [frameC j nextFrame, show b0.data = b.data from rfl, frameB j currentFrame, mem]

private def rootOps (wide : 18 < 2 ^ bits) : List (Op bits) :=
  [.constant 0 0, .copy 13 14, .constant 12 ⟨1, Nat.lt_trans (by decide : 1 < 18) wide⟩,
    .store 13 0, .add 13 13 12, .store 13 0, .add 13 13 12, .store 13 0,
    .add 13 13 12, .store 13 0, .add 14 13 12]

private def rootPhase (wide : 18 < 2 ^ bits) : Phase M :=
  RamLayoutStraight.phase (rootOps wide)

private theorem storeReg (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

set_option linter.unusedSimpArgs false in
private theorem run_root (wide : 18 < 2 ^ bits) (input : Input M) (s : State M)
    {n : Nat} (B : Banks n workCap) (count : (reg s 1).val = n)
    (records : (reg s 11).val = B.records) (dest : (reg s 14).val = B.output)
    (endWord : B.row n < 2 ^ bits) :
    ∃ t, run (rootPhase wide).code input 12 (Phase.initial s) = some ⟨t, 12⟩ ∧
      Cursor B 0 t ∧ Written B.output zeroWords t.data ∧
      (∀ j, j < B.output ∨ B.output + 4 ≤ j → t.data[j]? = s.data[j]?) := by
  let I : Image := ⟨fun j => (reg s j).val, fun a => (s.data[a]?).map Fin.val⟩
  have fit := B.fits
  have outReg : I.reg 14 = B.output := dest
  have safe : Fits workCap (rootOps wide) I := by
    simp [rootOps, Fits, Op.fits, Op.eval, storeReg, Image.setReg, outReg]
    unfold Banks.row at endWord
    omega
  obtain ⟨t, _, ran, _, _, rep⟩ := RamLayoutStraight.run_phase input s (rootOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  have cells (a : Nat) : (t.data[a]?).map Fin.val =
      ((((I.setCell B.output 0).setCell (B.output+1) 0).setCell
        (B.output+2) 0).setCell (B.output+3) 0).cell a := by
    rw [rep.2]
    simp [eval, rootOps, Op.eval, storeReg, Image.setReg, outReg,
      show B.output + 1 + 1 = B.output + 2 by omega,
      show B.output + 2 + 1 = B.output + 3 by omega]
    simp [Image.setCell]
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [rep.1]; rfl
  · rw [rep.1]; exact count
  · rw [rep.1]; exact records
  · rw [rep.1]
    simp [eval, rootOps, Op.eval, storeReg, Image.setReg, outReg, Banks.row]
  · unfold atCell; rw [cells]; simp (disch := omega) [Image.setCell, zeroWords]
  · unfold atCell; rw [cells]; simp (disch := omega) [Image.setCell, zeroWords]
  · unfold atCell; rw [cells]; simp (disch := omega) [Image.setCell, zeroWords]
  · unfold atCell; rw [cells]; simp (disch := omega) [Image.setCell, zeroWords]
  · intro j outside
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ e => Fin.ext e)
    rw [cells]
    have a : j ≠ B.output := by omega
    have b : j ≠ B.output + 1 := by omega
    have c : j ≠ B.output + 2 := by omega
    have d : j ≠ B.output + 3 := by omega
    simp only [Image.setCell, a, b, c, d, ite_false]
    rfl

def buildPhase (wide : 18 < 2 ^ bits) : Phase M :=
  (rootPhase wide).link (loopPhase wide)

/-- Scan the actual exit bank once in row order. This trace includes
initialization, the guard and all three cursor advances per row,
the four occurrence-entry writes, and termination. -/
theorem run_build (wide : 18 < 2 ^ bits) (input : Input M) (s : State M)
    {n : Nat} (B : Banks n workCap) (raw : Fin n → Block bits 18)
    (count : (reg s 1).val = n) (records : (reg s 11).val = B.records)
    (dest : (reg s 14).val = B.output) (endWord : B.row n < 2 ^ bits)
    (src : Sources B raw s.data)
    (idFit : ∀ i, 4 * (raw i 0).val + 2 < 2 ^ bits) :
    ∃ t work states, work ≤ 313 * n + 14 ∧
      run (buildPhase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      Written B.output zeroWords t.data ∧
      (∀ j, PackedRow B raw j t.data) ∧
      (∀ j, j < B.output ∨ B.row n ≤ j → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, root, cursor, wRoot, frameA⟩ := run_root wide input s B count records dest endWord
  have srcA : Sources B raw (Phase.initial a).data := by
    intro i j
    have sep := B.separated
    have iLt := i.isLt
    have jLt := j.isLt
    unfold atCell
    rw [Phase.initial_data, frameA _ (Or.inl (by omega))]
    exact src i j
  obtain ⟨b, wb, cb, runB, filled, frameB⟩ :=
    run_loop wide input B raw endWord idFit n (i := 0) (s := Phase.initial a)
      (by omega) rfl ⟨cursor.index, cursor.count, cursor.source, cursor.dest⟩ srcA (fun j h => (Nat.not_lt_zero j.val h).elim)
  obtain ⟨t, states, _, final, ran, trace, peak⟩ :=
    run_linked_pair (rootPhase wide) (loopPhase wide).code
      (Nat.zero_lt_of_lt (loopPhase (hi := hi) (hw := hw) wide).haltFits) root runB
  refine ⟨t, 12 + wb, states, by omega, ran, trace, peak, ?_, ?_, ?_⟩
  · rw [final]
    apply wRoot.keep
    intro addr lo hi
    exact frameB addr (Or.inl (by unfold Banks.row; omega))
  · rw [final]
    exact filled
  · intro j outside
    have fA : j < B.output ∨ B.output + 4 ≤ j := by
      dsimp only [Banks.row] at *; omega
    have fB : j < B.row 0 ∨ B.row n ≤ j := by
      dsimp only [Banks.row] at *; omega
    rw [final, frameB j fB, Phase.initial_data, frameA j fA]

/-- A four-word block at each dense site ID, with the parent ID and
interval corresponding to the verified occurrence tree. -/
def PackedTree {n : Nat} (F : Forest n) (base : Nat) (data : Array (Word bits)) : Prop :=
  ∀ v : Site n, ∃ w, Written (base + 4 * v.id.val) w data ∧
    (w.parent, w.interval) = ((F.entering v).1.id.val, (F.entering v).2)

private theorem siteAddr {n cap : Nat} (B : Banks n cap) (i : Fin n) (c : Cell) :
    B.output + 4 * (c.site i).id.val = B.row i.val + c.offset := by
  cases c <;> simp only [Cell.site, Site.id, Cell.offset, Banks.row] <;> omega

/-- Run the occurrence pass directly on a relocated, verified exit
record bank. The correspondence for its physical parent-map rows
supplies all the source blocks and word bounds. -/
theorem run_from_decoded (wide : 18 < 2 ^ bits) (input : Input M) (s : State M)
    {J : JumpForest} {ref : Nat → PaperB.ExitMap.CheckedFold.Stored} {live : Nat → Prop}
    (R : Region bits s.data.size) (tags : TagsFit bits)
    (ok : DecodedOccupied s.data R J ref tags live)
    (all : ∀ j, j < J.size → live j)
    (F : Forest J.size)
    (parent : ∀ i : Fin J.size,
      F.parent i = realParent (recordAt s.data R tags i.val).parent)
    (maps : ∀ i : Fin J.size, F.maps i = (recordAt s.data R tags i.val).parentMap)
    (B : Banks J.size workCap) (base : B.records = R.base.val)
    (count : (reg s 1).val = J.size) (records : (reg s 11).val = B.records)
    (dest : (reg s 14).val = B.output) (endWord : B.row J.size < 2 ^ bits) :
    ∃ t work states, work ≤ 313 * J.size + 14 ∧
      run (buildPhase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ PackedTree F B.output t.data ∧
      (∀ j, j < B.output ∨ B.row J.size ≤ j → t.data[j]? = s.data[j]?) := by
  let bounded (i : Fin J.size) : Fin R.slots := ⟨i.val, Nat.lt_of_lt_of_le i.isLt ok.size_le⟩
  let raw (i : Fin J.size) : Block bits 18 :=
    readStoredBlockAt s.data R.base i.val (R.recordAddr (bounded i)) (R.recordMem (bounded i))
  have decoded (i : Fin J.size) :
      (storedCodec tags).decode (raw i) = recordAt s.data R tags i.val := by
    rw [recordAt, dite_eq_left (bounded i).isLt]
    rfl
  have rawParent (i : Fin J.size) : (raw i 0).val = (recordAt s.data R tags i.val).parent :=
    ((slot_words tags (raw i)).1).symm.trans (congrArg _ (decoded i))
  have parentSize (i : Fin J.size) : (raw i 0).val < J.size := by
    rw [rawParent i, DecodedRows.parent_exact ok all i]
    exact ok.valid.parentOf_lt_size i.isLt
  have src : Sources B raw s.data := by
    intro i j
    have bound := R.recordMem (bounded i)
    change R.base.val + 18 * i.val + 18 ≤ s.data.size at bound
    have fit : R.base.val + 18 * i.val + j.val < s.data.size := by have := j.isLt; omega
    unfold atCell
    rw [base, Array.getElem?_eq_getElem fit, Option.map_some]
    congr 1
    unfold raw readStoredBlockAt
    simp only [stored_offset_no_wrap]
  have idFit (i : Fin J.size) : 4 * (raw i 0).val + 2 < 2 ^ bits := by
    have := parentSize i
    unfold Banks.row at endWord
    omega
  obtain ⟨t, w, trace, bound, ran, checked, peak, root, rows, frame⟩ :=
    run_build wide input s B raw count records dest endWord src idFit
  refine ⟨t, w, trace, bound, ran, checked, peak, ?_, frame⟩
  have atSite (i : Fin J.size) (c : Cell) :
      ∃ w, Written (B.output + 4 * (c.site i).id.val) w t.data ∧
        (w.parent, w.interval) = ((F.entering (c.site i)).1.id.val, (F.entering (c.site i)).2) := by
    refine ⟨fromWords (raw i) (rowSource (raw i) c), ?_, ?_⟩
    · rw [siteAddr]
      exact rows i c
    · rw [fromWords_exact]
      exact enteringWords_exact F tags (raw i) (by rw [rawParent, parent]) (parentSize i)
        (by rw [decoded, maps]) c
  intro v
  cases v with
  | root => exact ⟨zeroWords, root, rfl⟩
  | endpoint i j => exact atSite i (.endpoint j)
  | drop i j => exact atSite i (.drop j)

open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract

/-- Read the occurrence tree from the physical exit-summary bank. The
existing exit builder and its reference model give the same decoded
parent and both coordinate maps on every occupied row. -/
theorem run_from_actual (wide : 18 < 2 ^ bits) (input : Input M) (s : State M)
    {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {p : ForestDictionary.Rows H} {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
    {r : OrderedReaderResult p order size_order rank large}
    {entryRank : Fin H.origVertexCount → Nat}
    {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
    {flat : H.IsFlat} {top : Nat}
    (A : ExitActualContract.ActualBuiltBank H p order size_order rank large r entryRank rankArc flat bits top)
    (R : Region bits s.data.size)
    (ok : DecodedOccupied s.data R A.bundle.F A.ref A.wFit.tags A.live)
    (B : Banks A.bundle.F.size workCap) (base : B.records = R.base.val)
    (count : (reg s 1).val = A.bundle.F.size) (records : (reg s 11).val = B.records)
    (dest : (reg s 14).val = B.output) (endWord : B.row A.bundle.F.size < 2 ^ bits) :
    ∃ t work states, work ≤ 313 * A.bundle.F.size + 14 ∧
      run (buildPhase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      PackedTree (ActualBuiltBank.occurrenceForest A) B.output t.data ∧
      (∀ j, j < B.output ∨ B.row A.bundle.F.size ≤ j → t.data[j]? = s.data[j]?) := by
  have same (i : Fin A.bundle.F.size) :
      recordAt s.data R A.wFit.tags i.val =
        recordAt A.bank.mem (actualBankRegion r.out.tables.next A.hLayout A.bank) A.wFit.tags i.val := by
    have live := A.all_live i.val i.isLt
    rw [ok.record_exact i.val live, A.decoded.record_exact i.val live]
  apply run_from_decoded wide input s R A.wFit.tags ok A.all_live (ActualBuiltBank.occurrenceForest A) _ _
    B base count records dest endWord
  · intro i
    rw [same i]
    rfl
  · intro i
    rw [same i]
    rfl

end PaperB.StaticLookup.Occurrence.Scan
