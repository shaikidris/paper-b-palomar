module

public import PaperB.RamBlockPack
public import PaperB.StaticUnitRangeMinimum

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamBlockMetadata

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open WordOps (add_no_wrap)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- At the loop head, register 1 is the start of the next block.
Take the smaller of the proposed end and the Euler length before
computing the last inclusive position. Registers 10–12 are carried
by the linked worker and point to the current output records. -/
private def header (wide : 1 < 2 ^ bits) : Program M :=
  #[.branchLt 1 13 1 50, .add 2 1 14, .branchLt 2 13 4 3,
    .mov 2 13, .imm 9 ⟨1, wide⟩, .sub 2 2 9]

def metadataCode (wide : 1 < 2 ^ bits) : Program M :=
  header (hi := hi) (hw := hw) wide ++
    (RamBlockPack.blockPhase (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 6 0) ++ #[.halt]

private theorem workerSize (wide : 1 < 2 ^ bits) :
    (RamBlockPack.blockPhase (hi := hi) (hw := hw) wide).code.size = 44 := by
  unfold RamBlockPack.blockPhase Phase.link join
  rw [Array.size_append, Array.size_set, Array.size_map]
  rfl

private theorem preHaltSize (wide : 1 < 2 ^ bits) :
    ((header (hi := hi) (hw := hw) wide) ++
      (RamBlockPack.blockPhase (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 6 0)).size = 50 := by
  simp only [Array.size_append, Array.size_map]
  rw [workerSize (hi := hi) (hw := hw) wide]
  rfl

private theorem metadataSize (wide : 1 < 2 ^ bits) :
    (metadataCode (hi := hi) (hw := hw) wide).size = 51 := by
  unfold metadataCode
  rw [Array.size_append, preHaltSize]
  rfl

private theorem fetchHeader (wide : 1 < 2 ^ bits) (j : Nat) (fit : j < 6) :
    (metadataCode (hi := hi) (hw := hw) wide)[j]? =
      (header (hi := hi) (hw := hw) wide)[j]? := by
  unfold metadataCode
  rw [Array.getElem?_append_left (by rw [preHaltSize]; omega), Array.getElem?_append_left fit]

/-- The Euler depths and their owner words, the four-word descriptors,
and the two minimum columns are disjoint within the shared arena. -/
structure Banks (length blocks capacity : Nat) where
  source : Nat
  descriptor : Nat
  depthMinimum : Nat
  positionMinimum : Nat
  ownerBefore : source + 2 * length ≤ descriptor
  descriptorBefore : descriptor + 4 * blocks ≤ depthMinimum
  depthBefore : depthMinimum + blocks ≤ positionMinimum
  positionFits : positionMinimum + blocks ≤ capacity

theorem Banks.atBlock {length blocks capacity : Nat} (B : Banks length blocks capacity) (k : Fin blocks) :
    RamBlockPack.Banks B.source length (B.descriptor + 4 * k.val) (B.depthMinimum + k.val)
      (B.positionMinimum + k.val) capacity := by
  have count := k.isLt
  exact ⟨by have := B.ownerBefore; omega, by have := B.descriptorBefore; omega,
    by have := B.depthBefore; omega, by have := B.positionFits; omega⟩

private theorem toBlock (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {lo length width : Nat} (pc : s.pc = 0) (start : (reg s 1).val = lo)
    (n : (reg s 13).val = length) (b : (reg s 14).val = width)
    (available : lo < length) (positive : 0 < width) (fits : lo + width < 2 ^ bits) :
    ∃ t work, work ≤ 6 ∧ Steps (metadataCode (hi := hi) (hw := hw) wide) input work s t ∧
      t.pc = 6 ∧ (reg t 2).val = min (lo + width) length - 1 ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 2 → r ≠ 9 → reg t r = reg s r) := by
  let code := metadataCode (hi := hi) (hw := hw) wide
  have size : code.size = 51 := metadataSize wide
  obtain ⟨a, choose, apc, keepA, dataA⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 1) (y := 13) (yesPC := 1) (noPC := 50)
    (by rw [pc, fetchHeader wide 0 (by decide)]; rfl)
    (by rw [start, n]; exact available) (by rw [size]; decide)
  obtain ⟨c, add, cpc, cap, keepC, dataC⟩ := step_add15_at (input := input) (code := code)
    (s := a) (d := 2) (lhs := 1) (rhs := 14)
    (by rw [apc, fetchHeader wide 1 (by decide)]; rfl) (by rw [apc, size]; decide)
  have proposed : (reg c 2).val = lo + width := by
    have capFit : (reg a 1).val + (reg a 14).val < 2 ^ bits := by
      rw [keepA 1, keepA 14, start, b]
      exact fits
    rw [cap, add_no_wrap _ _ capFit, keepA 1, keepA 14, start, b]
  have lengthC : (reg c 13).val = length := by
    rw [keepC 13 (by decide), keepA 13, n]
  obtain ⟨u, localWork, bound, clamp, upc, limited, dataU, keepU⟩ :
      ∃ u localWork, localWork ≤ 2 ∧ Steps code input localWork c u ∧ u.pc = 4 ∧
        (reg u 2).val = min (lo + width) length ∧ u.data = c.data ∧
        (∀ r : Fin 15, r ≠ 2 → reg u r = reg c r) := by
    by_cases short : lo + width < length
    · obtain ⟨u, check, upc, keep, data⟩ := step_branchLt_true (input := input) (code := code)
        (s := c) (x := 2) (y := 13) (yesPC := 4) (noPC := 3)
        (by rw [cpc, apc, fetchHeader wide 2 (by decide)]; rfl)
        (by rw [proposed, lengthC]; exact short) (by rw [size]; decide)
      exact ⟨u, 1, by decide, .cons check (.zero u), upc,
        by rw [keep 2, proposed, Nat.min_eq_left (Nat.le_of_lt short)],
        data, fun r _ => keep r⟩
    · obtain ⟨d, check, dpc, keepD, dataD⟩ := step_branchLt_false (input := input) (code := code)
        (s := c) (x := 2) (y := 13) (yesPC := 4) (noPC := 3)
        (by rw [cpc, apc, fetchHeader wide 2 (by decide)]; rfl)
        (by rw [proposed, lengthC]; exact Nat.le_of_not_gt short) (by rw [size]; decide)
      obtain ⟨u, move, upc, value, keep, data⟩ := step_mov_at (input := input) (code := code)
        (s := d) (d := 2) (src := 13) (by rw [dpc, fetchHeader wide 3 (by decide)]; rfl)
        (by rw [dpc, size]; decide)
      exact ⟨u, 2, Nat.le_refl _, .cons check (.cons move (.zero u)), by rw [upc, dpc],
        by rw [value, keepD 13, lengthC, Nat.min_eq_right (Nat.le_of_not_gt short)],
        data.trans dataD, fun r other => (keep r other).trans (keepD r)⟩
  obtain ⟨v, init, vpc, one, keepV, dataV⟩ := step_imm_at (input := input) (code := code)
    (s := u) (d := 9) (w := ⟨1, wide⟩) (by rw [upc, fetchHeader wide 4 (by decide)]; rfl)
    (by rw [upc, size]; decide)
  obtain ⟨t, sub, tpc, last, keepT, dataT⟩ := step_sub15_at (input := input) (code := code)
    (s := v) (d := 2) (lhs := 2) (rhs := 9) (by rw [vpc, upc, fetchHeader wide 5 (by decide)]; rfl)
    (by rw [vpc, upc, size]; decide)
  have cap : (reg v 9).val ≤ (reg v 2).val := by
    rw [one, keepV 2 (by decide), limited]
    change 1 ≤ min (lo + width) length
    rw [Nat.le_min]
    exact ⟨by omega, by omega⟩
  refine ⟨t, 2 + localWork + 2, by omega,
    ((Steps.cons choose (.cons add (.zero c))).append clamp).append (.cons init (.cons sub (.zero t))),
    by rw [tpc, vpc, upc], ?_,
    dataT.trans (dataV.trans (dataU.trans (dataC.trans dataA))), ?_⟩
  · rw [last, sub_val_exact cap, one, keepV 2 (by decide), limited]
  · intro r h₂ h₉
    exact (keepT r h₂).trans ((keepV r h₉).trans ((keepU r h₂).trans ((keepC r h₂).trans (keepA r))))

private theorem fetchWorker (wide : 1 < 2 ^ bits) (j : Nat) (op : Instr bits 15)
    (fetch : (RamBlockPack.blockPhase (hi := hi) (hw := hw) wide).code[j]? = some op) :
    (metadataCode (hi := hi) (hw := hw) wide)[6 + j]? = some (mapHaltToGoto 6 0 op) := by
  have fit := (Array.getElem?_eq_some_iff.mp fetch).1
  rw [workerSize wide] at fit
  unfold metadataCode
  rw [Array.getElem?_append_left (by rw [preHaltSize]; omega),
    Array.getElem?_append_right (by change 6 ≤ 6 + j; omega)]
  rw [show 6 + j - (header (hi := hi) (hw := hw) wide).size = j by
    change 6 + j - 6 = j
    omega]
  rw [Array.getElem?_map, fetch]
  rfl

private theorem fetchHalt (wide : 1 < 2 ^ bits) :
    (metadataCode (hi := hi) (hw := hw) wide)[50]? = some .halt := by
  unfold metadataCode
  rw [Array.getElem?_append_right (by rw [preHaltSize wide]; exact Nat.le_refl _), preHaltSize wide]
  rfl

/-- The unique halt follows the relocated block worker. The worker's
local halt transfers control back to the block guard. -/
def metadataPhase (wide : 1 < 2 ^ bits) : Phase M where
  code := metadataCode (hi := hi) (hw := hw) wide
  haltPC := 50
  haltFits := by rw [metadataSize wide]; decide
  haltAt := fetchHalt wide
  uniqueHalt := by
    intro j found
    have fit := (Array.getElem?_eq_some_iff.mp found).1
    rw [metadataSize wide] at fit
    by_cases done : j = 50
    · exact done
    have before : j < 50 := by omega
    by_cases inHeader : j < 6
    · rw [fetchHeader wide j inHeader] at found
      have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> cases found
    · let worker := RamBlockPack.blockPhase (hi := hi) (hw := hw) wide
      have workerFit : j - 6 < worker.code.size := by
        change j - 6 < (RamBlockPack.blockPhase (hi := hi) (hw := hw) wide).code.size
        rw [workerSize wide]
        omega
      have read : worker.code[j - 6]? = some worker.code[j - 6] := Array.getElem?_eq_getElem workerFit
      have relocated := fetchWorker wide (j - 6) worker.code[j - 6] read
      rw [show 6 + (j - 6) = j by omega, found] at relocated
      have impossible := Option.some.inj relocated
      generalize worker.code[j - 6] = op at impossible
      cases op <;> cases impossible

private theorem blockStart_lt {length width : Nat} (positive : 0 < width)
    (nonempty : 0 < length) (k : Fin (blockCount length width)) : k.val * width < length := by
  have count := Nat.le_of_lt_succ k.isLt
  have start := (Nat.le_div_iff_mul_le positive).mp count
  omega

private theorem blockEnd_gt {length width : Nat} (positive : 0 < width)
    (nonempty : 0 < length) (k : Fin (blockCount length width)) :
    k.val * width < min (k.val * width + width) length :=
  Nat.lt_min.mpr ⟨by omega, blockStart_lt positive nonempty k⟩

/-- Inclusive final position of a block of the uniform Euler partition. -/
def blockLast {length width : Nat} (k : Fin (blockCount length width)) :=
  min (k.val * width + width) length - 1

/-- The packed selector metadata for block `k` includes the shape and an
absolute Euler position attaining the minimum on that block. -/
structure BlockPublished {length width : Nat} (B : Banks length (blockCount length width) workCap)
    (values : Fin length → Nat) (k : Fin (blockCount length width))
    (data : Array (Machine.Word bits)) : Prop where
  minPos : ∃ p : Fin length,
    let lo := k.val * width
    let last := blockLast k
    ∃ fit : lo + (last + 1 - lo) ≤ length, ∃ short : last + 1 - lo ≤ width,
    IsMinimum values lo (last + 1) p ∧
    RamBlockPack.Published B.source length (B.descriptor + 4 * k.val)
      (B.depthMinimum + k.val) (B.positionMinimum + k.val) lo last
      (blockShape values lo (last + 1 - lo) fit short).val p.val (values p) data

private structure AtBlock {length width : Nat} (B : Banks length (blockCount length width) workCap)
    (k : Nat) (s : State M) : Prop where
  pc : s.pc = 0
  source : (reg s 0).val = B.source
  start : (reg s 1).val = min (k * width) length
  desc : (reg s 10).val = B.descriptor + 4 * k
  md : (reg s 11).val = B.depthMinimum + k
  mp : (reg s 12).val = B.positionMinimum + k
  size : (reg s 13).val = length
  span : (reg s 14).val = width

private theorem nextBlock (wide : 1 < 2 ^ bits) (input : Input M) {length width : Nat}
    (B : Banks length (blockCount length width) workCap) (values : Fin length → Nat)
    (positive : 0 < width) (nonempty : 0 < length) (widthFits : width ≤ bits)
    (cursorFits : length + width < 2 ^ bits)
    (capacityFits : B.positionMinimum + blockCount length width < 2 ^ bits)
    (k : Fin (blockCount length width)) {s : State M} (A : AtBlock B k.val s)
    (depths : ∀ i : Fin length, (s.data[B.source + i.val]?).map Fin.val = some (values i)) :
    ∃ t work, work ≤ 36 * (blockLast k + 1 - k.val * width) ∧
      Steps (metadataCode (hi := hi) (hw := hw) wide) input work s t ∧
      AtBlock B (k.val + 1) t ∧ BlockPublished B values k t.data ∧
      (∀ a, RamBlockPack.Outside B.source length (B.descriptor + 4 * k.val)
        (B.depthMinimum + k.val) (B.positionMinimum + k.val) (k.val * width) (blockLast k) a →
        t.data[a]? = s.data[a]?) := by
  let lo := k.val * width
  let endPos := min (lo + width) length
  let last := endPos - 1
  have loFit : lo < length := blockStart_lt positive nonempty k
  have ends : lo < endPos := blockEnd_gt positive nonempty k
  have endFit : endPos ≤ length := Nat.min_le_right _ _
  have endWidth : endPos ≤ lo + width := Nat.min_le_left _ _
  have small : last + 1 - lo ≤ width := by unfold last; omega
  have lastFit : last < length := by unfold last; omega
  have order : lo ≤ last := by unfold last; omega
  have startEq : (reg s 1).val = lo := by
    rw [A.start, Nat.min_eq_left (Nat.le_of_lt loFit)]
  obtain ⟨u, headWork, headCost, head, upc, stop, unchanged, keep⟩ :=
    toBlock wide input A.pc startEq A.size A.span loFit positive (by omega)
  have count := k.isLt
  obtain ⟨v, _, blockWork, p, blockCost, built, _, _, best, packed, startV, descV, depV, posV,
    ⟨sourceV, sizeV, spanV⟩, frame⟩ :=
    RamBlockPack.run_blockPhase wide input values u (B.atBlock k) (by omega) order lastFit small widthFits
      (by rw [keep 0 (by decide) (by decide), A.source])
      (by rw [keep 1 (by decide) (by decide), startEq]) stop
      (by rw [keep 10 (by decide) (by decide), A.desc])
      (by rw [keep 11 (by decide) (by decide), A.md])
      (by rw [keep 12 (by decide) (by decide), A.mp])
      (by rw [keep 13 (by decide) (by decide), A.size]) (by rw [unchanged]; exact depths)
  let t : State M := {v with pc := 0}
  have linked : Steps (metadataCode (hi := hi) (hw := hw) wide) input blockWork
      (relocateStatePC 6 (Phase.initial u)) t :=
    linked_return_of_halt_map (entry := 6) (ret := 0) built (fetchWorker wide)
      (by rw [metadataSize wide]; decide)
  have origin : relocateStatePC 6 (Phase.initial u) = u := by
    change {u with pc := 6} = u
    rw [← upc]
  rw [origin] at linked
  have budget : headWork + blockWork ≤ 36 * (last + 1 - lo) := by omega
  have shapeFit : lo + (last + 1 - lo) ≤ length := by omega
  refine ⟨t, headWork + blockWork, budget, head.append linked,
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨p, shapeFit, small, best, packed⟩, ?_⟩
  · change (reg v 0).val = B.source
    rw [sourceV, keep 0 (by decide) (by decide), A.source]
  · change (reg v 1).val = min ((k.val + 1) * width) length
    rw [startV, Nat.succ_mul]
    change last + 1 = endPos
    unfold last
    omega
  · change (reg v 10).val = _
    rw [descV]
    omega
  · change (reg v 11).val = _
    rw [depV]
    omega
  · change (reg v 12).val = _
    rw [posV]
    omega
  · change (reg v 13).val = length
    rw [sizeV, keep 13 (by decide) (by decide), A.size]
  · change (reg v 14).val = width
    rw [spanV, keep 14 (by decide) (by decide), A.span]
  · intro addr outside
    change v.data[addr]? = s.data[addr]?
    rw [frame addr outside, unchanged]

private theorem earlier_published {length width : Nat}
    {B : Banks length (blockCount length width) workCap}
    {values : Fin length → Nat} {before after : Array (Machine.Word bits)}
    {i k : Fin (blockCount length width)} (ordered : i.val < k.val)
    (positive : 0 < width) (nonempty : 0 < length) (old : BlockPublished B values i before)
    (frame : ∀ a, RamBlockPack.Outside B.source length (B.descriptor + 4 * k.val)
      (B.depthMinimum + k.val) (B.positionMinimum + k.val) (k.val * width) (blockLast k) a →
      after[a]? = before[a]?) :
    BlockPublished B values i after := by
  have descBefore := B.descriptorBefore
  have depthBefore := B.depthBefore
  have ownerBefore := B.ownerBefore
  have kFit := k.isLt
  have iFit := i.isLt
  have earlier : blockLast i < k.val * width := by
    have monotone := Nat.mul_le_mul_right width (Nat.succ_le_of_lt ordered)
    rw [Nat.succ_mul] at monotone
    have bound := Nat.min_le_left (i.val * width + width) length
    have haveLength := blockEnd_gt positive nonempty i
    unfold blockLast
    omega
  have currentEnd : blockLast k < length := by
    have bound := Nat.min_le_right (k.val * width + width) length
    unfold blockLast
    omega
  have oldEnd : blockLast i < length := Nat.lt_trans earlier (blockStart_lt positive nonempty k)
  have header (offset : Nat) (slot : offset < 4) :
      after[B.descriptor + 4 * i.val + offset]? = before[B.descriptor + 4 * i.val + offset]? :=
    frame _ ⟨Or.inr (by omega), Or.inl (by omega), by omega, by omega⟩
  have depth : after[B.depthMinimum + i.val]? = before[B.depthMinimum + i.val]? :=
    frame _ ⟨Or.inr (by omega), Or.inr (by omega), by omega, by omega⟩
  have position : after[B.positionMinimum + i.val]? = before[B.positionMinimum + i.val]? :=
    frame _ ⟨Or.inr (by omega), Or.inr (by omega), by omega, by omega⟩
  obtain ⟨p, fit, short, best, row⟩ := old.minPos
  refine ⟨⟨p, fit, short, best, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [show B.descriptor + 4 * i.val = B.descriptor + 4 * i.val + 0 from rfl, header 0 (by decide)]
    exact row.start
  · rw [header 1 (by decide)]
    exact row.stop
  · rw [header 2 (by decide)]
    exact row.code
  · rw [header 3 (by decide)]
    exact row.positionCell
  · rw [depth]
    exact row.minimumDepth
  · rw [position]
    exact row.minimumPosition
  · intro j lower upper
    rw [frame _ ⟨Or.inl (by omega), Or.inl (by omega), by omega, by omega⟩]
    exact row.owner j lower upper

/-- Visit each nonempty Euler block once and publish all metadata.
The complete phase includes the dispatch, short-block clamp, linked
scanner and writer, exit guard, and halt. -/
theorem run_metadataCode (wide : 1 < 2 ^ bits) (input : Input M) {length width : Nat}
    (B : Banks length (blockCount length width) workCap) (values : Fin length → Nat) (s : State M)
    (positive : 0 < width) (nonempty : 0 < length) (widthFits : width ≤ bits)
    (cursorFits : length + width < 2 ^ bits)
    (capacityFits : B.positionMinimum + blockCount length width < 2 ^ bits)
    (source : (reg s 0).val = B.source) (start : (reg s 1).val = 0)
    (descriptor : (reg s 10).val = B.descriptor)
    (depthMinimum : (reg s 11).val = B.depthMinimum)
    (positionMinimum : (reg s 12).val = B.positionMinimum)
    (size : (reg s 13).val = length) (span : (reg s 14).val = width)
    (depths : ∀ i : Fin length, (s.data[B.source + i.val]?).map Fin.val = some (values i)) :
    ∃ t states work, work ≤ 36 * length + 2 ∧
      run (metadataCode (hi := hi) (hw := hw) wide) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (metadataCode (hi := hi) (hw := hw) wide) input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ k, BlockPublished B values k t.data) ∧
      (reg t 10).val = B.descriptor + 4 * blockCount length width ∧
      (∀ addr, (addr < B.source + length ∨ B.source + 2 * length ≤ addr) →
        (addr < B.descriptor ∨ B.descriptor + 4 * blockCount length width ≤ addr) →
        (addr < B.depthMinimum ∨ B.depthMinimum + blockCount length width ≤ addr) →
        (addr < B.positionMinimum ∨ B.positionMinimum + blockCount length width ≤ addr) →
        t.data[addr]? = s.data[addr]?) := by
  let code := metadataCode (hi := hi) (hw := hw) wide
  let blocks := blockCount length width
  let startState := Phase.initial s
  let outside (addr : Nat) :=
    (addr < B.source + length ∨ B.source + 2 * length ≤ addr) ∧
    (addr < B.descriptor ∨ B.descriptor + 4 * blocks ≤ addr) ∧
    (addr < B.depthMinimum ∨ B.depthMinimum + blocks ≤ addr) ∧
    (addr < B.positionMinimum ∨ B.positionMinimum + blocks ≤ addr)
  have invariant : ∀ k ≤ blocks, ∃ t work, work ≤ 36 * min (k * width) length ∧
      Steps code input work startState t ∧ AtBlock B k t ∧
      (∀ i : Fin blocks, i.val < k → BlockPublished B values i t.data) ∧
      (∀ addr, outside addr → t.data[addr]? = s.data[addr]?) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨startState, 0, Nat.zero_le _, .zero _, ⟨rfl, source,
        by simpa only [Nat.zero_mul, Nat.zero_min] using (show (reg startState 1).val = 0 from start),
        by simpa only [Nat.mul_zero, Nat.add_zero] using
          (show (reg startState 10).val = B.descriptor from descriptor),
        by simpa only [Nat.add_zero] using (show (reg startState 11).val = B.depthMinimum from depthMinimum),
        by simpa only [Nat.add_zero] using
          (show (reg startState 12).val = B.positionMinimum from positionMinimum), size, span⟩,
        fun _ impossible => (Nat.not_lt_zero _ impossible).elim, fun _ _ => rfl⟩
    | succ k ih =>
      intro fit
      let block : Fin blocks := ⟨k, by omega⟩
      obtain ⟨u, work, cost, path, cursor, published, frame⟩ := ih (by omega)
      have depthsU (i : Fin length) :
          (u.data[B.source + i.val]?).map Fin.val = some (values i) := by
        have fitI := i.isLt
        have := B.ownerBefore
        have := B.descriptorBefore
        have := B.depthBefore
        rw [frame _ ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩]
        exact depths i
      obtain ⟨v, localWork, localCost, stage, next, row, preserved⟩ :=
        nextBlock wide input B values positive nonempty widthFits cursorFits capacityFits block cursor depthsU
      have loFit : k * width < length := blockStart_lt positive nonempty block
      have endPos : blockLast block + 1 = min ((k + 1) * width) length := by
        have nonzero := blockEnd_gt positive nonempty block
        unfold blockLast
        rw [Nat.succ_mul]
        change block.val * width < min (block.val * width + width) length at nonzero
        change min (block.val * width + width) length - 1 + 1 = min (block.val * width + width) length
        omega
      have budget : work + localWork ≤ 36 * min ((k + 1) * width) length := by
        rw [Nat.min_eq_left (Nat.le_of_lt loFit)] at cost
        change localWork ≤ 36 * (blockLast block + 1 - k * width) at localCost
        rw [endPos] at localCost
        have endLater : k * width ≤ min ((k + 1) * width) length := by
          rw [Nat.le_min, Nat.succ_mul]
          exact ⟨Nat.le_add_right _ _, Nat.le_of_lt loFit⟩
        omega
      refine ⟨v, work + localWork, budget, path.append stage, next, ?_, ?_⟩
      · intro i beforeOrNow
        by_cases equal : i.val = k
        · have same : i = block := Fin.ext equal
          rw [same]
          exact row
        · have prior : i.val < k := by omega
          exact earlier_published prior positive nonempty (published i prior) preserved
      · intro addr ⟨ownerOut, descOut, depOut, posOut⟩
        have pastEnd : blockLast block < length := by
          have bound := Nat.min_le_right (block.val * width + width) length
          unfold blockLast
          omega
        have within := block.isLt
        have localOut : RamBlockPack.Outside B.source length (B.descriptor + 4 * block.val)
            (B.depthMinimum + block.val) (B.positionMinimum + block.val) (block.val * width) (blockLast block) addr :=
          ⟨by omega, by omega, by omega, by omega⟩
        rw [preserved addr localOut]
        exact frame addr ⟨ownerOut, descOut, depOut, posOut⟩
  have endFit : length ≤ blocks * width := by
    have div := (Nat.div_lt_iff_lt_mul positive).mp
      (show (length - 1) / width < blocks from Nat.lt_succ_self _)
    omega
  obtain ⟨u, work, cost, path, last, complete, frame⟩ := invariant blocks (Nat.le_refl _)
  rw [Nat.min_eq_right endFit] at cost
  obtain ⟨t, branch, tpc, keep, data⟩ := step_branchLt_false (input := input) (code := code)
    (s := u) (x := 1) (y := 13) (yesPC := 1) (noPC := 50)
    (by rw [last.pc, fetchHeader wide 0 (by decide)]; rfl)
    (by rw [last.start, last.size, Nat.min_eq_right endFit]; exact Nat.le_refl _) (by rw [metadataSize wide]; decide)
  have halt : step code input t = some (.halted t) :=
    step_halt_at (tpc.symm ▸ fetchHalt wide)
  have ran := (path.append (.cons branch (.zero t))).halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  refine ⟨t, states, work + 2, by omega, ran, trace, trace.peak_eq, ?_, ?_, ?_⟩
  · intro i
    rw [data]
    exact complete i i.isLt
  · rw [keep 10, last.desc]
  · intro addr h₁ h₂ h₃ h₄
    rw [data]
    exact frame addr ⟨h₁, h₂, h₃, h₄⟩

/-- Read back the two banks consumed by the sparse macro-table builder.
The witnesses are the actual positions stored by the RAM trace. -/
theorem macro_readback {length width : Nat}
    {B : Banks length (blockCount length width) workCap} {values : Fin length → Nat}
    {data : Array (Machine.Word bits)} (positive : 0 < width) (nonempty : 0 < length)
    (complete : ∀ k, BlockPublished B values k data) :
    ∃ minAt : Fin (blockCount length width) → Fin length,
      ∀ k, let partition := uniformPartition length width positive nonempty
      IsMinimum values (partition.start k) (partition.stop k) (minAt k) ∧
      (data[B.depthMinimum + k.val]?).map Fin.val = some (values (minAt k)) ∧
      (data[B.positionMinimum + k.val]?).map Fin.val = some (minAt k).val := by
  let minAt (k : Fin (blockCount length width)) := Classical.choose (complete k).minPos
  refine ⟨minAt, ?_⟩
  intro k
  have witness := Classical.choose_spec (complete k).minPos
  obtain ⟨_, _, best, packed⟩ := witness
  have positiveEnd := blockEnd_gt positive nonempty k
  have stop : (uniformPartition length width positive nonempty).stop k = blockLast k + 1 := by
    simp only [uniformPartition, Array.getElem_ofFn, blockLast, Nat.succ_mul]
    omega
  have start : (uniformPartition length width positive nonempty).start k = k.val * width := by
    simp only [uniformPartition, Array.getElem_ofFn]
  exact ⟨by rw [start, stop]; exact best, packed.minimumDepth, packed.minimumPosition⟩

end PaperB.StaticLookup.RamBlockMetadata
