module

public import PaperB.RamEndpointRows

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamEndpointScan

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (mapHaltToGoto step_branchLt_true step_branchLt_false step_imm_at step_add15_at linked_return_of_halt_map)
open RamLadder (atCell)
open RamEndpointRows
open RamForestProgram.DepthSeek (Records)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private theorem parent_before (F : JumpForest) (valid : ValidJumpForest F)
    {i : Nat} (pos : 0 < i) (fit : i < F.size) : F.parentOf i < i := by
  obtain ⟨_, inv⟩ := valid.exists_forestInvariant
  exact (inv.nodes i fit).pos_parent_lt pos

/-- The row reference descends only to the strictly earlier parent.
    The RAM sweep evaluates this recurrence by a single prior-row read. -/
def reference (F : JumpForest) (valid : ValidJumpForest F) (left right : Nat → Nat) (i : Nat) : Row :=
  if _h : 0 < i ∧ i < F.size then
    let parent := F.parentOf i
    let old := reference F valid left right parent
    nextRow F.size (F.depthOf i) (left i) (right i) (left parent) (right parent) old.birthLeft old.birthRight
  else missing F.size
termination_by i
decreasing_by exact parent_before F valid _h.1 _h.2

theorem reference_zero (F : JumpForest) (valid : ValidJumpForest F) (left right : Nat → Nat) :
    reference F valid left right 0 = missing F.size := by
  rw [reference]
  simp

theorem reference_step (F : JumpForest) (valid : ValidJumpForest F) (left right : Nat → Nat)
    {i : Nat} (pos : 0 < i) (fit : i < F.size) :
    let p := F.parentOf i
    let row := reference F valid left right p
    reference F valid left right i =
      nextRow F.size (F.depthOf i) (left i) (right i) (left p) (right p) row.birthLeft row.birthRight := by
  dsimp only
  conv => lhs; rw [reference]
  rw [dite_eq_left ⟨pos, fit⟩]

private def endBody (wide : 4 < 2 ^ bits) : Program M :=
  #[.imm 12 ⟨1, by omega⟩, .add 0 0 12, .goto 0, .halt]

private def worker (wide : 4 < 2 ^ bits) : Phase M := rowPhase wide
private def tailPC (wide : 4 < 2 ^ bits) : Nat := 1 + (worker (hi := hi) (hw := hw) wide).code.size

private def head (wide : 4 < 2 ^ bits) : Program M :=
  #[.branchLt 0 1 1 (tailPC (hi := hi) (hw := hw) wide + 3)]

private def body (wide : 4 < 2 ^ bits) : Program M :=
  (worker (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 1 (tailPC (hi := hi) (hw := hw) wide))

def loopCode (wide : 4 < 2 ^ bits) : Program M := head wide ++ body wide ++ endBody wide

private theorem firstSize (wide : 4 < 2 ^ bits) :
    (head (hi := hi) (hw := hw) wide ++ body wide).size = tailPC (hi := hi) (hw := hw) wide := by
  simp [head, body, tailPC]

private theorem size (wide : 4 < 2 ^ bits) :
    (loopCode (hi := hi) (hw := hw) wide).size = tailPC (hi := hi) (hw := hw) wide + 4 := by
  rw [loopCode, Array.size_append, firstSize]; rfl

private theorem fetchHead (wide : 4 < 2 ^ bits) : (loopCode (hi := hi) (hw := hw) wide)[0]? =
    some (.branchLt 0 1 1 (tailPC (hi := hi) (hw := hw) wide + 3)) := by
  unfold loopCode
  rw [Array.getElem?_append_left (by rw [firstSize]; unfold tailPC; omega),
    Array.getElem?_append_left (by change 0 < 1; decide)]
  rfl

private theorem fetchTail (wide : 4 < 2 ^ bits) (j : Nat) :
    (loopCode (hi := hi) (hw := hw) wide)[tailPC (hi := hi) (hw := hw) wide + j]? =
      (endBody (hi := hi) (hw := hw) wide)[j]? := by
  unfold loopCode
  rw [Array.getElem?_append_right (by rw [firstSize]; omega), firstSize,
    Nat.add_sub_cancel_left]

private theorem fetchWorker (wide : 4 < 2 ^ bits) (j : Nat) (op : Instr bits 15)
    (atJ : (worker (hi := hi) (hw := hw) wide).code[j]? = some op) :
    (loopCode (hi := hi) (hw := hw) wide)[1 + j]? =
      some (mapHaltToGoto 1 (tailPC (hi := hi) (hw := hw) wide) op) := by
  have fit := (Array.getElem?_eq_some_iff.mp atJ).1
  unfold loopCode
  rw [Array.getElem?_append_left (by rw [firstSize]; unfold tailPC; omega),
      Array.getElem?_append_right (by change 1 ≤ 1 + j; omega)]
  change (body (hi := hi) (hw := hw) wide)[1 + j - 1]? = _
  rw [Nat.add_sub_cancel_left]
  unfold body
  rw [Array.getElem?_map, atJ]
  rfl

def loopPhase (wide : 4 < 2 ^ bits) : Phase M :=
  Phase.ofLast (loopCode (hi := hi) (hw := hw) wide) (tailPC (hi := hi) (hw := hw) wide + 3)
    (by rw [size]) ((fetchTail wide 3).trans rfl) (by
      let front := head (hi := hi) (hw := hw) wide ++ body (hi := hi) (hw := hw) wide
      have length : front.toList.length = tailPC (hi := hi) (hw := hw) wide := by
        rw [Array.length_toList]; exact firstSize wide
      have allFront : front.toList.take (tailPC (hi := hi) (hw := hw) wide + 3) = front.toList :=
        List.take_of_length_le (by rw [length]; omega)
      have mapped : (body (hi := hi) (hw := hw) wide).toList.all (@nonHalt bits M) = true := by
        apply List.all_eq_true.mpr
        intro op inList
        unfold body at inList
        rw [Array.toList_map] at inList
        obtain ⟨raw, _, rfl⟩ := List.mem_map.mp inList
        cases raw <;> rfl
      have guard : (head (hi := hi) (hw := hw) wide).toList.all (@nonHalt bits M) = true := rfl
      change ((front ++ endBody wide).toList.take (tailPC (hi := hi) (hw := hw) wide + 3)).all
        (@nonHalt bits M) = true
      rw [Array.toList_append, List.take_append, length, allFront]
      have sub : tailPC (hi := hi) (hw := hw) wide + 3 - tailPC (hi := hi) (hw := hw) wide = 3 :=
        Nat.add_sub_cancel_left _ _
      rw [sub]
      change ((front.toList ++ (endBody (hi := hi) (hw := hw) wide).toList.take 3).all
        (@nonHalt bits M)) = true
      simp only [List.all_append]
      change ((head (hi := hi) (hw := hw) wide ++ body wide).toList.all (@nonHalt bits M) && _) = true
      rw [Array.toList_append, List.all_append, guard, mapped]
      rfl)

private theorem enterRow (wide : 4 < 2 ^ bits) (input : Input M) {s : State M}
    {n i : Nat} {B : Banks n workCap} (pc : s.pc = 0) (cursor : Cursor B i s) (inside : i < n) :
    ∃ t, step (loopCode wide) input s = some (.next t) ∧
      t.pc = 1 ∧ Cursor B i t ∧ t.data = s.data := by
  obtain ⟨t, ran, next, keep, mem⟩ := step_branchLt_true (input := input) (code := loopCode wide)
    (s := s) (x := 0) (y := 1) (yesPC := 1) (noPC := tailPC (hi := hi) (hw := hw) wide + 3)
    (by rw [pc]; exact fetchHead wide) (by rw [cursor.index, cursor.count]; exact inside) (by rw [size]; omega)
  refine ⟨t, ran, next, ⟨?_, ?_, ?_⟩, mem⟩
  · rw [keep, cursor.index]
  · rw [keep, cursor.count]
  · rw [keep, cursor.descriptor]

private theorem advance (wide : 4 < 2 ^ bits) (input : Input M) {s : State M}
    {n i : Nat} {B : Banks n workCap} (pc : s.pc = tailPC (hi := hi) (hw := hw) wide)
    (cursor : Cursor B i s) (inside : i < n) :
    ∃ t, Steps (loopCode wide) input 3 s t ∧ t.pc = 0 ∧ Cursor B (i + 1) t ∧ t.data = s.data := by
  let one : Word bits := ⟨1, by omega⟩
  obtain ⟨a, seed, apc, value, ka, dataA⟩ := step_imm_at (input := input)
    (code := loopCode wide) (s := s) (d := 12) (w := one)
    (by rw [pc]; exact (fetchTail wide 0).trans rfl) (by rw [pc, size]; omega)
  have stepAddr : a.pc = tailPC (hi := hi) (hw := hw) wide + 1 := apc.trans (congrArg (· + 1) pc)
  obtain ⟨b, inc, bpc, index, kb, dataB⟩ := step_add15_at (input := input)
    (code := loopCode wide) (s := a) (d := 0) (lhs := 0) (rhs := 12)
    (by rw [stepAddr]; exact (fetchTail wide 1).trans rfl) (by rw [stepAddr, size]; omega)
  have lastAddr : b.pc = tailPC (hi := hi) (hw := hw) wide + 2 := bpc.trans (congrArg (· + 1) stepAddr)
  let t : State M := {b with pc := 0}
  have go : step (loopCode wide) input b = some (.next t) :=
    step_goto_at (by rw [lastAddr]; exact (fetchTail wide 2).trans rfl) (by rw [size]; omega)
  have unchanged : (reg a 0).val = i := by rw [ka 0 (by decide), cursor.index]
  have capacity : n < 2 ^ bits := cursor.count ▸ (reg s 1).isLt
  have sumFit : (reg a 0).val + (reg a 12).val < 2 ^ bits := by
    rw [unchanged, value]
    change i + 1 < 2 ^ bits
    omega
  refine ⟨t, .cons seed (.cons inc (.cons go (.zero t))), rfl, ⟨?_, ?_, ?_⟩, dataB.trans dataA⟩
  · change (reg b 0).val = _
    rw [index, WordOps.add_no_wrap _ _ sumFit, unchanged, value]
  · change (reg b 1).val = _
    rw [kb 1 (by decide), ka 1 (by decide), cursor.count]
  · change (reg b 14).val = _
    rw [kb 14 (by decide), ka 14 (by decide), cursor.descriptor]

private theorem stepRow (wide : 4 < 2 ^ bits) (input : Input M) {s : State M}
    {n i : Nat} {B : Banks n workCap} (pc : s.pc = 0) (cursor : Cursor B i s)
    {F : JumpForest} {left right : Nat → Nat} (src : Sources B F left right s.data)
    (inside : i < n) (word : B.rows + 5 * n < 2 ^ bits)
    (rightWord : ∀ j < n, right j + 1 < 2 ^ bits)
    (old : Row) (parent : Written B (F.parentOf i) old s.data) :
    let p := F.parentOf i
    let row := nextRow n (F.depthOf i) (left i) (right i) (left p) (right p) old.birthLeft old.birthRight
    ∃ t work, work ≤ 113 ∧ Steps (loopCode wide) input work s t ∧ t.pc = 0 ∧ Cursor B (i+1) t ∧
      Written B i row t.data ∧
      (∀ addr, addr < B.rows + 5 * i ∨ B.rows + 5 * (i + 1) ≤ addr → t.data[addr]? = s.data[addr]?) := by
  intro p row
  obtain ⟨a, guard, atOne, cA, memA⟩ := enterRow wide input pc cursor inside
  obtain ⟨b, steps, _, cost, runB, _, _, cB, fill, frame⟩ :=
    run_row wide input cA (by rw [memA]; exact src) inside word rightWord old (by rw [memA]; exact parent)
  let last := tailPC (hi := hi) (hw := hw) wide
  have linked : Steps (loopCode wide) input steps (relocateStatePC 1 (Phase.initial a)) {b with pc := last} :=
    linked_return_of_halt_map runB (fetchWorker wide) (by rw [size]; dsimp only [last]; omega)
  have atStart : relocateStatePC 1 (Phase.initial a) = a := by
    change {a with pc := 1} = a
    rw [← atOne]
  rw [atStart] at linked
  obtain ⟨t, next, atZero, cT, memT⟩ := advance wide input rfl
    (s := {b with pc := last}) (B := B) ⟨cB.index, cB.count, cB.descriptor⟩ inside
  refine ⟨t, 1 + steps + 3, by omega,
    ((Steps.cons guard (.zero _)).append linked).append next, atZero, cT, ?_, ?_⟩
  · rw [memT]; exact fill
  · intro addr outside
    rw [memT]
    exact (frame _ outside).trans (congrArg (fun data : Array (Word bits) => data[addr]?) memA)

private theorem written_keep {n i : Nat} {B : Banks n workCap} {row : Row}
    {before after : Array (Word bits)} (w : Written B i row before)
    (keep : ∀ addr, B.rows + 5 * i ≤ addr → addr < B.rows + 5 * i + 5 → after[addr]? = before[addr]?) :
    Written B i row after := by
  constructor
  all_goals
    unfold atCell
    rw [keep _ (by omega) (by omega)]
    first | exact w.birthLeft | exact w.birthRight | exact w.dropLeft | exact w.dropRight | exact w.weight

private theorem sources_keep {n : Nat} {B : Banks n workCap} {s t : State M} {F : JumpForest}
    {left right : Nat → Nat} (src : Sources B F left right s.data)
    (keep : ∀ a < B.rows, t.data[a]? = s.data[a]?) : Sources B F left right t.data := by
  have d := B.descriptorBefore
  have r := B.recordsBefore
  have l := B.leftBefore
  have y := B.rightBefore
  have sz := src.size
  refine ⟨sz, ⟨src.records.valid, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t.data_size, ← s.data_size]; exact src.records.fit
  · intro i hi
    rw [keep _ (by omega)]; exact src.records.parent i hi
  · intro i hi
    rw [keep _ (by omega)]; exact src.records.depth i hi
  · intro i hi
    rw [keep _ (by omega)]; exact src.records.jump i hi
  · intro i hi
    unfold atCell; rw [keep _ (by omega)]; exact src.left i hi
  · intro i hi
    unfold atCell; rw [keep _ (by omega)]; exact src.right i hi
  all_goals
    unfold atCell
    rw [keep _ (by omega)]
    first | exact src.dirRecords | exact src.dirLeft | exact src.dirRight | exact src.dirRows

/-- One bounded scan over the node IDs. Every parent read comes from the
    already written prefix, including the initialized artificial root. -/
private theorem run_loop (wide : 4 < 2 ^ bits) (input : Input M)
    {n : Nat} {B : Banks n workCap} {F : JumpForest} (valid : ValidJumpForest F)
    (left right : Nat → Nat) (word : B.rows + 5 * n < 2 ^ bits)
    (rightWord : ∀ j < n, right j + 1 < 2 ^ bits)
    (remaining : Nat) {i : Nat} (ends : i + remaining = n) (real : 0 < i) {s : State M}
    (pc : s.pc = 0) (cursor : Cursor B i s) (src : Sources B F left right s.data)
    (written : ∀ j < i, Written B j (reference F valid left right j) s.data) :
    ∃ t work, work ≤ 113 * remaining + 2 ∧ run (loopCode wide) input work s = some ⟨t, work⟩ ∧
      (∀ j < n, Written B j (reference F valid left right j) t.data) ∧
      (∀ addr, addr < B.rows + 5 * i ∨ B.rows + 5 * n ≤ addr → t.data[addr]? = s.data[addr]?) := by
  induction remaining generalizing i s with
  | zero =>
    have done : i = n := by omega
    obtain ⟨t, guard, last, _, same⟩ := step_branchLt_false (input := input) (code := loopCode wide)
      (s := s) (x := 0) (y := 1) (yesPC := 1) (noPC := tailPC (hi := hi) (hw := hw) wide + 3)
      (by rw [pc]; exact fetchHead wide) (by rw [cursor.count, cursor.index, done]; exact Nat.le_refl _) (by rw [size]; omega)
    have halt := step_halt_at (input := input) (s := t) (by rw [last]; exact (fetchTail wide 3).trans rfl)
    refine ⟨t, 2, by omega, (Steps.cons guard (.zero t)).halts halt, ?_, fun addr _ => by rw [same]⟩
    intro j h
    rw [same]; exact written j (by omega)
  | succ rem ih =>
    have inside : i < n := by omega
    have inF : i < F.size := by rw [src.size]; exact inside
    have earlier := parent_before F valid real inF
    let row := reference F valid left right (F.parentOf i)
    obtain ⟨a, wa, ca, ranA, atZero, cursorA, filled, frameA⟩ :=
      stepRow wide input pc cursor src inside word rightWord row (written _ earlier)
    have model : reference F valid left right i = nextRow n (F.depthOf i) (left i) (right i)
        (left (F.parentOf i)) (right (F.parentOf i)) row.birthLeft row.birthRight := by
      rw [reference_step F valid left right real inF, src.size]
    have writtenA (j : Nat) (h : j < i + 1) : Written B j (reference F valid left right j) a.data := by
      by_cases same : j = i
      · subst j; rw [model]; exact filled
      · have before : j < i := by omega
        exact written_keep (written j before) (fun addr lo hi => frameA addr (Or.inl (by omega)))
    have srcA := sources_keep src (fun addr before => frameA addr (Or.inl (by omega)))
    obtain ⟨t, wb, cb, ranB, all, frameB⟩ :=
      ih (i := i+1) (s := a) (by omega) (by omega) atZero cursorA srcA writtenA
    refine ⟨t, wa + wb, by omega, ranA.thenRun ranB, all, ?_⟩
    intro addr outside
    rw [frameB addr (by rcases outside with h | h; exact Or.inl (by omega); exact Or.inr h)]
    exact frameA addr (by rcases outside with h | h; exact Or.inl h; exact Or.inr (by omega))

private def initialCursor (wide : 4 < 2 ^ bits) : Phase M :=
  RamLayoutStraight.phase [RamLayoutStraight.Op.constant 0 (⟨1, by omega⟩ : Word bits)]

def buildPhase (wide : 4 < 2 ^ bits) : Phase M :=
  (rootPhase wide).link ((initialCursor wide).link (loopPhase wide))

/-- The actual RAM program initializes row zero and fills all later rows
    on the same execution. The cost includes the initialization, guards,
    row comparisons, record stores and cursor updates. -/
theorem run_build (wide : 4 < 2 ^ bits) (input : Input M) (s : State M)
    {n : Nat} {B : Banks n workCap} (count : (reg s 1).val = n)
    (directory : (reg s 14).val = B.descriptor)
    (pos : 0 < n) (word : B.rows + 5 * n < 2 ^ bits)
    {F : JumpForest} {left right : Nat → Nat} (src : Sources B F left right s.data)
    (rightWord : ∀ j < n, right j + 1 < 2 ^ bits) :
    ∃ t work states, work ≤ 113 * n + 29 ∧
      run (buildPhase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ j < n, Written B j (reference F src.records.valid left right j) t.data) ∧
      (∀ addr, addr < B.rows ∨ B.rows + 5 * n ≤ addr → t.data[addr]? = s.data[addr]?) := by
  obtain ⟨a, _, rootRun, _, _, cA, rowZero, frameA⟩ :=
    run_root wide input s pos word count directory src.dirRows
  let I : RamLayoutStraight.Image := ⟨fun r => (reg a r).val, fun x => (a.data[x]?).map Fin.val⟩
  obtain ⟨b, _, seed, _, _, view⟩ := RamLayoutStraight.run_phase input a
    [RamLayoutStraight.Op.constant 0 (⟨1, by omega⟩ : Word bits)] (I := I)
    ⟨fun _ => rfl, fun _ => rfl⟩ (by exact ⟨True.intro, True.intro⟩)
  have dataB : b.data = a.data := by
    apply Array.ext_getElem?
    intro addr
    exact Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h) (view.2 addr)
  have cB : Cursor B 1 b := by
    constructor
    · rw [view.1]; rfl
    · rw [view.1]; exact cA.count
    · rw [view.1]; exact cA.descriptor
  have sourceB : Sources B F left right (Phase.initial b).data := by
    rw [Phase.initial_data, dataB]
    exact sources_keep src (fun addr h => frameA addr (Or.inl h))
  have initial (j : Nat) (h : j < 1) : Written B j (reference F src.records.valid left right j) (Phase.initial b).data := by
    have eq : j = 0 := by omega
    subst j
    rw [Phase.initial_data, dataB, reference_zero, src.size]
    exact rowZero
  obtain ⟨c, wc, cost, scan, filled, frameC⟩ := run_loop wide input src.records.valid left right word rightWord
    (n-1) (i := 1) (s := Phase.initial b) (by omega) (by decide : 0 < 1) rfl
    ⟨cB.index, cB.count, cB.descriptor⟩ sourceB initial
  let last := loopPhase (hi := hi) (hw := hw) wide
  obtain ⟨d, _, _, dataD, tail, _, _⟩ := run_linked_pair (initialCursor (hi := hi) (hw := hw) wide)
    last.code (Nat.zero_lt_of_lt last.haltFits) seed scan
  let suffix := (initialCursor (hi := hi) (hw := hw) wide).link last
  obtain ⟨t, states, _, data, ran, trace, peak⟩ := run_linked_pair (rootPhase (hi := hi) (hw := hw) wide)
    suffix.code (Nat.zero_lt_of_lt suffix.haltFits) rootRun tail
  refine ⟨t, 25 + (2 + wc), states, by omega, ran, trace, peak, ?_, ?_⟩
  · rw [data, dataD]; exact filled
  · intro addr outside
    rw [data, dataD, frameC addr (by rcases outside with h | h; exact Or.inl (by omega); exact Or.inr h),
      Phase.initial_data, dataB]
    exact frameA addr (by rcases outside with h | h; exact Or.inl h; exact Or.inr (by omega))

end PaperB.StaticLookup.RamEndpointScan
