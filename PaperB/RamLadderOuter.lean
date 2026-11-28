module

public import PaperB.RamLadderSize

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamLadder

open LabelledQuotient LadderHeights ExtendedLadder
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_branchLt_true step_branchLt_false)
open Machine (Word)

variable {bits inputCap workCap N : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def scanStart : List (Instr bits 15) := [.branchLt 8 6 1 32]
private def scanEnd : List (Instr bits 15) := [.add 8 8 7, .goto 0, .halt]

/-- Scan the vertex IDs, emitting a row only when the vertex is a head.
    The row body is inlined, and both arms advance the same scan cursor. -/
def packedScanCode : Program M :=
  (scanStart ++ headBody 1 30 ++ sizeBody 9 ++ rowBody 21 ++ scanEnd).toArray

def packedScanPhase : Phase M :=
  Phase.ofLast (packedScanCode (hi := hi) (hw := hw)) 32 rfl rfl rfl

private theorem headPlaced :
    Placed (packedScanCode (hi := hi) (hw := hw)) 1 (headBody 1 30) := by
  have h := placed_link (L := M) scanStart (headBody 1 30) (sizeBody 9 ++ rowBody 21 ++ scanEnd)
  have offset : (scanStart : List (Instr bits 15)).length = 1 := rfl
  rw [offset] at h
  simpa only [packedScanCode, List.append_assoc] using h

private theorem sizePlaced :
    Placed (packedScanCode (hi := hi) (hw := hw)) 9 (sizeBody 9) := by
  have h := placed_link (L := M) (scanStart ++ headBody 1 30) (sizeBody 9) (rowBody 21 ++ scanEnd)
  have offset : ((scanStart ++ headBody 1 30) : List (Instr bits 15)).length = 9 := rfl
  rw [offset] at h
  simpa only [packedScanCode, List.append_assoc] using h

private theorem rowPlaced :
    Placed (packedScanCode (hi := hi) (hw := hw)) 21 (rowBody 21) := by
  have h := placed_link (L := M) (scanStart ++ headBody 1 30 ++ sizeBody 9) (rowBody 21) scanEnd
  have offset : ((scanStart ++ headBody 1 30 ++ sizeBody 9) : List (Instr bits 15)).length = 21 := rfl
  rw [offset] at h
  simpa only [packedScanCode, List.append_assoc] using h

/-- The design reserves exactly two row cells per vertex after the
    directory. All prior source banks lie before the directory. -/
structure ScanSpace (B : Banks N workCap) (O : RowBanks N workCap) : Prop where
  afterSource : B.childBase + N ≤ O.directory
  pointerWord : O.base + 2 * N < 2 ^ bits

def OutsidePacked (O : RowBanks N workCap) (addr : Nat) : Prop :=
  addr < O.directory ∨ O.base + 2 * N ≤ addr

private structure PackedScanAt (B : Banks N workCap) (O : RowBanks N workCap) (root : Fin N)
    (parent : Fin N → Fin N) (depth : Fin N → Nat) (order : Order root parent)
    (cursor : Nat) (s : State M) : Prop where
  pc : s.pc = 0
  regs : ScanRegisters B O root s
  vertex : (reg s 8).val = cursor
  output : (reg s 9).val = O.base + packedOffset root parent (build order depth) depth cursor
  tree : TreeAt B root parent depth order s.data
  heights : RowsAt B root (build order depth) s.data
  rows : PackedRowsAt (depth := depth) O order cursor s.data

private theorem finish_iteration (input : Input M) {s : State M} {v : Fin N}
    (pc : s.pc = 30) (one : (reg s 7).val = 1) (count : (reg s 6).val = N)
    (vertex : (reg s 8).val = v.val) :
    ∃ t, Steps packedScanCode input 2 s t ∧ t.pc = 0 ∧ (reg t 8).val = v.val + 1 ∧
      (∀ r : Fin 15, r ≠ 8 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := packedScanCode (hi := hi) (hw := hw)
  have limit : N < 2 ^ bits := count ▸ (reg s 6).isLt
  obtain ⟨a, inc, apc, aVertex, keep, data⟩ :=
    addValAt input pc (code := code) (dst := 8) (lhs := 8) (rhs := 7)
      rfl (by change 31 < 33; decide) vertex one (by have := v.isLt; omega)
  let t : State M := {a with pc := 0}
  have go : step code input a = some (.next t) :=
    step_goto_at (by rw [apc]; rfl) (by change 0 < 33; decide)
  exact ⟨t, inc.append (.cons go (.zero t)), rfl, aVertex, keep, data⟩

private theorem packed_iteration (input : Input M) {B : Banks N workCap} {O : RowBanks N workCap}
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat} {order : Order root parent}
    (valid : ValidDepthTree root parent depth) (space : ScanSpace (bits := bits) B O)
    (v : Fin N) {s : State M} (old : PackedScanAt B O root parent depth order v.val s) :
    let rows := build order depth
    ∃ t ticks, ticks + 7 * packedOffset root parent rows depth v.val ≤
        26 + 7 * packedOffset root parent rows depth (v.val + 1) ∧
      Steps packedScanCode input ticks s t ∧
      PackedScanAt B O root parent depth order (v.val + 1) t ∧
      (∀ addr, OutsidePacked O addr → t.data[addr]? = s.data[addr]?) := by
  let code := packedScanCode (hi := hi) (hw := hw)
  intro rows
  have hiChild := space.afterSource
  have bBefore := B.bottomBefore
  have parentBefore := B.parentBefore
  have vFit := v.isLt
  have baseBound := O.directoryBefore
  have extend := packedOffset_succ (root := root) (parent := parent) (depth := depth) rows v
  obtain ⟨a, select, apc, keepA, dataA⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (by rw [old.pc]; rfl) (by rw [old.vertex, old.regs.count]; exact vFit)
    (by change 1 < 33; decide)
  have argsA := old.regs.keep (fun r _ => keepA r)
  have treeA : TreeAt B root parent depth order a.data := by rw [dataA]; exact old.tree
  have tableA : RowsAt B root rows a.data := by rw [dataA]; exact old.heights
  obtain ⟨b, tests, testsBound, test, bpc, keepB, dataB⟩ :=
    select_head input headPlaced apc (by change 9 < 33; decide) (by change 30 < 33; decide)
      argsA (by rw [keepA 8, old.vertex]) treeA tableA
  have bData := dataB.trans dataA
  have bFrame (r : Fin 15) (live : ScanLive r) : reg b r = reg s r := by
    rw [keepB r live, keepA r]
  have bArgs : ScanRegisters B O root b :=
    old.regs.keep (fun r h => bFrame r (h.imp (fun small => by omega) id))
  have vertexB : (reg b 8).val = v.val := by rw [bFrame 8 (by decide), old.vertex]
  let start := O.base + packedOffset root parent rows depth v.val
  let stop := O.base + packedOffset root parent rows depth (v.val + 1)
  have bOutput : (reg b 9).val = start := by rw [bFrame 9 (by decide), old.output]
  obtain ⟨e, work, bound, middle, endPC, eArgs, vertexE, outE, sourceE, tallE, packedE, eFrame⟩ :
      ∃ e work, work + 7 * packedOffset root parent rows depth v.val ≤
          23 + 7 * packedOffset root parent rows depth (v.val + 1) ∧
        Steps code input work a e ∧ e.pc = 30 ∧ ScanRegisters B O root e ∧
        (reg e 8).val = v.val ∧ (reg e 9).val = stop ∧
        TreeAt B root parent depth order e.data ∧ RowsAt B root rows e.data ∧
        PackedRowsAt (depth := depth) O order (v.val + 1) e.data ∧
        (∀ addr, OutsidePacked O addr → e.data[addr]? = s.data[addr]?) := by
    by_cases isHead : IsHead root parent rows v
    · rw [ite_eq_left isHead] at bpc extend
      have treeB : TreeAt B root parent depth order b.data := by rw [bData]; exact old.tree
      have tableB : RowsAt B root rows b.data := by rw [bData]; exact old.heights
      have fitWord : 2 * N < 2 ^ bits := by have := space.pointerWord; omega
      obtain ⟨c, sizeWork, sizeBound, sizeSteps, cpc, cBottom, cLength, keepC, dataC⟩ :=
        prepare_row input valid sizePlaced bpc (by change 21 < 33; decide)
          bArgs vertexB treeB tableB isHead fitWord
      have cData := dataC.trans bData
      have cArgs : ScanRegisters B O root c :=
        bArgs.keep (fun r h => keepC r (h.imp (fun small => by omega) id))
      have endOfRow : start + cells rows depth v = stop := by dsimp only [start, stop]; omega
      have rowRoom := packedOffset_max valid order vFit
      change packedOffset root parent rows depth (v.val + 1) ≤ 2 * N at rowRoom
      have stopRoom : stop ≤ O.base + 2 * N := by dsimp only [stop]; omega
      have startRoom : O.base ≤ start := by dsimp only [start]; omega
      have src : ParentAt B.parentBase parent c.data := by
        rw [cData]
        exact old.tree.parent
      obtain ⟨d, emit, dpc, dOutput, row, changed, keepD⟩ :=
        emit_row input rowPlaced cpc (exit := by change 30 < 33; decide) src
          (by omega) startRoom (by rw [endOfRow]; exact stopRoom)
          (by rw [endOfRow]; have := space.pointerWord; omega) cArgs.directory
          (by rw [keepC 9 (by decide), bOutput]) cBottom cLength
          cArgs.parentBase cArgs.zero cArgs.one
      have preserve (addr : Nat) (prior : addr < O.directory) : d.data[addr]? = s.data[addr]? := by
        rw [changed addr (by omega) (Or.inl (by omega)), cData]
      have sourceD : TreeAt B root parent depth order d.data :=
        old.tree.keep (fun addr lo => preserve addr (by omega))
      have tallD : RowsAt B root rows d.data := by
        constructor
        · intro x
          unfold atCell
          rw [preserve _ (by have := x.isLt; omega)]
          exact old.heights.bottom x
        · intro x
          unfold atCell
          rw [preserve _ (by have := x.isLt; omega)]
          exact old.heights.child x
      have packedD : PackedRowsAt (depth := depth) O order (v.val + 1) d.data :=
        old.rows.advance (inputCap := inputCap) (workCap := workCap) valid isHead row (fun j ne before => by
          rw [changed j ne (Or.inl before), cData])
      refine ⟨d, tests + sizeWork + (7 * cells rows depth v + 3), by omega,
        (test.append sizeSteps).append emit, dpc, ?_, ?_, dOutput.trans endOfRow,
        sourceD, tallD, packedD, ?_⟩
      · exact cArgs.keep (fun r h => keepD r (by
          rcases h with small | eq
          · exact Or.inl (by omega)
          · subst r
            exact Or.inr (by decide)))
      · rw [keepD 8 (Or.inl (by decide)), keepC 8 (by decide), vertexB]
      · intro addr stable
        rcases stable with prior | after
        · exact preserve addr prior
        · have stopFits : start + cells (build order depth) depth v ≤ O.base + 2 * N := by
            change start + cells rows depth v ≤ O.base + 2 * N
            rw [endOfRow]
            exact stopRoom
          have bFit := ((build order depth)[v.val]'v.isLt).bottom.isLt
          rw [changed addr (by omega) (Or.inr (Nat.le_trans stopFits after)), cData]
    · rw [ite_eq_right isHead] at bpc extend
      refine ⟨b, tests, by omega, test, bpc, bArgs, vertexB, ?_, ?_, ?_, ?_,
        fun addr _ => congrArg (fun data : Array (Word bits) => data[addr]?) bData⟩
      · rw [bOutput]
        dsimp only [start, stop]
        omega
      · rw [bData]
        exact old.tree
      · rw [bData]
        exact old.heights
      · rw [bData]
        exact old.rows.skip isHead
  obtain ⟨t, increment, tpc, tIndex, keepT, dataT⟩ :=
    finish_iteration input endPC eArgs.one eArgs.count vertexE
  have argsT : ScanRegisters B O root t := eArgs.keep (fun r h => keepT r (by
    intro eq
    subst r
    exact (by decide : ¬((8 : Nat) < 8 ∨ (8 : Fin 15) = 14)) h))
  refine ⟨t, 1 + work + 2, by omega, ((Steps.cons select (.zero a)).append middle).append increment,
    ⟨tpc, argsT, tIndex, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [keepT 9 (by decide), outE]
  · rw [dataT]
    exact sourceE
  · rw [dataT]
    exact tallE
  · rw [dataT]
    exact packedE
  · intro addr outside
    rw [dataT, eFrame addr outside]

private theorem finish_scan (input : Input M) {B : Banks N workCap} {O : RowBanks N workCap}
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat} {order : Order root parent}
    (valid : ValidDepthTree root parent depth) (space : ScanSpace (bits := bits) B O)
    (remaining : Nat) {cursor : Nat} (endEq : cursor + remaining = N)
    {s : State M} (old : PackedScanAt B O root parent depth order cursor s) :
    let rows := build order depth
    ∃ t work, work + 7 * packedOffset root parent rows depth cursor ≤
        26 * remaining + 7 * packedOffset root parent rows depth N + 2 ∧
      run packedScanCode input work s = some ⟨t, work⟩ ∧
      (reg t 9).val = O.base + packedOffset root parent rows depth N ∧
      LadderPayload (depth := depth) O order B.bottomBase B.depthBase t.data ∧
      (∀ addr, OutsidePacked O addr → t.data[addr]? = s.data[addr]?) := by
  intro rows
  induction remaining generalizing cursor s with
  | zero =>
    let code := packedScanCode (hi := hi) (hw := hw)
    have done : cursor = N := by omega
    obtain ⟨t, step, pc, keep, data⟩ := step_branchLt_false (input := input) (code := code) (s := s)
      (by rw [old.pc]; rfl) (by rw [old.vertex, old.regs.count, done]; exact Nat.le_refl _)
      (by change 32 < 33; decide)
    have halt : RamProgram.step code input t = some (.halted t) := step_halt_at (by rw [pc]; rfl)
    refine ⟨t, 2, by rw [done]; omega, (Steps.cons step (.zero t)).halts halt, ?_, ?_,
      fun addr _ => by rw [data]⟩
    · rw [keep 9, old.output, done]
    · rw [data]
      refine ⟨old.heights.bottom, old.tree.depth, ?_⟩
      intro a before head
      exact old.rows a (by omega) head
  | succ k ih =>
    let v : Fin N := ⟨cursor, by omega⟩
    obtain ⟨a, cost, bounded, steps, advanced, stable⟩ := packed_iteration input valid space v old
    have fits : v.val + 1 + k = N := by change cursor + 1 + k = N; omega
    obtain ⟨t, tail, tailBound, ran, out, payload, frame⟩ := ih fits advanced
    change cost + 7 * packedOffset root parent rows depth cursor ≤
      26 + 7 * packedOffset root parent rows depth (cursor + 1) at bounded
    change tail + 7 * packedOffset root parent rows depth (cursor + 1) ≤
      26 * k + 7 * packedOffset root parent rows depth N + 2 at tailBound
    exact ⟨t, cost + tail, by omega, steps.thenRun ran, out, payload,
      fun addr outside => (frame addr outside).trans (stable addr outside)⟩

/-- Complete packed row constructor from the existing tree and longest
    child columns. Its cost charges the full vertex scan and every row
    cell, including the parent read and both pointer updates. -/
theorem run_packedScan (input : Input M) {B : Banks N workCap} {O : RowBanks N workCap}
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat} {order : Order root parent}
    (valid : ValidDepthTree root parent depth) (space : ScanSpace (bits := bits) B O)
    (s : State M) (regs : ScanRegisters B O root s) (zero : (reg s 8).val = 0)
    (start : (reg s 9).val = O.base) (tree : TreeAt B root parent depth order s.data)
    (tall : RowsAt B root (build order depth) s.data) :
    ∃ t work states, work ≤ 40 * N + 2 ∧
      run (packedScanPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (packedScanPhase (hi := hi) (hw := hw)).code input
        (Phase.initial s) states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (reg t 9).val = O.base + packedOffset root parent (build order depth) depth N ∧
      LadderPayload (depth := depth) O order B.bottomBase B.depthBase t.data ∧
      (∀ addr, OutsidePacked O addr → t.data[addr]? = s.data[addr]?) := by
  have initial : PackedScanAt B O root parent depth order 0 (Phase.initial s) :=
    ⟨rfl, regs.keep (fun _ _ => rfl), zero, by
      rw [packedOffset_zero, Nat.add_zero]; exact start, tree, tall,
      fun a absurd _ => False.elim (Nat.not_lt_zero a.val absurd)⟩
  obtain ⟨t, work, count, ran, ending, payload, frame⟩ :=
    finish_scan input valid space N (Nat.zero_add _) initial
  have cells := packedOffset_max valid order (Nat.le_refl N)
  rw [packedOffset_zero] at count
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  exact ⟨t, work, states, by omega, ran, trace, trace.peak_eq,
    ending, payload, frame⟩

end PaperB.StaticLookup.RamLadder
