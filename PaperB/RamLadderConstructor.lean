module

public import PaperB.RamLadderOuter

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
open RamForestProgram.Sweep (step_mov_at sub_val_exact)

/-- Put the directory immediately after the child column, then reserve
    two cells per vertex for the extended rows. -/
def contiguousOutput {N workCap : Nat} (B : Banks N workCap) (arena : B.childBase + 4 * N ≤ workCap) :
    RowBanks N workCap where
  directory := B.childBase + N
  base := B.childBase + 2 * N
  directoryBefore := by omega
  storageFits := by omega

variable {bits inputCap workCap N : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def rowSetupCode : Program M :=
  #[.sub 6 4 3, .add 0 4 6, .add 9 0 6, .mov 8 5, .halt]

private def rowSetupPhase : Phase M :=
  Phase.ofLast (rowSetupCode (hi := hi) (hw := hw)) 4 rfl rfl rfl

private theorem run_rowSetup (input : Input M) {B : Banks N workCap}
    (arena : B.childBase + 4 * N ≤ workCap) (word : B.childBase + 4 * N < 2 ^ bits)
    (contiguous : B.childBase = B.bottomBase + N)
    {root : Fin N} (s : State M) (sources : BasesAt B s)
    (zero : (reg s 5).val = 0) (one : (reg s 7).val = 1) (rootWord : (reg s 14).val = root.val) :
    ∃ t, run (rowSetupPhase (hi := hi) (hw := hw)).code input 5 (Phase.initial s) = some ⟨t, 5⟩ ∧
      ScanRegisters B (contiguousOutput B arena) root t ∧
      (reg t 8).val = 0 ∧ (reg t 9).val = (contiguousOutput B arena).base ∧ t.data = s.data := by
  let code := rowSetupCode (hi := hi) (hw := hw)
  let s0 := Phase.initial s
  obtain ⟨a, subtract, apc, difference, keepA, dataA⟩ :=
    step_sub_at (input := input) (code := code) (s := s0) (dst := 6) (lhs := 4) (rhs := 3)
      rfl (by change 1 < 5; decide)
  have compare : (reg s0 3).val ≤ (reg s0 4).val := by
    change (reg s 3).val ≤ (reg s 4).val
    rw [sources.bottomBase, sources.childBase, contiguous]
    omega
  have sizeA : (reg a 6).val = N := by
    rw [difference, sub_val_exact compare]
    change (reg s 4).val - (reg s 3).val = N
    rw [sources.childBase, sources.bottomBase, contiguous]
    omega
  obtain ⟨b, countDir, bpc, dir, keepB, dataB⟩ :=
    addValAt input (s := a) (entry := 1) (x := B.childBase) (y := N) apc
      (code := code) (dst := 0) (lhs := 4) (rhs := 6) rfl (by change 2 < 5; decide)
      (by rw [keepA 4 (by decide : (4 : Fin 15) ≠ 6), show reg s0 4 = reg s 4 by rfl, sources.childBase])
      sizeA (by omega)
  obtain ⟨c, countRows, cpc, row, keepC, dataC⟩ :=
    addValAt input (s := b) (entry := 2) (x := B.childBase + N) (y := N) bpc
      (code := code) (dst := 9) (lhs := 0) (rhs := 6) rfl (by change 3 < 5; decide)
      dir (by rw [keepB 6 (by decide), sizeA]) (by omega)
  obtain ⟨t, reset, tpc, setZero, keepT, dataT⟩ :=
    step_mov_at (input := input) (code := code) (s := c) (d := 8) (src := 5)
      (by rw [cpc]; rfl) (by rw [cpc]; change 4 < 5; decide)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc, cpc]; rfl)
  have path : Steps code input 4 s0 t :=
    ((Steps.cons subtract (.zero a)).append countDir |>.append countRows).append (.cons reset (.zero t))
  have keep (r : Fin 15) (not0 : r ≠ 0) (not6 : r ≠ 6) (not8 : r ≠ 8) (not9 : r ≠ 9) :
      reg t r = reg s r := by rw [keepT r not8, keepC r not9, keepB r not0, keepA r not6]; rfl
  refine ⟨t, path.halts halt, ?_, ?_, ?_, dataT.trans (dataC.trans (dataB.trans dataA))⟩
  · constructor
    · rw [keepT 0 (by decide), keepC 0 (by decide), dir]
      rfl
    · rw [keep 1 (by decide) (by decide) (by decide) (by decide), sources.parentBase]
    · rw [keep 2 (by decide) (by decide) (by decide) (by decide), sources.depthBase]
    · rw [keep 3 (by decide) (by decide) (by decide) (by decide), sources.bottomBase]
    · rw [keep 4 (by decide) (by decide) (by decide) (by decide), sources.childBase]
    · rw [keep 5 (by decide) (by decide) (by decide) (by decide), zero]
    · rw [keepT 6 (by decide), keepC 6 (by decide), keepB 6 (by decide), sizeA]
    · rw [keep 7 (by decide) (by decide) (by decide) (by decide), one]
    · rw [keep 14 (by decide) (by decide) (by decide) (by decide), rootWord]
  · rw [setZero, keepC 5 (by decide), keepB 5 (by decide), keepA 5 (by decide : (5 : Fin 15) ≠ 6)]
    exact zero
  · rw [keepT 9 (by decide), row]
    change B.childBase + N + N = B.childBase + 2 * N
    omega

private def setupAndScanPhase : Phase M :=
  (rowSetupPhase (hi := hi) (hw := hw)).link (packedScanPhase (hi := hi) (hw := hw))

/-- Complete packed ladder construction from parent-first tree records.
    The output columns are bottom, preferred child (scratch), directory
    and rows. The latter two start after the existing height sweep. -/
def ladderBuildPhase : Phase M :=
  (heightPhase (hi := hi) (hw := hw)).link (setupAndScanPhase (hi := hi) (hw := hw))

private theorem reg_congr {s t : State M} (same : s.regs = t.regs) (r : Fin 15) :
    reg s r = reg t r := by
  change s.regs[r.val]'(by rw [s.regs_size]; exact r.isLt) =
    t.regs[r.val]'(by rw [t.regs_size]; exact r.isLt)
  simp only [same]

/-- One fixed program builds the completed ladder data from the
    packed source columns. The same execution certifies both the
    linear work bound and its final retained-prefix interface. -/
theorem run_ladderBuild (input : Input M) {B : Banks N workCap} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} {order : Order root parent}
    (valid : ValidDepthTree root parent depth)
    (arena : B.childBase + 4 * N ≤ workCap) (word : B.childBase + 4 * N < 2 ^ bits)
    (contiguous : B.childBase = B.bottomBase + N) (s : State M) (bases : BasesAt B s)
    (count : (reg s 6).val = N) (zero : (reg s 5).val = 0) (one : (reg s 7).val = 1)
    (rootWord : (reg s 14).val = root.val) (start : (reg s 8).val = 0)
    (source : TreeAt B root parent depth order s.data) :
    let O := contiguousOutput B arena
    ∃ t work states, work ≤ 67 * N + 11 ∧
      run (ladderBuildPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (ladderBuildPhase (hi := hi) (hw := hw)).code input
        (Phase.initial s) states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (reg t 9).val = O.base + packedOffset root parent (build order depth) depth N ∧
      LadderPayload (depth := depth) O order B.bottomBase B.depthBase t.data ∧
      (∀ addr, addr < B.bottomBase ∨ O.base + 2 * N ≤ addr → t.data[addr]? = s.data[addr]?) := by
  intro O
  obtain ⟨a, heightWork, _, heightBound, heightRun, _, _, heights, treeA, keepData, stable⟩ :=
    run_heightPhase input valid s bases count zero one rootWord start source
  have basesA : BasesAt B a := {
    rankBase := by rw [stable 0 (by decide) (by decide), bases.rankBase]
    parentBase := by rw [stable 1 (by decide) (by decide), bases.parentBase]
    depthBase := by rw [stable 2 (by decide) (by decide), bases.depthBase]
    bottomBase := by rw [stable 3 (by decide) (by decide), bases.bottomBase]
    childBase := by rw [stable 4 (by decide) (by decide), bases.childBase] }
  obtain ⟨b, setupRun, configured, cursor, rowStart, same⟩ :=
    run_rowSetup input arena word contiguous a basesA
      (by rw [stable 5 (by decide) (by decide), zero])
      (by rw [stable 7 (by decide) (by decide), one])
      (by rw [stable 14 (by decide) (by decide), rootWord])
  have room : ScanSpace (bits := bits) B O := by
    constructor
    · change B.childBase + N ≤ B.childBase + N
      exact Nat.le_refl _
    · change B.childBase + 2 * N + 2 * N < 2 ^ bits
      omega
  obtain ⟨c, scanWork, _, scanBound, scanRun, _, _, endPtr, packed, outside⟩ :=
    run_packedScan input valid room b configured cursor rowStart
      (by rw [same]; exact treeA) (by rw [same]; exact heights)
  let last := packedScanPhase (hi := hi) (hw := hw)
  obtain ⟨u, _, regsU, dataU, runU, _, _⟩ := run_linked_pair
    (rowSetupPhase (hi := hi) (hw := hw)) last.code (Nat.zero_lt_of_lt last.haltFits) setupRun scanRun
  let suffix := setupAndScanPhase (hi := hi) (hw := hw)
  obtain ⟨t, states, regsT, dataT, runT, traceT, peakT⟩ := run_linked_pair
    (heightPhase (hi := hi) (hw := hw)) suffix.code (Nat.zero_lt_of_lt suffix.haltFits) heightRun runU
  refine ⟨t, heightWork + (5 + scanWork), states, by omega, runT, traceT, peakT, ?_, ?_, ?_⟩
  · rw [reg_congr regsT 9, reg_congr regsU 9, endPtr]
  · rw [dataT, dataU]
    exact packed
  · intro addr other
    have baseFit := B.bottomBefore
    have separated := O.directoryBefore
    have order : B.childBase + N ≤ O.directory := room.afterSource
    have out : OutsidePacked O addr := by
      rcases other with small | large
      · exact Or.inl (by omega)
      · exact Or.inr large
    have keep : OutsideRows B addr := by
      rcases other with small | large
      · exact ⟨Or.inl small, Or.inl (by omega)⟩
      · exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    rw [dataT, dataU, outside addr out, same, keepData addr keep]

end PaperB.StaticLookup.RamLadder
