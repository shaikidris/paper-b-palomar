module

public import PaperB.RamLevelSetup
public import PaperB.RamLevelDispatch
public import PaperB.RamEulerLocalLevel

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamLevelQuery

open LabelledQuotient LadderHeights
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLevelDescriptor (Retained)
open RamLevelSetup (agree_regs)
open RamLadder (atCell)
open MicroLevel (Latest)
open Machine (Word)

variable {bits inputCap workCap N length width : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw
local notation "blocks" => blockCount length width

/-- Shared header of the two level-ancestor paths. The arrays may share
    other parts of the retained index, such as the Euler selector. -/
def descriptorWords (first owner tourDepth localTable span lastMin visits ladder vertexDepth bottom log jump : Nat)
    (i : Fin 12) : Nat :=
  (#[first, owner, tourDepth, localTable, span, lastMin, visits, ladder, vertexDepth, bottom, log, jump])[i.val]'i.isLt

structure Payload {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (input : Input M) (header : Nat) (tour : EulerColumns root parent length)
    (order : Order root parent) (positive : 0 < width) (nonempty : 0 < length) where
  arenaCap : Nat
  slots : Nat
  firstBase : Nat
  microBase : Nat
  visitBase : Nat
  vertexDepthBase : Nat
  bottomBase : Nat
  logBase : Nat
  blockLayout : RamBlockMetadata.Banks length blocks arenaCap
  ladderBank : RamLadder.RowBanks N arenaCap
  jumpBank : SampledJumpTable.Banks length width slots N arenaCap
  forest : JumpForest
  first : ∀ x : Fin N, atCell input.words (firstBase + x.val) (tour.first x).val
  metadata : ∀ k, RamBlockMetadata.BlockPublished blockLayout (fun i => depth (tour.vertex i)) k input.words
  depths : ∀ p : Fin length, atCell input.words (blockLayout.source + p.val) (depth (tour.vertex p))
  micro : MicroLevel.Ram.Payload input microBase width
  boundary : RamBoundaryLevel.Tables (depth := depth) input jumpBank nonempty positive tour forest ladderBank
    order visitBase logBase vertexDepthBase bottomBase
  descriptor : Retained input.words header
    (descriptorWords firstBase (blockLayout.source + length) blockLayout.source microBase width blockLayout.positionMinimum
      visitBase ladderBank.directory vertexDepthBase bottomBase logBase jumpBank.directory)

private def hitQuery (wide : 11 < 2 ^ bits) : Phase M :=
  (RamLevelSetup.hitSetup (hi := hi) (hw := hw) wide).link
    (RamEulerLocalLevel.readHitPhase (hi := hi) (hw := hw) (by omega))

private def missQuery (wide : 11 < 2 ^ bits) : Phase M :=
  (RamLevelSetup.missSetup (hi := hi) (hw := hw) wide).link (RamBoundaryLevel.queryPhase (hi := hi) (hw := hw))

private def selectQuery (wide : 11 < 2 ^ bits) : Phase M :=
  RamLevelDispatch.phase (hitQuery (hi := hi) (hw := hw) wide) (missQuery (hi := hi) (hw := hw) wide)

private def localQuery (wide : 11 < 2 ^ bits) : Phase M :=
  (RamLevelSetup.localSetup (hi := hi) (hw := hw) wide).link
    (RamEulerLocalLevel.queryPhase (hi := hi) (hw := hw) (by omega))

/-- Register 3 is the query vertex and result. Register 14 is the
    requested depth and register 13 addresses the retained descriptor. -/
def queryPhase (wide : 11 < 2 ^ bits) : Phase M :=
  (localQuery (hi := hi) (hw := hw) wide).link (selectQuery (hi := hi) (hw := hw) wide)

private theorem run_hit (wide : 11 < 2 ^ bits) (input : Input M) (s : State M)
    {header lo j vertex : Nat} {fields : Fin 12 → Nat}
    (retained : Retained input.words header fields) (headerReg : (reg s 13).val = header)
    (start : (reg s 10).val = lo) (encoded : (reg s 0).val = j - lo + 1)
    (order : lo ≤ j) (visit : atCell input.words (fields 6 + j) vertex) :
    ∃ t, run (hitQuery (hi := hi) (hw := hw) wide).code input 10 (Phase.initial s) = some ⟨t, 10⟩ ∧
      (reg t 3).val = vertex ∧ t.data = s.data := by
  have pos : 1 < 2 ^ bits := by omega
  obtain ⟨a, setup, visits, keep0, keep10, dataA⟩ :=
    RamLevelSetup.run_hitSetup wide input s headerReg retained
  obtain ⟨b, read, result, dataB⟩ :=
    RamEulerLocalLevel.run_readHit pos input a order
      (by rw [keep0, encoded]) (by rw [keep10, start]) visits visit
  let right := RamEulerLocalLevel.readHitPhase (hi := hi) (hw := hw) pos
  obtain ⟨t, _, regs, data, ran, _, _⟩ := run_linked_pair
    (RamLevelSetup.hitSetup (hi := hi) (hw := hw) wide) right.code
    (Nat.zero_lt_of_lt right.haltFits) setup read
  exact ⟨t, ran, (congrArg Fin.val (agree_regs regs 3)).trans result, data.trans (dataB.trans dataA)⟩

private theorem run_miss (wide : 11 < 2 ^ bits) (input : Input M) (s : State M)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat} {order : Order root parent}
    {tour : EulerColumns root parent length} {F : JumpForest}
    {slots arenaCap : Nat} {J : SampledJumpTable.Banks length width slots N arenaCap}
    {B : RamLadder.RowBanks N arenaCap} {positive : 0 < width} {nonempty : 0 < length}
    {header h : Nat} {fields : Fin 12 → Nat}
    (tree : ValidDepthTree root parent depth)
    (tables : RamBoundaryLevel.Tables (depth := depth) input J nonempty positive tour F B order
      (fields 6) (fields 10) (fields 8) (fields 9))
    (j : Fin blocks) (low : h < depth (tour.vertex ((uniformPartition length width positive nonempty).firstPosition j)))
    (retained : Retained input.words header fields) (headerReg : (reg s 13).val = header)
    (start : (reg s 10).val = ((uniformPartition length width positive nonempty).firstPosition j).val)
    (block : (reg s 12).val = j.val) (level : (reg s 14).val = h)
    (directory : fields 7 = B.directory) (jumpDirectory : fields 11 = J.directory) :
    let sample := tour.vertex ((uniformPartition length width positive nonempty).firstPosition j)
    ∃ t x, run (missQuery (hi := hi) (hw := hw) wide).code input 44 (Phase.initial s) = some ⟨t, 44⟩ ∧
      (reg t 3).val = x.val ∧ IsForestAncestor parent x sample ∧ depth x = h ∧ t.data = s.data := by
  intro sample
  obtain ⟨a, setup, args, d, bottom, dataA⟩ :=
    RamLevelSetup.run_missSetup wide input s headerReg start block level retained
  rw [jumpDirectory] at args
  obtain ⟨b, _, x, read, _, _, result, ancestor, height, dataB⟩ :=
    RamBoundaryLevel.run_boundary input tree tables j h low a args (d.trans directory) bottom
  let right := RamBoundaryLevel.queryPhase (hi := hi) (hw := hw)
  obtain ⟨t, _, regs, data, ran, _, _⟩ := run_linked_pair
    (RamLevelSetup.missSetup (hi := hi) (hw := hw) wide) right.code
    (Nat.zero_lt_of_lt right.haltFits) setup read
  exact ⟨t, x, ran, (congrArg Fin.val (agree_regs regs 3)).trans result,
    ancestor, height, data.trans (dataB.trans dataA)⟩

/-- A query on the retained index runs one bounded local probe and the
    branch selected by its result. All reads use the same immutable
    payload and the query leaves the working arena intact. -/
theorem run_levelAncestor (wide : 11 < 2 ^ bits) (input : Input M)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat} {order : Order root parent}
    {tour : EulerColumns root parent length} {positive : 0 < width} {nonempty : 0 < length} {header : Nat}
    (tree : ValidDepthTree root parent depth)
    (T : Payload (depth := depth) input header tour order positive nonempty)
    (x : Fin N) (h : Nat) (above : h ≤ depth x)
    (hFit : h + width < 2 ^ bits) (bFit : width + width < 2 ^ bits)
    (s : State M) (vertex : (reg s 3).val = x.val) (level : (reg s 14).val = h)
    (descriptor : (reg s 13).val = header) :
    ∃ t y work states, work ≤ 103 ∧
      run (queryPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (queryPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ (reg t 3).val = y.val ∧
      IsForestAncestor parent y x ∧ depth y = h ∧ t.data = s.data := by
  let fields := descriptorWords T.firstBase (T.blockLayout.source + length) T.blockLayout.source T.microBase width
    T.blockLayout.positionMinimum T.visitBase T.ladderBank.directory T.vertexDepthBase T.bottomBase T.logBase T.jumpBank.directory
  let i := tour.first x
  let P := uniformPartition length width positive nonempty
  let k := P.owner i
  let lo := P.firstPosition k
  have localStart : lo.val = k.val * width := by
    simp only [lo, P, BlockPartition.firstPosition, uniformPartition, Array.getElem_ofFn]
  have atX : tour.vertex i = x := tour.first_at x
  obtain ⟨a, setup, owner, position, depths, micro, widthA, minA, headerA, levelA, dataA⟩ :=
    RamLevelSetup.run_localSetup wide input s descriptor vertex T.descriptor (T.first x)
  have pos : 1 < 2 ^ bits := by omega
  obtain ⟨b, localWork, _, localBound, localRun, _, _, latest, startB, blockB, headerB, levelB, dataB⟩ :=
    RamEulerLocalLevel.run_local pos input T.blockLayout (positive := positive) (nonempty := nonempty)
      (fun q => depth (tour.vertex q)) (tour.unit_steps tree) i h T.microBase
      T.metadata T.depths T.micro hFit bFit a owner position depths micro widthA minA
      ((congrArg Fin.val levelA).trans level)
  have matchAnswer := RamEulerLocalLevel.interpret_latest tree tour P i h (reg b 0).val
    (by rw [atX]; exact above) (by
      change Latest (fun j => if fit : lo.val + j < length then depth (tour.vertex ⟨lo.val + j, fit⟩) else 0)
        h (i.val - lo.val + 1) (reg b 0).val
      rwa [localStart])
  let Post (rs data : Array (Word bits)) := ∃ y : Fin N,
    atCell rs 3 y.val ∧ IsForestAncestor parent y x ∧ depth y = h ∧ data = s.data
  have memoryB := dataB.trans dataA
  have headerValue (u : State M) (frame : ∀ r : Fin 15, r ≠ 8 → reg u r = reg b r) :
      (reg u 13).val = header := by rw [frame 13 (by decide), headerB, headerA, descriptor]
  have asCell (t : State M) (y : Fin N) (out : (reg t 3).val = y.val) :
      atCell t.regs 3 y.val := by
    have fit : 3 < t.regs.size := by rw [t.regs_size]; change 3 < 15; decide
    unfold atCell
    rw [getElem?_pos t.regs 3 fit]
    exact congrArg some out
  have tested : ∃ t work, work ≤ 47 ∧
      run (selectQuery (hi := hi) (hw := hw) wide).code input work (Phase.initial b) = some ⟨t, work⟩ ∧
      Post t.regs t.data := by
    apply RamLevelDispatch.run_selected input b _ _ 44 Post
    · intro success u stable du
      rcases matchAnswer with ⟨zero, _, _⟩ | ⟨j, ordered, code, ancestor, height⟩
      · omega
      · obtain ⟨t, ran, found, dataT⟩ :=
          run_hit wide input u (fields := fields) T.descriptor (headerValue u stable)
            (by rw [stable 10 (by decide), startB, localStart]) (by rw [stable 0 (by decide), code])
            ordered (T.boundary.visits j)
        refine ⟨t, 10, by decide, ran, tour.vertex j, asCell t _ found, ?_, height,
          dataT.trans (du.trans memoryB)⟩
        rwa [atX] at ancestor
    · intro zero u stable du
      rcases matchAnswer with ⟨_, strict, transfer⟩ | ⟨j, _, code, _, _⟩
      · obtain ⟨t, y, ran, found, ancestor, height, dataT⟩ :=
          run_miss wide input u (fields := fields) tree T.boundary k strict T.descriptor (headerValue u stable)
            (by rw [stable 10 (by decide), startB, localStart]) (by rw [stable 12 (by decide), blockB])
            (by rw [stable 14 (by decide), levelB, levelA, level]) rfl rfl
        refine ⟨t, 44, by decide, ran, y, asCell t y found, ?_, height, dataT.trans (du.trans memoryB)⟩
        rw [← atX]
        exact transfer y ancestor height
      · omega
  obtain ⟨c, selectWork, branchBound, selectRun, result⟩ := tested
  let lq := RamEulerLocalLevel.queryPhase (hi := hi) (hw := hw) pos
  obtain ⟨p, _, prefixRegs, prefixData, prefixRun, _, _⟩ := run_linked_pair
    (RamLevelSetup.localSetup (hi := hi) (hw := hw) wide) lq.code
    (Nat.zero_lt_of_lt lq.haltFits) setup localRun
  have sameStart : Phase.initial p = Phase.initial b := by
    cases p
    cases b
    simp only [Phase.initial] at *
    congr
  have branch : run (selectQuery (hi := hi) (hw := hw) wide).code input selectWork
      (Phase.initial p) = some ⟨c, selectWork⟩ := by
    rw [sameStart]
    exact selectRun
  let work := selectWork
  have post := result
  let tail := selectQuery (hi := hi) (hw := hw) wide
  obtain ⟨t, states, r, data, ran, trace, peak⟩ := run_linked_pair
    (localQuery (hi := hi) (hw := hw) wide) tail.code (Nat.zero_lt_of_lt tail.haltFits) prefixRun branch
  rw [← r, ← data] at post
  obtain ⟨y, ans, ancestor, depthEq, frame⟩ := post
  have fit : 3 < t.regs.size := by rw [t.regs_size]; change 3 < 15; decide
  unfold atCell at ans
  rw [getElem?_pos t.regs 3 fit] at ans
  exact ⟨t, y, (22 + localWork) + work, states, by omega, ran, trace, peak,
    Option.some.inj ans, ancestor, depthEq, frame⟩

end PaperB.StaticLookup.RamLevelQuery
