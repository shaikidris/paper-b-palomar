module

public import PaperB.RamSampledJumpTable
public import PaperB.RamLadderPacked

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamBoundaryLevel

open LabelledQuotient LadderHeights
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (sub_val_exact)
open RamLadder (atCell placedTwo index_cell_read)

variable {bits inputCap workCap N length width slots arenaCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw
local notation "blocks" => blockCount length width

/-- The skew-jump construction and the static index use the same vertex
    IDs, depths and parent edges. -/
structure JumpTree (F : JumpForest) (parent : Fin N → Fin N) (depth : Fin N → Nat) : Prop where
  size : F.size = N
  parents : ∀ v : Fin N, F.parentOf v.val = (parent v).val
  depths : ∀ v : Fin N, F.depthOf v.val = depth v

private theorem JumpTree.ancestor {F : JumpForest} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (same : JumpTree F parent depth) {x v : Fin N} (reach : IsAncestor F x.val v.val) :
    IsForestAncestor parent x v := by
  obtain ⟨k, path⟩ := reach
  induction k generalizing v with
  | zero =>
    have eq : v = x := Fin.ext path
    rw [eq]
    exact .refl
  | succ k ih =>
    rw [JumpForest.iterParent, same.parents v] at path
    exact .step v (ih path)

theorem JumpTree.cell_exact {F : JumpForest} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (same : JumpTree F parent depth) (valid : ValidJumpForest F) (v : Fin N) (k : Nat)
    (fits : 2 ^ k ≤ depth v) :
    ∃ x : Fin N, SampledJumpRow.cell F v.val k = x.val ∧
      IsForestAncestor parent x v ∧ depth x + 2 ^ k = depth v := by
  have source : v.val < F.size := by rw [same.size]; exact v.isLt
  obtain ⟨within, ancestor, d⟩ := valid.ancestorAtDepth_spec source
    (Nat.sub_le (F.depthOf v.val) (2 ^ k))
  let x : Fin N := ⟨F.ancestorAtDepth v.val (F.depthOf v.val - 2 ^ k), same.size ▸ within⟩
  refine ⟨x, ?_, same.ancestor ancestor, ?_⟩
  · unfold SampledJumpRow.cell
    rw [ite_eq_left (by rw [same.depths]; exact fits)]
  · rw [← same.depths x, ← same.depths v]
    change F.depthOf (F.ancestorAtDepth v.val (F.depthOf v.val - 2 ^ k)) + 2 ^ k = F.depthOf v.val
    rw [d, Nat.sub_add_cancel (by rw [same.depths]; exact fits)]

/-- All addresses used in a boundary jump refer to this one immutable
    payload. The logarithm domain need only extend to the tree size. -/
structure Tables {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (input : Input M) (J : SampledJumpTable.Banks length width slots N arenaCap)
    (nonempty : 0 < length) (positive : 0 < width) (tour : EulerColumns root parent length)
    (F : JumpForest) (B : RamLadder.RowBanks N arenaCap) (order : Order root parent)
    (visitBase logBase depthBase bottomBase : Nat) : Prop where
  model : JumpTree F parent depth
  forest : ValidJumpForest F
  enoughSlots : OracleContract.L N ≤ slots
  visits : ∀ i, atCell input.words (visitBase + i.val) (tour.vertex i).val
  log : ∀ d < N, atCell input.words (logBase + d) d.log2
  jumps : SampledJumpTable.Payload J nonempty positive F tour.vertex input
  ladder : RamLadder.LadderPayload (depth := depth) B order bottomBase depthBase input.words

/-- A verified miss is at a strictly smaller level than the block
    start. Pass block start and block ID in registers 11 and 12. Read
    one logarithm and one jump, leaving the jump destination in register
    3 for the ladder. Registers 0, 1, 2 and 4 keep its other arguments. -/
def prepareCode : Program M :=
  #[.add 3 8 11, .loadInput 3 3, .add 5 1 3, .loadInput 5 5, .sub 5 5 4,
    .add 5 10 5, .loadInput 5 5, .add 6 9 12, .loadInput 6 6,
    .add 3 6 5, .loadInput 3 3, .halt]

def preparePhase : Phase M :=
  Phase.ofLast (prepareCode (hi := hi) (hw := hw)) 11 rfl rfl rfl

structure BoundaryArgs (visitBase depthBase logBase jumpDirectory first k h : Nat) (s : State M) : Prop where
  visits : (reg s 8).val = visitBase
  depth : (reg s 1).val = depthBase
  logs : (reg s 10).val = logBase
  jumps : (reg s 9).val = jumpDirectory
  first : (reg s 11).val = first
  block : (reg s 12).val = k
  level : (reg s 4).val = h

private theorem run_prepare (input : Input M) (s : State M)
    {visitBase depthBase logBase jumpDirectory first k h sample d row answer : Nat}
    (args : BoundaryArgs visitBase depthBase logBase jumpDirectory first k h s)
    (before : h < d)
    (visitCell : atCell input.words (visitBase + first) sample)
    (depthCell : atCell input.words (depthBase + sample) d)
    (logCell : atCell input.words (logBase + (d - h)) (d - h).log2)
    (directoryCell : atCell input.words (jumpDirectory + k) row)
    (jumpCell : atCell input.words (row + (d - h).log2) answer) :
    ∃ t, run (preparePhase (hi := hi) (hw := hw)).code input 12 (Phase.initial s) = some ⟨t, 12⟩ ∧
      (reg t 3).val = answer ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 3 → r ≠ 5 → r ≠ 6 → reg t r = reg s r) := by
  let code := prepareCode (hi := hi) (hw := hw)
  let s0 := Phase.initial s
  have size : code.size = 12 := rfl
  have p0 : Placed code 0 (indexedInputRead 3 8 11) := placedTwo rfl rfl
  obtain ⟨a, visit, apc, aSample, keepA, dataA⟩ := index_cell_read input (s := s0) p0 rfl
    (by rw [size]; decide) args.visits args.first visitCell
  have p2 : Placed code 2 (indexedInputRead 5 1 3) := placedTwo rfl rfl
  obtain ⟨b, high, bpc, bDepth, keepB, dataB⟩ := index_cell_read input p2 apc (by rw [size]; decide)
    (by rw [keepA 1 (by decide : (1 : Fin 15) ≠ 3)]; exact args.depth) aSample depthCell
  obtain ⟨c, sub, cpc, raw, keepC, dataC⟩ := step_sub_at (input := input) (code := code) (s := b)
    (dst := 5) (lhs := 5) (rhs := 4) (by rw [bpc]; rfl) (by rw [bpc, size]; decide)
  have levelB : (reg b 4).val = h := by
    rw [keepB 4 (by decide : (4 : Fin 15) ≠ 5), keepA 4 (by decide : (4 : Fin 15) ≠ 3)]
    exact args.level
  have delta : (reg c 5).val = d - h := by
    rw [raw, sub_val_exact (by rw [bDepth, levelB]; exact Nat.le_of_lt before), bDepth, levelB]
  have cKeep (r : Fin 15) (not3 : r ≠ 3) (not5 : r ≠ 5) : reg c r = reg s r := by
    rw [keepC r not5, keepB r not5, keepA r not3]
    rfl
  have p5 : Placed code 5 (indexedInputRead 5 10 5) := placedTwo rfl rfl
  obtain ⟨e, logarithm, epc, exponent, keepE, dataE⟩ := index_cell_read input p5 (by rw [cpc, bpc])
    (by rw [size]; decide) (by rw [cKeep 10 (by decide) (by decide), args.logs]) delta logCell
  have p7 : Placed code 7 (indexedInputRead 6 9 12) := placedTwo rfl rfl
  obtain ⟨f, directory, fpc, pointer, keepF, dataF⟩ := index_cell_read input p7 epc (by rw [size]; decide)
    (by rw [keepE 9 (by decide : (9 : Fin 15) ≠ 5), cKeep 9 (by decide) (by decide), args.jumps])
    (by rw [keepE 12 (by decide : (12 : Fin 15) ≠ 5), cKeep 12 (by decide) (by decide), args.block])
    directoryCell
  have p9 : Placed code 9 (indexedInputRead 3 6 5) := placedTwo rfl rfl
  obtain ⟨t, jump, tpc, answer, keepT, dataT⟩ := index_cell_read input p9 fpc (by rw [size]; decide)
    pointer (by rw [keepF 5 (by decide : (5 : Fin 15) ≠ 6), exponent]) jumpCell
  have path : Steps code input 11 s0 t :=
    (((visit.append high).append (.cons sub (.zero c))).append logarithm).append directory |>.append jump
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  refine ⟨t, path.halts halt, answer, dataT.trans (dataF.trans (dataE.trans (dataC.trans
    (dataB.trans dataA)))), ?_⟩
  intro r not3 not5 not6
  rw [keepT r not3, keepF r not6, keepE r not5, cKeep r not3 not5]


/-- One packed jump and one bounded ladder read give the ancestor of a
    block's start at the requested shallower level. -/
def queryPhase : Phase M :=
  (preparePhase (hi := hi) (hw := hw)).link (RamLadder.lookupPhase (hi := hi) (hw := hw))

theorem run_boundary (input : Input M) {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} {order : Order root parent} {tour : EulerColumns root parent length}
    {F : JumpForest} {visitBase logBase bottomBase depthBase : Nat}
    {J : SampledJumpTable.Banks length width slots N arenaCap} {B : RamLadder.RowBanks N arenaCap}
    {positive : 0 < width} {nonempty : 0 < length}
    (tree : ValidDepthTree root parent depth)
    (T : Tables (depth := depth) input J nonempty positive tour F B order visitBase logBase depthBase bottomBase)
    (j : Fin blocks) (level : Nat)
    (miss : level < depth (tour.vertex ((uniformPartition length width positive nonempty).firstPosition j)))
    (s : State M)
    (args : BoundaryArgs visitBase depthBase logBase J.directory
      ((uniformPartition length width positive nonempty).firstPosition j).val j.val level s)
    (directory : (reg s 0).val = B.directory)
    (bottom : (reg s 2).val = bottomBase) :
    let sample := tour.vertex ((uniformPartition length width positive nonempty).firstPosition j)
    ∃ t states x, run (queryPhase (hi := hi) (hw := hw)).code input 22
        (Phase.initial s) = some ⟨t, 22⟩ ∧
      SuccessfulTrace (queryPhase (hi := hi) (hw := hw)).code input (Phase.initial s)
        states ⟨t, 22⟩ ∧ tracePeakWords input states = footprint M ∧
      (reg t 3).val = x.val ∧ IsForestAncestor parent x sample ∧ depth x = level ∧ t.data = s.data := by
  intro sample
  let p := (uniformPartition length width positive nonempty).firstPosition j
  let delta := depth sample - level
  let k := delta.log2
  change level < depth sample at miss
  have nonzero : delta ≠ 0 := by dsimp only [delta]; omega
  have boundD : depth sample < N :=
    Nat.lt_of_le_of_lt (ExtendedLadder.depth_le_rank tree order sample) (order.rank sample).isLt
  have logFits : delta < N := by dsimp only [delta]; omega
  have powerN : N < 2 ^ OracleContract.L N := by
    unfold OracleContract.L
    exact Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_log2_self
  have available : k < slots :=
    Nat.lt_of_lt_of_le ((Nat.log2_lt nonzero).mpr (Nat.lt_trans logFits powerN)) T.enoughSlots
  have enough : 2 ^ k ≤ delta := Nat.log2_self_le nonzero
  have gap : delta < 2 ^ k * 2 := by
    have lim := (Nat.log2_lt nonzero).mp (Nat.lt_succ_self k)
    rwa [Nat.pow_succ] at lim
  obtain ⟨w, cell, reaches, wDepth⟩ :=
    T.model.cell_exact T.forest sample k (Nat.le_trans enough (Nat.sub_le _ _))
  have before : level ≤ depth w := by dsimp only [delta] at enough; omega
  have within : depth w - level ≤ depth sample - depth w := by dsimp only [delta] at gap enough; omega
  have sampled : atCell input.words (J.rowAt j.val + k) w.val := by
    have stored := T.jumps.rows j k available
    have storedAt : atCell input.words (J.rowAt j.val + k) (SampledJumpRow.cell F sample.val k) := by
      simpa only [atCell, sample, BlockPartition.firstPosition, uniformPartition, Array.getElem_ofFn,
        SampledJumpTable.Banks.samplePos] using stored
    rw [cell] at storedAt
    exact storedAt
  obtain ⟨a, prepared, anchor, dataA, keepA⟩ :=
    run_prepare input s args miss (T.visits p) (T.ladder.depthCell sample) (T.log delta logFits)
      (T.jumps.directory j) sampled
  obtain ⟨b, x, lookup, found, ancestor, levelEq, dataB, _⟩ :=
    RamLadder.run_ladderLookup input tree T.ladder reaches level before within a
      (by rw [keepA 0 (by decide) (by decide) (by decide), directory])
      (by rw [keepA 1 (by decide) (by decide) (by decide), args.depth])
      (by rw [keepA 2 (by decide) (by decide) (by decide), bottom])
      anchor (by rw [keepA 4 (by decide) (by decide) (by decide), args.level])
  let tail := RamLadder.lookupPhase (hi := hi) (hw := hw)
  obtain ⟨t, states, regs, dataT, ran, trace, peak⟩ :=
    run_linked_pair (preparePhase (hi := hi) (hw := hw)) tail.code
      (Nat.zero_lt_of_lt tail.haltFits) prepared lookup
  have regEq : reg t 3 = reg b 3 := by
    change t.regs[3]'(by rw [t.regs_size]; change 3 < 15; decide) = b.regs[3]'(by rw [b.regs_size]; change 3 < 15; decide)
    simp only [regs]
  exact ⟨t, states, x, ran, trace, peak, (congrArg Fin.val regEq).trans found,
    ancestor.trans reaches, levelEq, dataT.trans (dataB.trans dataA)⟩

end PaperB.StaticLookup.RamBoundaryLevel
