module

public import PaperB.RamLevelHeader
public import PaperB.RamLevelQuery
public import PaperB.RamEulerLCA
public import PaperB.RamPackedLevelTable

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamLevelSeal

open LabelledQuotient LadderHeights ExtendedLadder
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamStaticEulerSeal (prefixInput prefix_read)

variable {bits inputCap workCap N length width slots levels arenaCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw
local notation "blocks" => blockCount length width

/-- The static level-ancestor reader shares the Euler and tree columns
    with LCA. The twelve-word header follows all of its live banks. -/
structure Banks (N length width slots levels arenaCap : Nat) where
  header : Nat
  firstBase : Nat
  visitBase : Nat
  vertexDepthBase : Nat
  bottomBase : Nat
  logBase : Nat
  euler : RamStaticEulerTables.Banks length width levels arenaCap
  micro : MicroLevel.TableBuild.Banks width arenaCap
  ladder : RamLadder.RowBanks N arenaCap
  jumps : SampledJumpTable.Banks length width slots N arenaCap

def Banks.fields (B : Banks N length width slots levels arenaCap) :
    Fin 12 → Nat :=
  RamLevelQuery.descriptorWords B.firstBase (B.euler.euler.metadata.source + length)
    B.euler.euler.metadata.source B.micro.base width B.euler.euler.metadata.positionMinimum
    B.visitBase B.ladder.directory B.vertexDepthBase B.bottomBase B.logBase B.jumps.directory

/-- The completed component writes in one common arena. The jump
    model uses the same parent and depth columns as the Euler tour. -/
structure Finished {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (B : Banks N length width slots (levels + 1) arenaCap)
    (tour : EulerColumns root parent length) (order : Order root parent)
    (positive : 0 < width) (nonempty : 0 < length)
    (F : JumpForest) (data : Array (Word bits)) : Prop where
  columns : RamEulerLCA.Columns tour B.firstBase B.visitBase data
  euler : RamStaticEulerTables.Filled B.euler (fun i => depth (tour.vertex i)) positive nonempty data
  micro : MicroLevel.TableBuild.Completed B.micro (2 ^ width) data
  ladder : RamLadder.LadderPayload (depth := depth) B.ladder order B.bottomBase B.vertexDepthBase data
  jumps : SampledJumpTable.Completed B.jumps nonempty positive F tour.vertex blocks data
  logs : ∀ d < N, atCell data (B.logBase + d) d.log2
  jumpTree : RamBoundaryLevel.JumpTree F parent depth
  validJumps : ValidJumpForest F
  enoughSlots : OracleContract.L N ≤ slots

/-- Retain the used ladder rows, excluding their unused allocation
    and the construction-only cells after the other table payloads. -/
structure BelowHeader {root : Fin N} {parent : Fin N → Fin N}
    (B : Banks N length width slots levels arenaCap)
    (order : Order root parent) (depth : Fin N → Nat) : Prop where
  first : B.firstBase + N ≤ B.header
  visits : B.visitBase + length ≤ B.header
  vertexDepth : B.vertexDepthBase + N ≤ B.header
  bottom : B.bottomBase + N ≤ B.header
  log : B.logBase + N ≤ B.header
  euler : B.euler.micro.base + RamMicroMinimum.payloadWords width ≤ B.header
  micro : B.micro.base + MicroLevel.Ram.payloadWords width ≤ B.header
  ladder : B.ladder.base + packedOffset root parent (build order depth) depth N ≤ B.header
  jumps : B.jumps.rows + blocks * slots ≤ B.header

/-- The header writer preserves this prefix. Seal the resulting
    address-preserving input without assuming any query table cells. -/
def payload {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    {B : Banks N length width slots (levels + 1) arenaCap}
    {tour : EulerColumns root parent length} {order : Order root parent}
    {positive : 0 < width} {nonempty : 0 < length} {F : JumpForest}
    {before after : Array (Word bits)}
    (complete : Finished (depth := depth) B tour order positive nonempty F before)
    (below : BelowHeader B order depth)
    (fits : inputCap ≤ after.size) (limit : B.header + 12 ≤ inputCap)
    (unchanged : ∀ a < B.header, after[a]? = before[a]?)
    (written : RamLevelDescriptor.Retained after B.header B.fields) :
    RamLevelQuery.Payload (depth := depth) (prefixInput (hi := hi) (hw := hw) after fits)
      B.header tour order positive nonempty := by
  let input := prefixInput (hi := hi) (hw := hw) after fits
  have keep (a : Nat) (h : a < B.header) : input.words[a]? = before[a]? :=
    (prefix_read after fits (by omega)).trans (unchanged a h)
  have columns := complete.columns.retained B.header below.first below.visits keep
  have euler := RamStaticEulerSeal.filled_prefix complete.euler
    (retained := input.words) (fun a h => keep a (Nat.lt_of_lt_of_le h below.euler))
  have micro := complete.micro.copy_payload input (by have := below.micro; omega)
    (fun a h => keep a (Nat.lt_of_lt_of_le h below.micro))
  have jumps := complete.jumps.copy_payload input (fun a h => keep a (Nat.lt_of_lt_of_le h below.jumps))
  have ladder := complete.ladder.keep_prefix below.bottom below.vertexDepth below.ladder keep
  refine ⟨arenaCap, slots, B.firstBase, B.micro.base, B.visitBase, B.vertexDepthBase,
    B.bottomBase, B.logBase, B.euler.euler.metadata, B.ladder, B.jumps, F, columns.first,
    euler.metadata, euler.depths, micro, ⟨complete.jumpTree, complete.validJumps,
      complete.enoughSlots, columns.visit, ?_, jumps, ladder⟩, ?_⟩
  · intro d h
    unfold atCell
    rw [keep _ (by have := below.log; omega)]
    exact complete.logs d h
  · intro i
    unfold atCell
    rw [prefix_read after fits (by have := i.isLt; omega)]
    exact written i

/-- The same retained image also supplies the constant-time LCA reader.
    It reuses the first-visit, vertex, depth, and block metadata columns. -/
theorem lca_payload {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    {B : Banks N length width slots (levels + 1) arenaCap}
    {tour : EulerColumns root parent length} {order : Order root parent}
    {positive : 0 < width} {nonempty : 0 < length} {F : JumpForest}
    {before after : Array (Word bits)}
    (complete : Finished (depth := depth) B tour order positive nonempty F before)
    (below : BelowHeader B order depth)
    (fits : inputCap ≤ after.size) (limit : B.header ≤ inputCap)
    (unchanged : ∀ a < B.header, after[a]? = before[a]?)
    (levelsFit : ∀ j, 0 < j → j ≤ blocks → j.log2 < levels + 1) :
    let input := prefixInput (hi := hi) (hw := hw) after fits
    RamStaticEulerTables.QueryPayload B.euler input (fun i => depth (tour.vertex i))
      positive (Fin.pos (tour.first root)) ∧
    RamEulerLCA.Columns tour B.firstBase B.visitBase input.words := by
  intro input
  have keep (a : Nat) (h : a < B.header) : input.words[a]? = before[a]? :=
    (prefix_read after fits (Nat.lt_of_lt_of_le h limit)).trans (unchanged a h)
  have restored := RamStaticEulerSeal.filled_prefix complete.euler
    (retained := input.words) (fun a h => keep a (Nat.lt_of_lt_of_le h below.euler))
  have microFits := Nat.le_trans below.euler limit
  exact ⟨restored.query_payload (Nat.le_trans B.euler.macroBefore (by omega)) microFits levelsFit,
    complete.columns.retained B.header below.first below.visits keep⟩

/-- Write the descriptor of the completed tree banks and expose the
    payload of the constant-time query on the resulting retained image.
    The construction trace uses the same arena as the component writes. -/
theorem run_finish {buildInputCap buildWorkCap : Nat}
    {buildInputFits : buildInputCap ≤ 2 ^ bits} {buildWorkFits : buildWorkCap ≤ 2 ^ bits}
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    {B : Banks N length width slots (levels + 1) buildWorkCap}
    {tour : EulerColumns root parent length} {order : Order root parent}
    {positive : 0 < width} {nonempty : 0 < length} {F : JumpForest}
    (input : Input (layout bits buildInputCap buildWorkCap buildInputFits buildWorkFits))
    (s : State (layout bits buildInputCap buildWorkCap buildInputFits buildWorkFits))
    (complete : Finished (depth := depth) B tour order positive nonempty F s.data)
    (below : BelowHeader B order depth)
    (retain : inputCap ≤ buildWorkCap) (limit : B.header + 12 ≤ inputCap)
    (wide : B.header + 12 < 2 ^ bits)
    (address : (reg s 13).val = B.header) (one : (reg s 14).val = 1)
    (ready : ∀ i, (reg s (RamLevelDescriptor.fieldReg i)).val = B.fields i)
    (levelsFit : ∀ j, 0 < j → j ≤ blocks → j.log2 < levels + 1) :
    ∃ t states,
      run (RamLevelDescriptor.writePhase (hi := buildInputFits) (hw := buildWorkFits)).code
        input 24 (Phase.initial s) = some ⟨t, 24⟩ ∧
      SuccessfulTrace (RamLevelDescriptor.writePhase (hi := buildInputFits) (hw := buildWorkFits)).code
        input (Phase.initial s) states ⟨t, 24⟩ ∧
      tracePeakWords input states = footprint (layout bits buildInputCap buildWorkCap buildInputFits buildWorkFits) ∧
      (∀ a, a < B.header ∨ B.header + 12 ≤ a → t.data[a]? = s.data[a]?) ∧
      ∃ fits : inputCap ≤ t.data.size,
        let retained := prefixInput (hi := hi) (hw := hw) t.data fits
        Nonempty (RamLevelQuery.Payload (depth := depth) retained B.header tour order positive nonempty) ∧
        RamStaticEulerTables.QueryPayload B.euler retained (fun i => depth (tour.vertex i))
          positive (Fin.pos (tour.first root)) ∧
        RamEulerLCA.Columns tour B.firstBase B.visitBase retained.words := by
  obtain ⟨t, states, ran, trace, peak, wrote, frame, _⟩ :=
    RamLevelDescriptor.run_write input s (Nat.le_trans limit retain) wide address one ready
  have fits : inputCap ≤ t.data.size := by rw [t.data_size]; exact retain
  have unchanged (a : Nat) (h : a < B.header) := frame a (Or.inl h)
  exact ⟨t, states, ran, trace, peak, frame, fits,
    ⟨payload complete below fits limit unchanged wrote⟩,
    lca_payload complete below fits (by omega) unchanged levelsFit⟩

end PaperB.StaticLookup.RamLevelSeal
