module

public import PaperB.RamLevelSeal
public import PaperB.RamLadderConstructor

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace PaperB.StaticLookup.RamStaticTreeBanks

open LabelledQuotient LadderHeights ExtendedLadder
open OracleContract (L)

variable {N capacity : Nat}

def tourWords (N : Nat) : Nat := 2 * N - 1

local notation "E" => tourWords N
local notation "W" => blockWidth E
local notation "K" => blockCount E W
local notation "J" => L E
local notation "D" => Nat.log2 K

/-- Addresses of the completed tree columns in the caller's prefix.
    The visit column stores the actual length, including the last
    partial block. The sampled-jump builder reads only block starts. -/
structure Source (N : Nat) where
  limit : Nat
  rank : Nat
  parent : Nat
  depth : Nat
  records : Nat
  first : Nat
  visits : Nat
  rankFit : rank + N ≤ limit
  parentFit : parent + N ≤ limit
  depthFit : depth + N ≤ limit
  recordsFit : records + 3 * N ≤ limit
  firstFit : first + N ≤ limit
  visitsFit : visits + tourWords N ≤ limit

/-- Exact endpoints for the common layout. The retained prefix stops
    before the height columns and the three mutable build controls. -/
structure Placement where
  tourDepth : Nat
  blockDesc : Nat
  macroBase : Nat
  minTable : Nat
  levelTable : Nat
  bottom : Nat
  jumpDir : Nat
  jumpRows : Nat
  log : Nat
  header : Nat
  minHeights : Nat
  minControl : Nat
  levelHeights : Nat
  levelControl : Nat
  jumpControl : Nat
  endOfArena : Nat

def placement (N start : Nat) : Placement :=
  let length := tourWords N
  let width := blockWidth length
  let blocks := blockCount length width
  let slots := L length
  let extra := blocks.log2
  let blockDesc := start + 2 * length
  let macroBase := blockDesc + 4 * blocks + 7
  let minTable := macroBase + RamMacroMinimum.payloadWords blocks (extra + 1)
  let levelTable := minTable + RamMicroMinimum.payloadWords width
  let bottom := levelTable + MicroLevel.Ram.payloadWords width
  let jumpDir := bottom + 5 * N
  let jumpRows := jumpDir + blocks
  let log := jumpRows + blocks * slots + 1
  let header := log + N
  let minHeights := header + 12
  let minControl := minHeights + width
  let levelHeights := minControl + 5
  let levelControl := levelHeights + width
  let jumpControl := levelControl + 5
  ⟨start, blockDesc, macroBase, minTable, levelTable, bottom, jumpDir, jumpRows,
    log, header, minHeights, minControl, levelHeights, levelControl, jumpControl, jumpControl + 5⟩

theorem blocks_le (pos : 0 < N) : K ≤ E := by
  have h := Nat.div_le_self (E - 1) W
  unfold blockCount
  unfold tourWords at *
  omega

theorem width_le (pos : 0 < N) : W ≤ E := by
  have ePos : 0 < E := by unfold tourWords; omega
  have logSmall := Nat.log2_le_self (E + 1)
  unfold blockWidth OracleContract.L
  omega

theorem paddedVisits_le (pos : 0 < N) : K * W ≤ 2 * E := by
  have full := Nat.div_mul_le_self (E - 1) W
  have size := width_le pos
  have ePos : 0 < E := by unfold tourWords; omega
  simp only [blockCount, Nat.add_mul, Nat.one_mul]
  omega

theorem logLevels_fit (pos : 0 < N) : D + 1 ≤ J := by
  have h := blocks_le pos
  have power := Nat.log2_self_le (show K ≠ 0 by simp [blockCount])
  unfold OracleContract.L
  have log := (Nat.le_log2 (show E + 1 ≠ 0 by omega)).mpr (Nat.le_trans power (by omega))
  omega

theorem levels_cover {j : Nat} (nonzero : 0 < j) (inside : j ≤ K) : j.log2 < D + 1 := by
  have power := Nat.log2_self_le (Nat.ne_of_gt nonzero)
  exact Nat.lt_succ_of_le ((Nat.le_log2 (show K ≠ 0 by omega)).mpr (Nat.le_trans power inside))

theorem slots_cover (pos : 0 < N) : L N ≤ J := by
  have eSize : N ≤ E := by unfold tourWords; omega
  have power := Nat.log2_self_le (show N + 1 ≠ 0 by omega)
  unfold OracleContract.L
  exact Nat.succ_le_succ ((Nat.le_log2 (show E + 1 ≠ 0 by omega)).mpr
    (Nat.le_trans power (Nat.add_le_add_right eSize 1)))

theorem macroWords_le (pos : 0 < N) :
    RamMacroMinimum.payloadWords K (D + 1) ≤ 22 * (E + 1) :=
  RamMacroMinimum.payloadWords_le E (SparseMinimumTable.build (fun _ : Fin K => 0) D)
    (Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _))) (blocks_le pos) (logLevels_fit pos)

/-- All allocations following the input columns are linear, including
    the final partial block, both shape tables and construction scratch. -/
theorem arena_le (pos : 0 < N) (start : Nat) :
    (placement N start).endOfArena ≤ start + 750 * (N + 1) := by
  have blocks := blocks_le pos
  have width := width_le pos
  have macroBase := macroWords_le pos
  have microMin := RamMicroMinimum.payloadWords_le E
  have microLevel := MicroLevel.Ram.payloadWords_le E
  have jumps := SampledJumpTable.table_words_bound E
  have tour : E + 1 = 2 * N := by unfold tourWords; omega
  simp only [placement]
  omega

def ladderBanks (S : Source N) (room : (placement N S.limit).endOfArena ≤ capacity) :
    RamLadder.Banks N capacity := by
  let p := placement N S.limit
  have bottomStart : S.limit ≤ p.bottom := by dsimp [p, placement]; omega
  have cap : p.bottom + 5 * N ≤ capacity := by
    change p.endOfArena ≤ capacity at room
    dsimp [p, placement] at room ⊢
    omega
  exact ⟨S.rank, S.parent, S.depth, p.bottom, p.bottom + N, Nat.le_trans S.rankFit bottomStart,
    Nat.le_trans S.parentFit bottomStart, Nat.le_trans S.depthFit bottomStart, Nat.le_refl _, by omega⟩

theorem ladder_room (S : Source N) (room : (placement N S.limit).endOfArena ≤ capacity) :
    (ladderBanks S room).childBase + 4 * N ≤ capacity := by
  simp only [ladderBanks, placement] at room ⊢
  omega

/-- Use the component constructors' existing bank types, with one
    absolute address for each column in the shared arena. -/
def banks (S : Source N) (pos : 0 < N) (room : (placement N S.limit).endOfArena ≤ capacity) :
    RamLevelSeal.Banks N E W J (D + 1) capacity := by
  let p := placement N S.limit
  let budget := room
  change p.endOfArena ≤ capacity at budget
  let m : RamMacroMinimum.Banks K (D + 1) capacity :=
    ⟨p.macroBase, by
      dsimp [p, placement] at budget ⊢
      omega⟩
  let metadata : RamBlockMetadata.Banks E K capacity := {
    source := p.tourDepth
    descriptor := p.blockDesc
    depthMinimum := m.depthBase
    positionMinimum := m.positionBase
    ownerBefore := Nat.le_refl _
    descriptorBefore := by
      simp only [m, RamMacroMinimum.Banks.depthBase, RamMacroMinimum.Banks.directoryBase,
        RamMacroMinimum.Banks.powerBase, p, placement]
      omega
    depthBefore := Nat.le_refl _
    positionFits := by
      have used := m.fits
      dsimp only [RamMacroMinimum.Banks.positionBase, RamMacroMinimum.Banks.depthBase,
        RamMacroMinimum.Banks.directoryBase, RamMacroMinimum.Banks.powerBase, RamMacroMinimum.payloadWords] at used ⊢
      omega }
  let euler : RamStaticMacroTables.EulerLayout E W (D + 1) capacity :=
    ⟨metadata, m, rfl, rfl, by dsimp [metadata, m, p, placement]; omega⟩
  let minTable : MicroTableBuild.Banks W capacity :=
    ⟨p.minTable, p.minHeights, p.minControl, by dsimp [p, placement]; omega, Nat.le_refl _,
      by dsimp [p, placement] at budget ⊢; omega⟩
  let levelTable : MicroLevel.TableBuild.Banks W capacity :=
    ⟨p.levelTable, p.levelHeights, p.levelControl, by dsimp [p, placement]; omega, Nat.le_refl _,
      by dsimp [p, placement] at budget ⊢; omega⟩
  let jumps : SampledJumpTable.Banks E W J N capacity :=
    ⟨S.records, S.visits, p.jumpDir, p.jumpRows, p.jumpControl,
      by have := S.recordsFit; dsimp [p, placement]; omega,
      by have := S.visitsFit; have := paddedVisits_le pos; dsimp [p, placement]; omega,
      Nat.le_refl _, by dsimp [p, placement]; omega, budget⟩
  exact {
    header := p.header
    firstBase := S.first
    visitBase := S.visits
    vertexDepthBase := S.depth
    bottomBase := p.bottom
    logBase := p.log
    euler := ⟨euler, minTable, Nat.le_refl _, Nat.le_refl _⟩
    micro := levelTable
    ladder := RamLadder.contiguousOutput (ladderBanks S room) (ladder_room S room)
    jumps := jumps }

theorem below_header (S : Source N) (pos : 0 < N)
    (room : (placement N S.limit).endOfArena ≤ capacity)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) (order : Order root parent) :
    RamLevelSeal.BelowHeader (banks S pos room) order depth := by
  have rows := packedOffset_max tree order (Nat.le_refl N)
  have first := S.firstFit
  have visit := S.visitsFit
  have depthFit := S.depthFit
  constructor <;> dsimp [banks, ladderBanks, RamLadder.contiguousOutput, placement] <;> omega

theorem retained_le_arena (S : Source N) :
    (placement N S.limit).header + 12 ≤ (placement N S.limit).endOfArena := by
  dsimp [placement]
  omega

/-- The macro-level shape and jump-slot limits follow from one
    word-fit check on the entire concrete layout. -/
theorem word_dimensions {bits : Nat} (pos : 0 < N) {S : Source N}
    (fits : (placement N S.limit).endOfArena < 2 ^ bits) :
    W ≤ bits ∧ J ≤ bits ∧ E + W < 2 ^ bits ∧ 2 ^ D ≤ K + 1 := by
  have ePos : 0 < E := by unfold tourWords; omega
  have flat : E + 1 < 2 ^ bits := by
    dsimp [placement] at fits
    omega
  have slots : J ≤ bits := (Nat.log2_lt (show E + 1 ≠ 0 by omega)).2 flat
  have width : W ≤ J := by have := OracleContract.one_le_L E; unfold blockWidth; omega
  have w := width_le pos
  have power := Nat.log2_self_le (show K ≠ 0 by simp [blockCount])
  refine ⟨Nat.le_trans width slots, slots, ?_, Nat.le_trans power (Nat.le_succ K)⟩
  dsimp [placement] at fits
  omega

/-- Bound the exact phase budgets at the chosen dimensions, including
    the Euler-depth gather and final header. Register setup is charged
    by the construction that links these phases. -/
theorem phase_work_le (pos : 0 < N) :
    (9 * E + 4) + (36 * E + 2 + (D * (18 * K + 14) + (5 * K + 10) + 10 * (K + 1) + 21) +
      16 + (2 ^ W * ((24 * W + 29) * W + 29) + (4 * W + 25))) +
    (2 ^ W * ((22 * W + 31) * MicroLevel.Ram.levels W + 33) + (4 * W + 25)) +
    (67 * N + 11) + (10 * N + 5) +
    (K * (J * (60 * L N + 18) + 28) + 18) + 24 ≤
    20600 * (N * L N) := by
  have ePos : 0 < E := by unfold tourWords; omega
  have tour : E + 1 = 2 * N := by unfold tourWords; omega
  have euler := RamStaticEulerTables.tables_work_linear E ePos (logLevels_fit pos)
  have micro := MicroLevel.TableBuild.build_work_linear E
  have jumps := SampledJumpTable.build_work_bound E (L N)
  change 36 * E + 2 + (D * (18 * K + 14) + (5 * K + 10) + 10 * (K + 1) + 21) +
      16 + (2 ^ W * ((24 * W + 29) * W + 29) + (4 * W + 25)) ≤
    3028 * (E + 1) + 41 at euler
  change 2 ^ W * ((22 * W + 31) * MicroLevel.Ram.levels W + 33) + (4 * W + 25) ≤
    6148 * (E + 1) + 25 at micro
  rw [tour] at euler micro jumps
  have jumpCost : (9 * (2 * N)) * (60 * L N + 46) =
      1080 * (N * L N) + 828 * N := by
    rw [Nat.mul_add]
    have a : (9 * (2 * N)) * (60 * L N) = (9 * 2 * 60) * (N * L N) := by ac_rfl
    have b : (9 * (2 * N)) * 46 = (9 * 2 * 46) * N := by ac_rfl
    rw [a, b]
  rw [jumpCost] at jumps
  have count : N ≤ N * L N := Nat.le_mul_of_pos_right _ (OracleContract.one_le_L N)
  omega

theorem sampled_exponent : N + 2 ≤ 2 ^ L N := by
  have power := (Nat.log2_lt (show N + 1 ≠ 0 by omega)).mp
    (Nat.lt_succ_self (Nat.log2 (N + 1)))
  exact Nat.succ_le_of_lt power

end PaperB.StaticLookup.RamStaticTreeBanks
