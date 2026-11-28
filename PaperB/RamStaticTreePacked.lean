module

public import PaperB.RamStaticTreeFinish

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

namespace PaperB.StaticLookup.RamStaticTreePacked

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamStaticTreeBanks (Source banks ladderBanks placement tourWords)
open RamTreeLayoutInit (directoryWords)
open OracleContract (L)
open LabelledQuotient (ValidDepthTree)

variable {bits inputCap workCap N base : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw
local notation "E" => tourWords N
local notation "W" => blockWidth E

open RamForestProgram.DepthSeek (Records)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open RamStaticTreeFinish (SourceAddresses SourceBounds buildPhase run_build)

private theorem tour_positive (pos : 0 < N) : 0 < E := by unfold tourWords; omega

private def dimensionPhase (wide : 16 < 2 ^ bits) : Phase M :=
  pipelinePhase (RamTreeDimensions.phases (by omega))

private def sizePhase : Phase M := pipelinePhase RamTreeTableSizes.phases

def packedBuildPhase (wide : 16 < 2 ^ bits) : Phase M :=
  (dimensionPhase wide).link (sizePhase.link (buildPhase wide))

/-- The packed-tree entry point reads only the size and source-directory
    registers. It computes the dimensions and sizes on the same trace as
    the table writes and final descriptor. -/
theorem run_fromPacked (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    (n : (reg s 0).val = N) (directory : (reg s 1).val = base)
    (source : RamEulerTableBuild.SourcesAt S base s.data) (bounds : SourceBounds S base)
    (addresses : SourceAddresses S base s.data) (recordsAt : atCell s.data (base - 3) S.records)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tour : EulerColumns root parent E) (order : LadderHeights.Order root parent)
    (tree : ValidDepthTree root parent depth) (F : JumpForest) (model : RamBoundaryLevel.JumpTree F parent depth)
    (records : Records S.records F s.data)
    (cols : RamEulerLCA.Columns tour S.first S.visits s.data)
    (ladderSource : RamLadder.TreeAt (ladderBanks S room) root parent depth order s.data)
    {queryCap : Nat} (queryFit : queryCap ≤ 2 ^ bits) :
    let B := banks S pos room
    let retainedWords := B.header + 12
    let retainedFit : retainedWords ≤ 2 ^ bits :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt (RamStaticTreeBanks.retained_le_arena S) fit)
    ∃ t work states, work ≤ 21400 * (N * L N) ∧
      run (packedBuildPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (packedBuildPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ x < base, t.data[x]? = s.data[x]?) ∧
      RamTreeLayoutInit.AddressWords N base t.data ∧
      ∃ fits : retainedWords ≤ t.data.size,
        let retained := RamStaticEulerSeal.prefixInput (hi := retainedFit) (hw := queryFit) t.data fits
        Nonempty (RamLevelQuery.Payload (depth := depth) retained B.header tour order
          (blockWidth_pos E) (tour_positive pos)) ∧
        RamStaticEulerTables.QueryPayload B.euler retained (fun i => depth (tour.vertex i))
          (blockWidth_pos E) (Fin.pos (tour.first root)) ∧
        RamEulerLCA.Columns tour B.firstBase B.visitBase retained.words := by
  intro B retainedWords retainedFit
  have wordFit : 2 * N + 1 < 2 ^ bits := by dsimp [placement, tourWords] at fit; omega
  obtain ⟨a, wa, _, ca, ra, _, _, measured, nA, dirA, sameA⟩ :=
    RamTreeDimensions.run_dimensions (by omega) input s pos n wordFit
  obtain ⟨b, wb, _, cb, rb, _, _, sized, regsB, sameB⟩ :=
    RamTreeTableSizes.run_sizes input a pos measured fit
  have nB : (reg b 0).val = N := by rw [regsB 0 (by decide), nA, n]
  have dirB : (reg b 1).val = base := by rw [regsB 1 (by decide), dirA, directory]
  have ready : RamTreeDimensions.Measured N b := by
    constructor
    · rw [regsB 2 (by decide)]; exact measured.length
    · rw [regsB 3 (by decide)]; exact measured.width
    · rw [regsB 4 (by decide)]; exact measured.blocks
    · rw [regsB 5 (by decide)]; exact measured.slots
    · rw [regsB 6 (by decide)]; exact measured.levels
    · rw [regsB 8 (by decide)]; exact measured.one
    · rw [regsB 9 (by decide)]; exact measured.two
  have dataB : b.data = s.data := sameB.trans sameA
  obtain ⟨c, wc, _, cc, rc, _, _, frame, directoryC, usable⟩ :=
    run_build wide input b S pos uses room fit nB dirB ready sized
      (by rw [dataB]; exact source) bounds (by rw [dataB]; exact addresses)
      (by rw [dataB]; exact recordsAt) tour order tree F model
      (by rw [dataB]; exact records) (by rw [dataB]; exact cols)
      (by rw [dataB]; exact ladderSource) queryFit
  let afterSize := buildPhase (hi := hi) (hw := hw) wide
  let sizes := sizePhase (hi := hi) (hw := hw)
  let measuredCode := dimensionPhase (hi := hi) (hw := hw) wide
  have rSize : run sizes.code input wb (Phase.initial a) = some ⟨b, wb⟩ := by
    simpa only [sizes, sizePhase, pipelinePhase_code] using rb
  have rMeasure : run measuredCode.code input wa (Phase.initial s) = some ⟨a, wa⟩ := by
    simpa only [measuredCode, dimensionPhase, pipelinePhase_code] using ra
  obtain ⟨d, _, _, dataD, suffixRun, _, _⟩ := run_linked_pair sizes afterSize.code
    (Nat.zero_lt_of_lt afterSize.haltFits) rSize rc
  let suffix := sizes.link afterSize
  obtain ⟨t, states, _, data, ran, trace, peak⟩ := run_linked_pair measuredCode suffix.code
    (Nat.zero_lt_of_lt suffix.haltFits) rMeasure suffixRun
  have e : E + 1 = 2 * N := by unfold tourWords; omega
  have logBound : L E ≤ L N + 1 := by
    unfold L
    rw [e]
    have mul : 2 * N ≤ 2 * (N + 1) := by omega
    have pow := Nat.log2_self_le (show 2 * N ≠ 0 by omega)
    have upr := (Nat.le_log2 (show 2 * (N + 1) ≠ 0 by omega)).mpr (Nat.le_trans pow mul)
    rw [Nat.log2_two_mul (by omega : N + 1 ≠ 0)] at upr
    omega
  have logN := OracleContract.one_le_L N
  have nlog : N ≤ N * L N := Nat.le_mul_of_pos_right _ logN
  have logn : L N ≤ N * L N := by
    have mono := Nat.mul_le_mul_right (L N) (show 1 ≤ N by omega)
    simpa only [Nat.one_mul] using mono
  have cost : wa + (wb + wc) ≤ 21400 * (N * L N) := by omega
  refine ⟨t, wa + (wb + wc), states, cost, ran, trace, peak, ?_, ?_, ?_⟩
  · intro x h
    rw [data, dataD, frame _ h, dataB]
  · rwa [data, dataD]
  · rwa [data, dataD]

end PaperB.StaticLookup.RamStaticTreePacked
