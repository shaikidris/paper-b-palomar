module

public import PaperB.RamTreeSourceDirectory
public import PaperB.RamStaticTreePacked

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamTreeStaticBuild

open LabelledQuotient
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.DepthSeek (Records)
open RamLadder (atCell)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open RamStaticTreeBanks (placement ladderBanks tourWords)
open RamTreeSourceDirectory (source directoryBase)

variable {N bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private theorem small (wide : 16 < 2 ^ bits) : 2 < 2 ^ bits := Nat.lt_trans (by decide : 2 < 16) wide

def build (wide : 16 < 2 ^ bits) : Phase M :=
  pipelinePhase [RamTreeSourceDirectory.install (small wide), RamStaticTreePacked.packedBuildPhase wide]

private theorem sourceFits (N start : Nat) : start ≤ (placement N start).endOfArena := by
  dsimp [placement]
  omega

private theorem visits_positive (pos : 0 < N) : 0 < tourWords N := by unfold tourWords; omega

/-- The retained prefix contains both constant-time tree readers at
the addresses produced by the static builder. -/
def Resident (B : RamTreeRecords.Banks N workCap)
    (room : (placement N (source B).limit).endOfArena ≤ workCap)
    (fit : (placement N (source B).limit).endOfArena < 2^bits)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth)
    (earlier : ∀ v : Fin N, v ≠ root → (parent v).val < v.val)
    {queryCap : Nat} (queryFit : queryCap ≤ 2^bits) (data : Array (Word bits)) : Prop :=
  let S := source B
  let pos := Nat.zero_lt_of_lt root.isLt
  let index := RamStaticTreeBanks.banks S pos room
  let words := index.header + 12
  let wordsFit := Nat.le_of_lt (Nat.lt_of_le_of_lt (RamStaticTreeBanks.retained_le_arena S) fit)
  RamTreeLayoutInit.AddressWords N (directoryBase B) data ∧
  ∃ live : words ≤ data.size,
    let retained := RamStaticEulerSeal.prefixInput (hi := wordsFit) (hw := queryFit) data live
    Nonempty (RamLevelQuery.Payload (depth := depth) retained index.header
      (buildEulerColumns tree) (RamTreeRecords.Build.ladderOrder earlier)
      (blockWidth_pos (tourWords N)) (visits_positive pos)) ∧
    RamStaticEulerTables.QueryPayload index.euler retained
      (fun i => depth ((buildEulerColumns tree).vertex i))
      (blockWidth_pos (tourWords N)) (Fin.pos ((buildEulerColumns tree).first root)) ∧
    RamEulerLCA.Columns (buildEulerColumns tree) index.firstBase index.visitBase retained.words

/-- Link the directory writer to the packed index constructor, using
the static columns already present in the same arena. -/
theorem run_build (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (B : RamTreeRecords.Banks N workCap)
    (room : (placement N (source B).limit).endOfArena ≤ workCap)
    (fit : (placement N (source B).limit).endOfArena < 2^bits)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth)
    (earlier : ∀ v : Fin N, v ≠ root → (parent v).val < v.val)
    (header : RamTreeTraversal.Header B s.data)
    (parents : RamTreeRecords.ParentAt B parent s.data)
    (rows : ∀ v : Fin N, RamTreeRecords.Row B v.val (depth v) s.data)
    (cols : RamEulerLCA.Columns (buildEulerColumns tree)
      (RamTreeTraversal.firstBase B) (RamTreeTraversal.visitBase B) s.data)
    {F : JumpForest} (records : Records B.records F s.data)
    (model : RamBoundaryLevel.JumpTree F parent depth) {queryCap : Nat}
    (queryFit : queryCap ≤ 2^bits) :
    ∃ t work states, work ≤ 21400*(N*OracleContract.L N)+30 ∧
      run (build wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ j < RamTreeTraversal.entryBase B, t.data[j]? = s.data[j]?) ∧
      Resident B room fit tree earlier queryFit t.data := by
  let S := source B
  have pos : 0 < N := Nat.zero_lt_of_lt root.isLt
  have fitsSource : S.limit ≤ workCap := Nat.le_trans (sourceFits N _) room
  have dirBefore : directoryBase B < 2^bits := by
    have bound := Nat.lt_of_le_of_lt (sourceFits N S.limit) fit
    change directoryBase B + RamTreeLayoutInit.directoryWords < 2^bits at bound
    omega
  obtain ⟨a, ra, count, directory, packed, addresses, recordPtr, keepA⟩ :=
    RamTreeSourceDirectory.run_install (small wide) input s B fitsSource dirBefore header
  let order := RamTreeRecords.Build.ladderOrder earlier
  have retainedInputs : RamLadder.TreeAt (ladderBanks S room) root parent depth order a.data := by
    constructor
    · intro v
      change atCell a.data (B.rank+v.val) v.val
      have fit := v.isLt
      unfold atCell
      rw [keepA _ (Or.inl (by
        unfold RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
          RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth
        omega))]
      exact (rows v).rank
    · intro v
      change atCell a.data (B.parent+v.val) (parent v).val
      have fit := v.isLt
      have apart := B.apart
      unfold atCell
      rw [keepA _ (Or.inl (by
        unfold RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
          RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
        omega))]
      exact parents v
    · intro v
      change atCell a.data (B.depth+v.val) (depth v)
      have fit := v.isLt
      unfold atCell
      rw [keepA _ (Or.inl (by
        unfold RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
          RamTreeRecords.Banks.limit
        omega))]
      exact (rows v).depth
  have eulerInput : RamEulerLCA.Columns (buildEulerColumns tree) S.first S.visits a.data := by
    constructor
    · intro i
      change atCell a.data (RamTreeTraversal.firstBase B+i.val) ((buildEulerColumns tree).first i).val
      have fit := i.isLt
      unfold atCell
      rw [keepA _ (Or.inl (by unfold RamTreeTraversal.entryBase RamTreeTraversal.visitBase; omega))]
      exact cols.first i
    · intro i
      change atCell a.data (RamTreeTraversal.visitBase B+i.val) ((buildEulerColumns tree).vertex i).val
      have fit := i.isLt
      unfold atCell
      rw [keepA _ (Or.inl (by unfold RamTreeTraversal.entryBase; omega))]
      exact cols.visit i
  have packedRecords : Records S.records F a.data := by
    refine ⟨records.valid, by rw [a.data_size, ← s.data_size]; exact records.fit, ?_, ?_, ?_⟩
    all_goals
      intro j fit
      have countF := model.size
      rw [show S.records = B.records from rfl]
      rw [keepA _ (Or.inl (by
        change j < F.size at fit
        unfold RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
          RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
        omega))]
    · exact records.parent j fit
    · exact records.depth j fit
    · exact records.jump j fit
  obtain ⟨b, wb, _, cb, rb, _, _, keepB, directoryB, payload⟩ :=
    RamStaticTreePacked.run_fromPacked wide input a S pos rfl room fit count directory packed
      (RamTreeSourceDirectory.sourceBounds B) addresses recordPtr (buildEulerColumns tree)
      order tree F model packedRecords eulerInput retainedInputs queryFit
  have phases : PhasesRun input [RamTreeSourceDirectory.install (small wide), RamStaticTreePacked.packedBuildPhase wide]
      s (Phase.initial b) (29+(wb+1)) := .cons ra (.cons rb .nil)
  obtain ⟨t, states, _, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  refine ⟨t, _, states, by omega, ran, trace, peak, ?_, ?_⟩
  · intro j before
    rw [mem, Phase.initial_data, keepB _ (by unfold directoryBase; omega), keepA _ (Or.inl before)]
  · rw [mem, Phase.initial_data]
    exact ⟨directoryB, payload⟩

end PaperB.StaticLookup.RamTreeStaticBuild
