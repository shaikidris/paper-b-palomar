module

public import PaperB.RamWeightedTreeEuler
public import PaperB.RamTreeStaticBuild

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedStatic

open LabelledQuotient
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open RamStaticTreeBanks (placement tourWords)
open RamTreeSourceDirectory (source directoryBase)

variable {n cap : Nat}
local notation "N" => nodeCount n

def arenaEnd (A : Build.Arena n cap) (room : A.columns.limit+5*N ≤ cap) : Nat :=
  max (A.columns.limit+16*N+2) (placement N (source (TreeRecords.recordBanks A room)).limit).endOfArena

set_option maxHeartbeats 1300000 in
theorem arenaEnd_le (A : Build.Arena n cap) (room : A.columns.limit+5*N ≤ cap)
    (pos : 0 < n) : arenaEnd A room ≤ A.columns.limit+1516*n+773 := by
  let S := source (TreeRecords.recordBanks A room)
  have nPos : 0 < N := by unfold nodeCount; omega
  have h := RamStaticTreeBanks.arena_le nPos S.limit
  have address : S.limit = A.columns.limit+8*N+23 := by
    change (source (TreeRecords.recordBanks A room)).limit = _
    simp only [source, directoryBase, RamTreeLayoutInit.directoryWords, RamTreeTraversal.entryBase,
      RamTreeTraversal.visitBase, RamTreeTraversal.firstBase, TreeRecords.recordBanks,
      RamTreeRecords.Banks.limit, RamTreeRecords.Banks.depth, RamTreeRecords.Banks.rank]
    omega
  have nLe : N ≤ 2*n := Nat.sub_le _ _
  unfold arenaEnd
  apply Nat.max_le.mpr
  refine ⟨by omega, ?_⟩
  change (placement N S.limit).endOfArena ≤ _
  exact Nat.le_trans h (show S.limit + 750*N + 750 ≤ _ by omega)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private theorem narrow (wide : 16 < 2 ^ bits) : 8 ≤ 2 ^ bits := Nat.le_of_lt (Nat.lt_trans (by decide : 8 < 16) wide)

/-- All stages of one weighted reconstruction index, from packed weights
and parents to the resident constant-time tree readers. -/
def build (wide : 16 < 2 ^ bits) (reverse : Bool) : Phase M :=
  pipelinePhase [TreeEuler.build (narrow wide) reverse, RamTreeStaticBuild.build wide]

def buildWork (n : Nat) : Nat := TreeEuler.buildWork n+21400*(nodeCount n*OracleContract.L (nodeCount n))+31

theorem buildWork_le (n : Nat) (pos : 0 < n) : buildWork n ≤ 86263*n*OracleContract.L n := by
  let L := OracleContract.L n
  have lPos : 1 ≤ L := OracleContract.one_le_L n
  have e : (nodeCount n)+1 = 2*n := by unfold nodeCount; omega
  have depthLog : OracleContract.L (nodeCount n) ≤ L+1 := by
    dsimp only [L, OracleContract.L]
    rw [e, Nat.log2_two_mul (Nat.ne_of_gt pos)]
    have basePow := Nat.log2_self_le (Nat.ne_of_gt pos)
    have mono := (Nat.le_log2 (Nat.succ_ne_zero n)).mpr (Nat.le_trans basePow (Nat.le_succ n))
    change n.log2 ≤ (n+1).log2 at mono
    omega
  have nLe : (nodeCount n) ≤ 2*n := Nat.sub_le _ _
  have pairs : (nodeCount n)*OracleContract.L (nodeCount n) ≤ 4*n*L := by
    have h := Nat.mul_le_mul nLe (show OracleContract.L (nodeCount n) ≤ 2*L by omega)
    calc
      _ ≤ (2*n)*(2*L) := h
      _ = 4*n*L := by
        rw [Nat.mul_assoc, Nat.mul_left_comm n 2 L, ← Nat.mul_assoc 2 2 (n*L)]
        rw [show 2*2=4 by decide, Nat.mul_assoc]
  have phase := Nat.mul_le_mul_left 21400 pairs
  have boundA : TreeEuler.buildWork n ≤ 632*n*L := TreeEuler.buildWork_le n pos
  have phaseRight : 21400*(4*n*L) = 85600*n*L := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [phaseRight] at phase
  have maxSum : 632*n*L + 85600*n*L + 31*n*L = 86263*n*L := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  have lastPart : 31 ≤ 31*n*L := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos pos lPos)
  calc
    buildWork n ≤ 632*n*L + 85600*n*L + 31*n*L :=
      Nat.add_le_add (Nat.add_le_add boundA phase) lastPart
    _ = 86263*n*L := maxSum

theorem run_build (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (A : Build.Arena n workCap) (room : A.columns.limit + 5*N ≤ workCap)
    (arenaFit : arenaEnd A room ≤ workCap) (word : arenaEnd A room < 2^bits)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) (reverse : Bool) (bound : Nat) (weight : Fin n → Nat)
    (raw : WeightedSort.Prepare.Raw A.weights root bound s) (header : Gather.Header A.parents root s.data)
    (weights : ∀ v : Fin n, atCell s.data (A.weights.base + v.val) (weight v))
    (parents : Gather.Parents A.parents parent s.data) (bounded : ∀ v, weight v ≤ bound)
    {queryCap : Nat} (queryFit : queryCap ≤ 2^bits) :
    let R := TreeRecords.recordBanks A room
    let place := placement N (source R).limit
    let space : place.endOfArena ≤ workCap := Nat.le_trans (Nat.le_max_right _ _) arenaFit
    let placeWord : place.endOfArena < 2^bits := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) word
    ∃ t work states, work ≤ buildWork n ∧
      run (build wide reverse).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build wide reverse).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∃ xs, ∃ order : WeightedOrder.Sorted root reverse bound weight xs,
        Columns A.columns (final parent order.order) t.data ∧
        RamTreeStaticBuild.Resident R space placeWord (final_tree T order.order)
          (final_parent_earlier T order.order) queryFit t.data) ∧
      (∀ v : Fin n, atCell t.data (A.weights.base+v.val) (weight v)) := by
  intro R place space placeWord
  obtain ⟨a, wa, _, ca, ra, _, _, headerA, xs, order, F, cols, records, model, rows, weightA, euler⟩ :=
    TreeEuler.run_build (narrow wide) input s A room (Nat.le_trans (Nat.le_max_left _ _) arenaFit)
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) word) T reverse bound weight raw header weights parents bounded
  have source : RamTreeRecords.ParentAt R (final parent order.order).link a.data := cols.links
  obtain ⟨b, wb, _, cb, rb, _, _, keep, index⟩ :=
    RamTreeStaticBuild.run_build wide input a R space placeWord (final_tree T order.order)
      (final_parent_earlier T order.order) headerA source rows euler records model queryFit
  have phases : PhasesRun input [TreeEuler.build (narrow wide) reverse, RamTreeStaticBuild.build wide]
      s (Phase.initial b) (wa+(wb+1)) := .cons ra (.cons rb .nil)
  obtain ⟨t, states, _, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  have low : A.columns.limit < RamTreeTraversal.entryBase R := by
    unfold RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
      RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
    change A.columns.limit < A.columns.limit+3*N+N+N+1+N+2*N
    omega
  have same (j : Nat) (before : j < A.columns.limit) : t.data[j]? = a.data[j]? := by
    rw [mem, Phase.initial_data, keep j (Nat.lt_trans before low)]
  refine ⟨t, _, states, by unfold buildWork; omega, ran, trace, peak,
    ⟨xs, order, ?_, ?_⟩, ?_⟩
  · constructor
    · intro v
      unfold atCell
      rw [same _ (by unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.parent v
    · intro v
      unfold atCell
      rw [same _ (by unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.size v
    · intro v
      unfold atCell
      rw [same _ (by unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.top v
    · intro v
      unfold atCell
      rw [same _ (by unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.links v
    · intro v
      unfold atCell
      rw [same _ (by unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.labels v
  · rw [mem, Phase.initial_data]
    exact index
  · intro v
    have fit := v.isLt
    have pair := A.apart
    have parentBefore := A.parents.before
    have edgesBefore := A.edges.before
    unfold atCell
    rw [same _ (by unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass; omega)]
    exact weightA v

end PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedStatic
