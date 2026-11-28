module

public import PaperB.RamWeightedGather

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.Build

open LabelledQuotient
open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open PaperB.RamForestProgram.RawBuild
open RamLadder (atCell)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

structure Arena (n cap : Nat) where
  weights : WeightedSort.Prepare.Source n cap
  columns : Banks n (nodeCount n) cap
  edges : Scan.EdgeBank columns
  parents : Gather.Source edges
  apart : weights.base + n ≤ parents.parents
  room : rawWorkCap n 0 ≤ cap

/-- Layout for one reconstruction tree. Its source weights and parents,
sorted rows, union columns and all sorting scratch share this one arena. -/
def arenaWords (n : Nat) : Nat := rawWorkCap n 0 + 5*n + 2*(n-1) + 2*nodeCount n

theorem arenaWords_le (n : Nat) : arenaWords n ≤ 43*n + 17 := by
  unfold arenaWords rawWorkCap nodeCount
  omega

private theorem sortBelow (n : Nat) : dictBase n 0 ≤ rawWorkCap n 0 := by
  unfold rawWorkCap dictBase candSndBBase candFstBBase candSndABase candFstABase predBufBase
    rowEndBase rowStartBase ranksBase orderBase stampsBase indegBase csrArenaWords
  omega

def Arena.packed (n : Nat) : Arena n (arenaWords n) where
  weights := ⟨rawWorkCap n 0, sortBelow n, by unfold arenaWords; omega⟩
  columns := ⟨rawWorkCap n 0 + 2*n + 2*(n-1), by unfold arenaWords; omega⟩
  edges := ⟨rawWorkCap n 0 + 2*n, Nat.le_refl _⟩
  parents := ⟨rawWorkCap n 0 + n,
    Nat.le_trans (sortBelow n) (Nat.le_add_right _ _), by
      change rawWorkCap n 0 + n + n ≤ rawWorkCap n 0 + 2*n
      omega⟩
  apart := Nat.le_refl _
  room := by unfold arenaWords; omega

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- One linked program takes the original parent and weight columns
through sorting, gather and construction of the reconstruction tree. -/
def build (wide : 8 ≤ 2 ^ bits) (reverse : Bool) : Phase M :=
  pipelinePhase [WeightedSort.Prepare.sortFromWeights wide reverse, Gather.gather wide,
    Init.reconstructPhase (Nat.lt_of_lt_of_le (by decide : 2 < 8) wide)]

def buildWork (n : Nat) : Nat :=
  (51*n+11)*OracleContract.L n + (12*(n.log2+1)+91)*(n-1) + 12*n + 11*nodeCount n + 55

theorem buildWork_le (n : Nat) (pos : 0 < n) :
    buildWork n ≤ 254*n*OracleContract.L n := by
  let l := OracleContract.L n
  have lPos : 1 ≤ l := OracleContract.one_le_L n
  have upper : n + 1 < 2 ^ l := by
    unfold l OracleContract.L
    exact (Nat.log2_lt (Nat.succ_ne_zero n)).mp (Nat.lt_succ_self _)
  have log : n.log2 + 1 ≤ l :=
    (Nat.log2_lt (Nat.ne_of_gt pos)).mpr (Nat.lt_trans (Nat.lt_succ_self n) upper)
  have sortBound : (51*n+11)*l ≤ 62*n*l := Nat.mul_le_mul_right l (by omega)
  have joinsBound : (12*(n.log2+1)+91)*(n-1) ≤ 103*n*l := by
    have h := Nat.mul_le_mul (show 12*(n.log2+1)+91 ≤ 103*l by omega)
      (Nat.sub_le n 1)
    rwa [Nat.mul_right_comm] at h
  have initBound : 12*n + 11*nodeCount n + 55 ≤ 89*n := by unfold nodeCount; omega
  have initLog : 89*n ≤ 89*n*l := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (89*n) lPos
  change (51*n+11)*l + (12*(n.log2+1)+91)*(n-1) + 12*n + 11*nodeCount n + 55 ≤ 254*n*l
  have combined : 62*n*l + 103*n*l + 89*n*l = 254*n*l := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  omega

theorem run_build (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    (A : Arena n workCap) {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) (reverse : Bool) (bound : Nat) (weight : Fin n → Nat)
    (raw : WeightedSort.Prepare.Raw A.weights root bound s) (header : Gather.Header A.parents root s.data)
    (weights : ∀ v : Fin n, atCell s.data (A.weights.base + v.val) (weight v))
    (parents : Gather.Parents A.parents parent s.data) (bounded : ∀ v, weight v ≤ bound) :
    ∃ t work states, work ≤ buildWork n ∧
      run (build wide reverse).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build wide reverse).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ Scan.Cursor A.edges (n-1) t ∧
      (∃ xs, ∃ order : WeightedOrder.Sorted root reverse bound weight xs,
        Columns A.columns (final parent order.order) t.data) ∧
      (∀ v : Fin n, atCell t.data (A.weights.base + v.val) (weight v)) ∧
      Gather.Parents A.parents parent t.data ∧
      (∀ j, A.columns.limit ≤ j → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, wa, _, ca, ra, _, _, ptr, len, ⟨xs, order, ids⟩, keepA⟩ :=
    WeightedSort.Prepare.run_from_weights wide input s A.weights root reverse bound weight A.room raw weights bounded
  have headerA : Gather.Header A.parents root a.data := by
    constructor
    · unfold atCell; rw [keepA _ (Or.inl (by decide))]; exact header.parents
    · unfold atCell; rw [keepA _ (Or.inr (Or.inl rfl))]; exact header.destination
    · unfold atCell; rw [keepA _ (Or.inl (by decide))]; exact header.union
    · unfold atCell; rw [keepA _ (Or.inl (by decide))]; exact header.rootAt
  have parentsA : Gather.Parents A.parents parent a.data := by
    intro v
    have high := A.parents.aboveSort
    unfold atCell
    rw [keepA _ (Or.inr (Or.inr (by omega)))]
    exact parents v
  obtain ⟨b, wb, _, cb, rb, _, _, controls, rows, keepB⟩ :=
    Gather.run_gather wide input a A.parents order.order parent headerA ptr len ids parentsA
  have w2 : 2 < 2^bits := Nat.lt_of_lt_of_le (by decide : 2 < 8) wide
  obtain ⟨c, wc, _, cc, rc, _, _, cursor, cols, keepC⟩ :=
    Init.run_reconstruct w2 input b A.edges T order.order controls rows
  have phases : PhasesRun input [WeightedSort.Prepare.sortFromWeights wide reverse,
      Gather.gather wide, Init.reconstructPhase w2] s (Phase.initial c) (wa+(wb+(wc+1))) :=
    .cons ra (.cons rb (.cons rc .nil))
  obtain ⟨t, states, regs, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  have writes : ∀ j, dictBase n 0 ≤ j → j < A.edges.base → t.data[j]? = s.data[j]? := by
    intro j above below
    have apart := A.edges.before
    rw [mem, Phase.initial_data, keepC j (Or.inl (by omega)), keepB j (Or.inl below),
      keepA j (Or.inr (Or.inr above))]
  refine ⟨t, _, states, ?_, ran, trace, peak, cursor.carry (MicroTableBuild.linked_register_eq regs),
    ⟨xs, order, ?_⟩, ?_, ?_, ?_⟩
  · unfold buildWork
    have pay : (12*(n.log2+1)+61)*(n-1) + 30*(n-1) =
        (12*(n.log2+1)+91)*(n-1) := by rw [← Nat.add_mul]
    rw [← pay]
    omega
  · rwa [mem, Phase.initial_data]
  · intro v
    have below := A.parents.before
    have above := A.weights.above
    have apart := A.apart
    have fit := v.isLt
    unfold atCell
    rw [writes _ (by omega) (by omega)]
    exact weights v
  · intro v
    have below := A.parents.before
    have above := A.parents.aboveSort
    have fit := v.isLt
    unfold atCell
    rw [writes _ (by omega) (by omega)]
    exact parents v
  · intro j high
    have sep := A.edges.before
    have after := A.parents.before
    have above := A.parents.aboveSort
    have base : A.columns.base ≤ A.columns.limit := by
      unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass
      omega
    have edgeEnd : A.edges.row (n-1) ≤ j := by unfold Scan.EdgeBank.row; omega
    rw [mem, Phase.initial_data, keepC j (Or.inr high), keepB j (Or.inr edgeEnd),
      keepA j (Or.inr (Or.inr (by omega)))]

end PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.Build
