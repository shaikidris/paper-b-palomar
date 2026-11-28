module

public import PaperB.RamTreeEuler
public import PaperB.RamWeightedTreeRecords

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.TreeEuler

open LabelledQuotient
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.DepthSeek (Records)
open RamLadder (atCell)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

variable {n bits workCap : Nat}
local notation "N" => nodeCount n

def totalWords (n : Nat) : Nat := TreeRecords.totalWords n + 11*nodeCount n + 2

theorem totalWords_le (n : Nat) : totalWords n ≤ 75*n+19 := by
  have h := TreeRecords.totalWords_le n
  unfold totalWords nodeCount
  omega

private theorem sortLo (n : Nat) : 3 ≤ RamForestProgram.RawBuild.dictBase n 0 := by
  open RamForestProgram.RawBuild in
  unfold dictBase candSndBBase candFstBBase candSndABase candFstABase predBufBase rowEndBase rowStartBase
    ranksBase orderBase stampsBase indegBase csrArenaWords
  omega

theorem columnsLo (A : Build.Arena n workCap) : 3 ≤ A.columns.base := by
  have low := sortLo n
  have sort := A.parents.aboveSort
  have apart := A.parents.before
  have edge := A.edges.before
  omega

theorem arena (A : Build.Arena n workCap) (room : A.columns.limit+5*N ≤ workCap)
    (fits : A.columns.limit + 16*N + 2 ≤ workCap)
    (word : A.columns.limit + 16*N + 2 < 2^bits) :
    RamTreeTraversal.Banks (bits := bits) (TreeRecords.recordBanks A room) := by
  refine ⟨?_, ?_, ?_⟩
  · change A.columns.limit+3*N+N+N+11*N+2 ≤ workCap
    omega
  · change A.columns.limit+3*N+N+N+11*N+2 < 2^bits
    omega
  · change 3 ≤ A.columns.links
    have h := columnsLo A
    unfold Banks.links Banks.tops Banks.mass
    omega

variable {inputCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private theorem twoFits (wide : 8 ≤ 2 ^ bits) : 2 < 2 ^ bits := Nat.lt_of_lt_of_le (by decide : 2 < 8) wide

def build (wide : 8 ≤ 2 ^ bits) (reverse : Bool) : Phase M :=
  pipelinePhase [TreeRecords.build wide reverse, RamTreeTraversal.Euler.build (twoFits wide)]

def buildWork (n : Nat) : Nat := TreeRecords.buildWork n + 138*nodeCount n+96

theorem buildWork_le (n : Nat) (pos : 0 < n) : buildWork n ≤ 632*n*OracleContract.L n := by
  have first := TreeRecords.buildWork_le n pos
  have suffix : 138*nodeCount n+96 ≤ 276*n := by unfold nodeCount; omega
  have extra : 276*n ≤ 276*n*OracleContract.L n :=
    Nat.le_mul_of_pos_right _ (OracleContract.one_le_L n)
  have sum : 356*n*OracleContract.L n + 276*n*OracleContract.L n = 632*n*OracleContract.L n := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  unfold buildWork
  omega

theorem run_build (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    (A : Build.Arena n workCap) (room : A.columns.limit+5*N ≤ workCap)
    (fits : A.columns.limit + 16*N + 2 ≤ workCap)
    (word : A.columns.limit + 16*N + 2 < 2^bits)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) (reverse : Bool) (bound : Nat) (weight : Fin n → Nat)
    (raw : WeightedSort.Prepare.Raw A.weights root bound s) (header : Gather.Header A.parents root s.data)
    (weights : ∀ v : Fin n, atCell s.data (A.weights.base + v.val) (weight v))
    (parents : Gather.Parents A.parents parent s.data) (bounded : ∀ v, weight v ≤ bound) :
    let R := TreeRecords.recordBanks A room
    ∃ t work states, work ≤ buildWork n ∧
      run (build wide reverse).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build wide reverse).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ RamTreeTraversal.Header R t.data ∧
      ∃ xs, ∃ order : WeightedOrder.Sorted root reverse bound weight xs, ∃ F,
        Columns A.columns (final parent order.order) t.data ∧
        Records R.records F t.data ∧
        RamBoundaryLevel.JumpTree F (final parent order.order).link (finalDepth T order.order) ∧
        (∀ v : Fin N, RamTreeRecords.Row R v.val (finalDepth T order.order v) t.data) ∧
        (∀ v : Fin n, atCell t.data (A.weights.base+v.val) (weight v)) ∧
        RamEulerLCA.Columns (buildEulerColumns (final_tree T order.order))
          (RamTreeTraversal.firstBase R) (RamTreeTraversal.visitBase R) t.data := by
  intro R
  obtain ⟨a, wa, _, ca, ra, _, _, cursor, ⟨xs, order, F, cols, records, model, rows⟩,
    sourceWeights, _, _⟩ := TreeRecords.run_build wide input s A room T reverse bound weight
      raw header weights parents bounded
  have source : RamTreeRecords.ParentAt R (final parent order.order).link a.data :=
    cols.links
  obtain ⟨b, wb, _, cb, rb, _, _, headerB, euler, keep⟩ :=
    RamTreeTraversal.Euler.run_build (twoFits wide) input a (arena A room fits word)
      (final_tree T order.order) rfl cursor source (fun v => (rows v).depth)
  have phases : PhasesRun input [TreeRecords.build wide reverse, RamTreeTraversal.Euler.build (twoFits wide)]
      s (Phase.initial b) (wa+(wb+1)) := .cons ra (.cons rb .nil)
  obtain ⟨t, states, _, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  have copy (j : Nat) (lo : 3 ≤ j) (hi : j < R.limit) : t.data[j]? = a.data[j]? := by
    rw [mem, Phase.initial_data, keep j lo hi]
  have left := columnsLo A
  have right : R.limit = A.columns.base+3*n+2*N+5*N := by
    change A.columns.limit + 3*N+N+N = _
    unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass
    omega
  have roomStart : R.records = A.columns.base+3*n+2*N := by
    change A.columns.limit = _
    unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass
    omega
  refine ⟨t, _, states, ?_, ran, trace, peak, ?_, xs, order, F, ?_, ?_, model, ?_, ?_, ?_⟩
  · unfold buildWork
    omega
  · rwa [mem, Phase.initial_data]
  · constructor
    · intro v
      unfold atCell
      rw [copy _ (by omega) (by rw [right]; have := v.isLt; omega)]
      exact cols.parent v
    · intro v
      unfold atCell
      rw [copy _ (by unfold Banks.mass; omega) (by rw [right]; unfold Banks.mass; have := v.isLt; omega)]
      exact cols.size v
    · intro v
      unfold atCell
      rw [copy _ (by unfold Banks.tops Banks.mass; omega)
        (by rw [right]; unfold Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.top v
    · intro v
      unfold atCell
      rw [copy _ (by unfold Banks.links Banks.tops Banks.mass; omega)
        (by rw [right]; unfold Banks.links Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.links v
    · intro v
      unfold atCell
      rw [copy _ (by unfold Banks.labels Banks.links Banks.tops Banks.mass; omega)
        (by rw [right]; unfold Banks.labels Banks.links Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.labels v
  · refine ⟨records.valid, by rw [t.data_size, ← a.data_size]; exact records.fit, ?_, ?_, ?_⟩
    all_goals
      intro j fit
      have size := model.size
      rw [copy _ (by rw [roomStart]; omega) (by rw [right,roomStart]; omega)]
    · exact records.parent j fit
    · exact records.depth j fit
    · exact records.jump j fit
  · intro v
    have fit := v.isLt
    constructor
    · unfold atCell
      rw [copy _ (by unfold RamTreeRecords.Banks.rank; rw [roomStart]; omega)
        (by unfold RamTreeRecords.Banks.rank; rw [right,roomStart]; omega)]
      exact (rows v).rank
    · unfold atCell
      rw [copy _ (by unfold RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank; rw [roomStart]; omega)
        (by unfold RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank; rw [right,roomStart]; omega)]
      exact (rows v).depth
  · intro v
    have fit := v.isLt
    have sortedLo := sortLo n
    have sortedBefore := A.weights.above
    have pair := A.apart
    have parentBefore := A.parents.before
    have edgesBefore := A.edges.before
    unfold atCell
    rw [copy _ (by omega) (by rw [right]; omega)]
    exact sourceWeights v
  · rwa [mem, Phase.initial_data]

end PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.TreeEuler
