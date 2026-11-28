module

public import PaperB.RamWeightedBuild
public import PaperB.RamTreeRecordBuild

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.TreeRecords

open LabelledQuotient
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.DepthSeek (Records)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

variable {n cap : Nat}
local notation "N" => nodeCount n

/-- Reuse the parent column in place, reserving the new records, ranks
and depths immediately after the weighted reconstruction arena. -/
def recordBanks (A : Build.Arena n cap) (room : A.columns.limit + 5*N ≤ cap) :
    RamTreeRecords.Banks N cap :=
  ⟨A.columns.links, A.columns.limit, by unfold Banks.limit Banks.labels; omega, room⟩

def totalWords (n : Nat) : Nat := Build.arenaWords n + 5*nodeCount n

theorem totalWords_le (n : Nat) : totalWords n ≤ 53*n+17 := by
  have h := Build.arenaWords_le n
  unfold totalWords nodeCount
  omega

def packedArena (n : Nat) : Build.Arena n (totalWords n) := by
  let A := Build.Arena.packed n
  have extra : Build.arenaWords n ≤ totalWords n := Nat.le_add_right _ _
  let parents : Banks n (nodeCount n) (totalWords n) :=
    ⟨A.columns.base, Nat.le_trans A.columns.fits extra⟩
  let edges : Scan.EdgeBank parents := ⟨A.edges.base, A.edges.before⟩
  exact ⟨⟨A.weights.base, A.weights.above, Nat.le_trans A.weights.fits extra⟩, parents, edges,
    ⟨A.parents.parents, A.parents.aboveSort, A.parents.before⟩, A.apart, Nat.le_trans A.room extra⟩

theorem packedFits (n : Nat) : (packedArena n).columns.limit + 5*nodeCount n ≤ totalWords n := by
  have h := (Build.Arena.packed n).columns.fits
  change (Build.Arena.packed n).columns.limit + 5*nodeCount n ≤ totalWords n
  unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass totalWords at *
  omega

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def setupOps : List (Op bits) :=
  [.copy 2 11, .add 2 2 0, .add 2 2 0, .add 2 2 0, .copy 0 1, .copy 1 2, .add 2 2 0, .add 2 2 0]

private def setup : Phase M := RamLayoutStraight.phase setupOps

private theorem run_setup (input : Input M) (s : State M) (A : Build.Arena n workCap)
    (room : A.columns.limit+5*N ≤ workCap) (root : Fin n) (cursor : Scan.Cursor A.edges (n-1) s) :
    ∃ t, run setup.code input 9 (Phase.initial s) = some ⟨t, 9⟩ ∧
      RamTreeRecords.Build.InputAt (recordBanks A room) t ∧ t.data = s.data := by
  let I : Image := ⟨fun r => (reg s r).val, fun j => (s.data[j]?).map Fin.val⟩
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have count : I.reg 0 = n := cursor.vertices
  have nodes : I.reg 1 = N := cursor.nodes
  have base : I.reg 11 = A.columns.base := cursor.base
  have pos := root.isLt
  have nodesPos : 0 < N := by unfold nodeCount; omega
  have safe : Fits workCap (setupOps (bits := bits)) I := by
    simp [setupOps, Fits, Op.fits, Op.eval, Image.setReg, count, nodes, base]
    unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass at room
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s setupOps init safe
  refine ⟨t, ran, ⟨(out.1 0).trans nodes, ?_, ?_⟩, ?_⟩
  · rw [out.1 1]
    change I.reg 11 + I.reg 0 + I.reg 0 + I.reg 0 = A.columns.links
    rw [base, count]
    rfl
  · rw [out.1 2]
    change I.reg 11 + I.reg 0 + I.reg 0 + I.reg 0 + I.reg 1 + I.reg 1 = A.columns.limit
    rw [base, count, nodes]
    rfl
  · apply Array.ext_getElem?
    intro j
    exact Option.map_injective (f := (Fin.val : Word bits → Nat))
      (fun _ _ eq => Fin.ext eq) (out.2 j)

private theorem oneFits (wide : 8 ≤ 2 ^ bits) : 1 < 2 ^ bits := Nat.lt_of_lt_of_le (by decide : 1 < 8) wide

/-- Preserve the edge labels and append the static source records to
the very same arena in which the reconstruction was built. -/
def build (wide : 8 ≤ 2 ^ bits) (reverse : Bool) : Phase M :=
  pipelinePhase [Build.build wide reverse, setup, RamTreeRecords.Build.build (oneFits wide)]

def buildWork (n : Nat) : Nat := Build.buildWork n + 51*(nodeCount n-1)+29

theorem buildWork_le (n : Nat) (pos : 0 < n) : buildWork n ≤ 356*n*OracleContract.L n := by
  have suffix : 51*(nodeCount n-1)+29 ≤ 102*n := by unfold nodeCount; omega
  have lPos := OracleContract.one_le_L n
  have extra : 102*n ≤ 102*n*OracleContract.L n := Nat.le_mul_of_pos_right _ lPos
  calc
    buildWork n ≤ 254*n*OracleContract.L n + 102*n := by
      have first := Build.buildWork_le n pos
      unfold buildWork
      omega
    _ ≤ 254*n*OracleContract.L n + 102*n*OracleContract.L n :=
      Nat.add_le_add_left extra _
    _ = 356*n*OracleContract.L n := by rw [← Nat.add_mul, ← Nat.add_mul]

theorem run_build (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    (A : Build.Arena n workCap) (room : A.columns.limit+5*N ≤ workCap)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) (reverse : Bool) (bound : Nat) (weight : Fin n → Nat)
    (raw : WeightedSort.Prepare.Raw A.weights root bound s) (header : Gather.Header A.parents root s.data)
    (weights : ∀ v : Fin n, atCell s.data (A.weights.base + v.val) (weight v))
    (parents : Gather.Parents A.parents parent s.data) (bounded : ∀ v, weight v ≤ bound) :
    let R := recordBanks A room
    ∃ t work states, work ≤ buildWork n ∧
      run (build wide reverse).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build wide reverse).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ RamTreeRecords.Cursor R N t ∧
      (∃ xs, ∃ order : WeightedOrder.Sorted root reverse bound weight xs, ∃ F,
        Columns A.columns (final parent order.order) t.data ∧ Records R.records F t.data ∧
        RamBoundaryLevel.JumpTree F (final parent order.order).link (finalDepth T order.order) ∧
        ∀ v : Fin N, RamTreeRecords.Row R v.val (finalDepth T order.order v) t.data) ∧
      (∀ v : Fin n, atCell t.data (A.weights.base + v.val) (weight v)) ∧
      Gather.Parents A.parents parent t.data ∧
      (∀ j, R.limit ≤ j → t.data[j]? = s.data[j]?) := by
  intro R
  obtain ⟨a, wa, _, ca, ra, _, _, cursor, ⟨xs, order, cols⟩, weightsA, parentsA, keepA⟩ :=
    Build.run_build wide input s A T reverse bound weight raw header weights parents bounded
  obtain ⟨b, rb, ready, memB⟩ := run_setup input a A room root cursor
  have phys : RamTreeRecords.ParentAt R (final parent order.order).link b.data := by
    intro v
    rw [memB]
    exact cols.links v
  have tree := final_tree T order.order
  obtain ⟨c, wc, _, cc, rc, _, _, cursorC, ⟨F, recs, model⟩, rows, _, keepC⟩ :=
    RamTreeRecords.Build.run_build (oneFits wide) input b R tree rfl
      (final_parent_earlier T order.order) ready phys
  have phases : PhasesRun input [Build.build wide reverse, setup,
      RamTreeRecords.Build.build (oneFits wide)] s (Phase.initial c) (wa+(9+(wc+1))) :=
    .cons ra (.cons rb (.cons rc .nil))
  obtain ⟨t, states, regs, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  have unchanged (j : Nat) (before : j < A.columns.limit) : t.data[j]? = a.data[j]? := by
    rw [mem, Phase.initial_data, keepC _ (Or.inl before), memB]
  have stored : Columns A.columns (final parent order.order) t.data := by
    have limit : A.columns.limit = A.columns.base+3*n+2*N := by
      unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass
      omega
    constructor
    · intro v
      unfold atCell
      rw [unchanged _ (by have := v.isLt; omega)]
      exact cols.parent v
    · intro v
      unfold atCell
      rw [unchanged _ (by unfold Banks.mass; have := v.isLt; omega)]
      exact cols.size v
    · intro v
      unfold atCell
      rw [unchanged _ (by unfold Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.top v
    · intro v
      unfold atCell
      rw [unchanged _ (by unfold Banks.links Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.links v
    · intro v
      unfold atCell
      rw [unchanged _ (by unfold Banks.labels Banks.links Banks.tops Banks.mass; have := v.isLt; omega)]
      exact cols.labels v
  refine ⟨t, _, states, ?_, ran, trace, peak, cursorC.carry (MicroTableBuild.linked_register_eq regs),
    ⟨xs, order, F, stored, ?_, model, ?_⟩, ?_, ?_, ?_⟩
  · unfold buildWork
    omega
  · rwa [mem, Phase.initial_data]
  · rwa [mem, Phase.initial_data]
  · intro v
    have sep := A.apart
    have throughParents := A.parents.before
    have before := A.edges.before
    have limit : A.columns.base ≤ A.columns.limit := by
      unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass
      omega
    unfold atCell
    rw [unchanged _ (by have := v.isLt; omega)]
    exact weightsA v
  · intro v
    have throughParents := A.parents.before
    have before := A.edges.before
    have limit : A.columns.base ≤ A.columns.limit := by
      unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass
      omega
    unfold atCell
    rw [unchanged _ (by have := v.isLt; omega)]
    exact parentsA v
  · intro j high
    have short : A.columns.limit ≤ j := by
      change A.columns.limit+3*N+N+N ≤ j at high
      omega
    rw [mem, Phase.initial_data, keepC _ (Or.inr high), memB, keepA _ short]

end PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.TreeRecords
