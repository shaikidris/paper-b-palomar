module

public import PaperB.RamTreeStaticBuild
public import PaperB.RamTreeEuler

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamOrderedTreeBuild

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.DepthSeek (Records)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open RamStaticTreeBanks (placement)
open RamTreeSourceDirectory (source)
open LabelledQuotient (ValidDepthTree)
open OracleContract (L one_le_L)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => layout bits inputCap workCap hi hw

private theorem twoFits (wide : 16 < 2^bits) : 2 < 2^bits :=
  Nat.lt_trans (by decide : 2 < 16) wide

private def phases (wide : 16 < 2^bits) : List (Phase M) :=
  [RamTreeRecords.Build.build (Nat.lt_trans (by decide : 1 < 2) (twoFits wide)),
    RamTreeTraversal.Euler.build (twoFits wide), RamTreeStaticBuild.build wide]

/-- Start from a parent column ordered by vertex ID, and build the two
ordinary static tree readers in one arena. -/
def build (wide : 16 < 2^bits) : Phase M := pipelinePhase (phases wide)

theorem run_build (wide : 16 < 2^bits) (input : Input M) (s : State M)
    (B : RamTreeRecords.Banks n workCap)
    (A : RamTreeTraversal.Banks (bits := bits) B)
    (room : (placement n (source B).limit).endOfArena ≤ workCap)
    (fit : (placement n (source B).limit).endOfArena < 2^bits)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (tree : ValidDepthTree root parent depth) (rootId : root.val = 0)
    (earlier : ∀ v, v ≠ root → (parent v).val < v.val)
    (entry : RamTreeRecords.Build.InputAt B s)
    (parents : RamTreeRecords.ParentAt B parent s.data)
    {queryCap : Nat} (queryFit : queryCap ≤ 2^bits) :
    ∃ t work states, work ≤ 21700*(n*L n) ∧
      run (build wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      RamTreeStaticBuild.Resident B room fit tree earlier queryFit t.data ∧
      RamTreeRecords.ParentAt B parent t.data ∧
      (∃ F, Records B.records F t.data ∧ RamBoundaryLevel.JumpTree F parent depth) := by
  let two := twoFits wide
  let one := Nat.lt_trans (by decide : 1 < 2) two
  obtain ⟨a, wa, _, ca, ra, _, _, cursor, ⟨F, recA, model⟩, rows, parA, _⟩ :=
    RamTreeRecords.Build.run_build one input s B tree rootId earlier entry parents
  obtain ⟨b, wb, _, cb, rb, _, _, header, euler, keepB⟩ :=
    RamTreeTraversal.Euler.run_build two input a A tree rootId cursor parA (fun v => (rows v).depth)
  have keep (j : Nat) (lower : 3 ≤ j) (upper : j < B.limit) : b.data[j]? = a.data[j]? :=
    keepB j lower upper
  have parentB : RamTreeRecords.ParentAt B parent b.data := by
    intro v
    have low := A.headerBefore
    have sep := B.apart
    have vertex := v.isLt
    unfold RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
      at keep
    unfold RamLadder.atCell
    rw [keep _ (by omega) (by omega)]
    exact parA v
  have rowsB (v : Fin n) : RamTreeRecords.Row B v.val (depth v) b.data := by
    have low := A.headerBefore
    have sep := B.apart
    have vertex := v.isLt
    constructor
    · unfold RamLadder.atCell
      rw [keep _ (by unfold RamTreeRecords.Banks.rank; omega)
        (by unfold RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth; omega)]
      exact (rows v).rank
    · unfold RamLadder.atCell
      rw [keep _ (by unfold RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank; omega)
        (by unfold RamTreeRecords.Banks.limit; omega)]
      exact (rows v).depth
  have recordWidth := model.size
  have recB : Records B.records F b.data := by
    refine ⟨recA.valid, by rw [b.data_size, ← a.data_size]; exact recA.fit, ?_, ?_, ?_⟩
    all_goals
      intro j h
      have lo := A.headerBefore
      have sep := B.apart
      unfold RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank at keep
      rw [keep _ (by omega) (by omega)]
    · exact recA.parent j h
    · exact recA.depth j h
    · exact recA.jump j h
  obtain ⟨c, wc, _, cc, rc, _, _, keepC, resident⟩ :=
    RamTreeStaticBuild.run_build wide input b B room fit tree earlier header parentB rowsB euler recB model queryFit
  let total := wa+(wb+(wc+1))
  have chain : PhasesRun input (phases wide) s (Phase.initial c) total :=
    .cons ra (.cons rb (.cons rc .nil))
  obtain ⟨t, states, _, mem, ran, trace, peak⟩ := run_pipeline chain
  have pos : 0 < n := Nat.zero_lt_of_lt root.isLt
  have nL : n ≤ n*L n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (one_le_L n)
  have bound : total ≤ 21700*(n*L n) := by dsimp [total]; omega
  have readBack (j : Nat) (h : j < B.limit) : t.data[j]? = b.data[j]? := by
    rw [mem, Phase.initial_data, keepC j (by
      unfold RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
      omega)]
  refine ⟨t,total,states,bound,?_,?_,peak,?_,?_,F,?_,model⟩
  · simpa only [build, pipelinePhase_code] using ran
  · simpa only [build, pipelinePhase_code] using trace
  · rwa [mem, Phase.initial_data]
  · intro v
    unfold RamLadder.atCell
    rw [readBack _ (by
      have sep := B.apart
      have vertex := v.isLt
      unfold RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
      omega)]
    exact parentB v
  · refine ⟨recB.valid, by rw [t.data_size, ← b.data_size]; exact recB.fit, ?_, ?_, ?_⟩
    all_goals
      intro j h
      unfold RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank at readBack
      rw [readBack _ (by omega)]
    · exact recB.parent j h
    · exact recB.depth j h
    · exact recB.jump j h

end PaperB.StaticLookup.RamOrderedTreeBuild
