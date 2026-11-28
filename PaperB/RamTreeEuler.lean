module

public import PaperB.RamTreeTraversal
public import PaperB.RamEulerLCA
public import PaperB.RamEulerScatterLoop

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamTreeTraversal.Euler

open LabelledQuotient
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

variable {N bits workCap : Nat}

variable {B : RamTreeRecords.Banks N workCap}

def scatterBanks (A : Banks (bits := bits) B) : RamEulerScatter.Banks bits workCap N := by
  have room := A.room
  have fit := A.wordFit
  have apart := B.apart
  simp only [RamTreeRecords.Banks.limit, RamTreeRecords.Banks.depth, RamTreeRecords.Banks.rank] at room fit
  refine ⟨visitBase B, firstBase B, B.parent, B.depth, entryBase B, stopBase B,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try simp only [stopBase, entryBase, visitBase, firstBase, RamTreeRecords.Banks.limit,
      RamTreeRecords.Banks.depth, RamTreeRecords.Banks.rank] at *
  all_goals first
    | omega
    | exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
    | exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

variable {inputCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def lit (wide : 2 < 2 ^ bits) (k : Nat) (fit : k ≤ 2) : Word bits :=
  ⟨k, Nat.lt_of_le_of_lt fit wide⟩

private def setupOps (wide : 2 < 2 ^ bits) : List (Op bits) :=
  [.constant 7 0, .read 11 7, .constant 7 (lit wide 1 (by decide)), .read 12 7,
    .constant 7 (lit wide 2 (by decide)), .read 9 7, .add 13 12 9,
    .constant 7 (lit wide 1 (by decide)), .add 1 13 7, .add 0 1 9,
    .add 13 0 9, .add 13 13 9, .add 14 13 9]

private def setup (wide : 2 < 2 ^ bits) : Phase M := RamLayoutStraight.phase (setupOps wide)

set_option linter.unusedSimpArgs false in
private theorem run_setup (wide : 2 < 2 ^ bits) (input : Input M) (s : State M)
    (A : Banks (bits := bits) B) (header : Header B s.data) :
    ∃ t, run (setup wide).code input 14 (Phase.initial s) = some ⟨t, 14⟩ ∧
      RamEulerScatter.BanksAt (scatterBanks A) t ∧ t.data = s.data := by
  let I : Image := ⟨fun r => (reg s r).val, fun j => (s.data[j]?).map Fin.val⟩
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have parent : I.cell 0 = some B.parent := header.parent
  have depth : I.cell 1 = some B.depth := header.depth
  have count : I.cell 2 = some N := header.count
  have fit := A.wordFit
  have room := A.room
  have lo := A.headerBefore
  have sep := B.apart
  have safe : Fits workCap (setupOps wide) I := by
    simp [setupOps, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell, lit, parent, depth, count]
    simp only [RamTreeRecords.Banks.limit, RamTreeRecords.Banks.depth, RamTreeRecords.Banks.rank] at *
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (setupOps wide) init safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [out.1 0]
    change (I.cell 1).getD 0 + (I.cell 2).getD 0 + 1 + (I.cell 2).getD 0 = visitBase B
    rw [depth, count]
    rfl
  · rw [out.1 1]
    change (I.cell 1).getD 0 + (I.cell 2).getD 0 + 1 = firstBase B
    rw [depth, count]
    rfl
  · rw [out.1 11]
    change (I.cell 0).getD 0 = B.parent
    rw [parent]; rfl
  · rw [out.1 12]
    change (I.cell 1).getD 0 = B.depth
    rw [depth]; rfl
  · rw [out.1 13]
    change (I.cell 1).getD 0 + (I.cell 2).getD 0 + 1 + (I.cell 2).getD 0 +
      (I.cell 2).getD 0 + (I.cell 2).getD 0 = entryBase B
    rw [depth,count]
    unfold entryBase visitBase firstBase RamTreeRecords.Banks.limit
    simp <;> omega
  · rw [out.1 14]
    change (I.cell 1).getD 0 + (I.cell 2).getD 0 + 1 + (I.cell 2).getD 0 +
      (I.cell 2).getD 0 + (I.cell 2).getD 0 + (I.cell 2).getD 0 = stopBase B
    rw [depth,count]
    unfold stopBase entryBase visitBase firstBase RamTreeRecords.Banks.limit
    simp <;> omega
  · apply Array.ext_getElem?
    intro j
    exact Option.map_injective (f := (Fin.val : Word bits → Nat))
      (fun _ _ eq => Fin.ext eq) (out.2 j)

private theorem below (A : Banks (bits := bits) B) {j : Nat} (lo : j ≤ B.limit) :
    (scatterBanks A).outside j := by
  change (_ ∨ _) ∧ (_ ∨ _)
  exact ⟨Or.inl (by change j < visitBase B; unfold visitBase firstBase; omega),
    Or.inl (by change j < firstBase B; unfold firstBase; omega)⟩

/-- Traverse once to obtain exact entry and stop positions, then
scatter the DFS events into the packed Euler and first-occurrence columns. -/
def build (wide : 2 < 2 ^ bits) : Phase M :=
  pipelinePhase [RamTreeTraversal.build, setup wide,
    RamEulerScatter.scatterPhase (Nat.lt_trans (by decide : 1 < 2) wide)]

theorem run_build (wide : 2 < 2 ^ bits) (input : Input M) (s : State M) (A : Banks (bits := bits) B)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) (rootId : root.val = 0)
    (cursor : RamTreeRecords.Cursor B N s) (parents : RamTreeRecords.ParentAt B parent s.data)
    (depths : ∀ v, atCell s.data (B.depth + v.val) (depth v)) :
    ∃ t work states, work ≤ 138*N + 95 ∧
      run (build wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ Header B t.data ∧
      RamEulerLCA.Columns (buildEulerColumns tree) (firstBase B) (visitBase B) t.data ∧
      (∀ j, 3 ≤ j → j < B.limit → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, wa, _, ca, ra, _, _, header, intervals, keepA⟩ :=
    RamTreeTraversal.run_build input s A tree rootId cursor parents
  obtain ⟨b, rb, banks, memB⟩ := run_setup wide input a A header
  have depLo : 3 ≤ B.depth := by
    have h := B.apart
    have lo := A.headerBefore
    unfold RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
    omega
  have source : RamEulerScatter.PackedTree (scatterBanks A) root parent depth (Phase.initial b).data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have j : firstBase B - 1 = B.limit := by unfold firstBase; omega
      change (b.data[firstBase B-1]?).map Fin.val = some N
      rw [j,memB]
      exact header.eulerCount
    · intro v
      have fit := v.isLt
      have past := B.apart
      have later : B.records ≤ B.limit := by
        unfold RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
        omega
      change atCell b.data (B.parent+v.val) (parent v).val
      unfold atCell
      rw [memB, keepA _ (by have := A.headerBefore; omega) (by omega)]
      exact parents v
    · intro v
      have fit := v.isLt
      change atCell b.data (B.depth + v.val) (depth v)
      unfold atCell
      rw [memB, keepA _ (by omega) (by unfold RamTreeRecords.Banks.limit; omega)]
      exact depths v
    · intro v
      change atCell b.data (entryBase B+v.val) (LabelledQuotient.entry root parent depth v)
      rw [memB]
      exact intervals.entry v
    · intro v
      change atCell b.data (stopBase B+v.val)
        (LabelledQuotient.entry root parent depth v + (dfsSubtree root parent depth v).length)
      rw [memB]
      exact intervals.stop v
  have banksInit : RamEulerScatter.BanksAt (scatterBanks A) (Phase.initial b) :=
    ⟨banks.euler, banks.first, banks.parent, banks.depth, banks.entry, banks.stop⟩
  let small : 1 < 2 ^ bits := Nat.lt_trans (by decide : 1 < 2) wide
  obtain ⟨c, _, rc, _, _, first, visits, keepC⟩ :=
    RamEulerScatter.run_euler_scatter tree small input source banksInit rfl
  have phases : PhasesRun input [RamTreeTraversal.build, setup wide,
      RamEulerScatter.scatterPhase small] s (Phase.initial c) (wa+(14+(25*N+6+1))) :=
    .cons ra (.cons rb (.cons rc .nil))
  obtain ⟨t, states, _, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  refine ⟨t, _, states, by omega, ran, trace, peak, header.keep ?_, ?_, ?_⟩
  · intro j loc
    have h := A.headerBefore
    have sep := B.apart
    have lim : B.records ≤ B.limit := by
      unfold RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
      omega
    rw [mem, Phase.initial_data, keepC j (below A (by omega)), Phase.initial_data, memB]
  · rw [mem, Phase.initial_data]
    exact RamEulerLCA.Columns.of_scatter tree first visits
  · intro j low high
    rw [mem, Phase.initial_data, keepC j (below A (Nat.le_of_lt high)), Phase.initial_data,
      memB, keepA _ low high]

end PaperB.StaticLookup.RamTreeTraversal.Euler
