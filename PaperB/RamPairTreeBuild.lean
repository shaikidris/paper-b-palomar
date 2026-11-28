module

public import PaperB.RamPairBuiltTables
public import PaperB.RamStridedColumn

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamPairTreeBuild

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.DepthSeek (Records)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLadder (atCell)
open RamTreeSourceDirectory (source)
open RamStaticTreeBanks (placement)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open OracleContract (L one_le_L)
open _root_.EX24.PreStep (boundedJumpParent)

def arenaWords (n : Nat) : Nat := 1600*n

def banks (n : Nat) (positive : 0 < n) : RamTreeRecords.Banks n (arenaWords n) :=
  ⟨3+3*n,3+4*n,by omega,by unfold arenaWords; omega⟩

def projection (n : Nat) (positive : 0 < n) : RamStridedColumn.Banks (arenaWords n) :=
  ⟨n,3,3,(banks n positive).parent,by simp [banks],by decide,by simp [banks,arenaWords]; omega⟩

theorem arena_fits {n : Nat} (positive : 0 < n) :
    (placement n (source (banks n positive)).limit).endOfArena ≤ arenaWords n := by
  have bound := RamStaticTreeBanks.arena_le positive (source (banks n positive)).limit
  simp only [source, RamTreeSourceDirectory.directoryBase, RamTreeTraversal.entryBase,
    RamTreeTraversal.visitBase, RamTreeTraversal.firstBase, RamTreeRecords.Banks.limit,
    RamTreeRecords.Banks.depth, RamTreeRecords.Banks.rank, RamTreeLayoutInit.directoryWords, banks] at bound ⊢
  unfold arenaWords
  omega

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => layout bits inputCap workCap hi hw

private theorem litFit (wide : 16 < 2^bits) (k : Nat) (small : k ≤ 3) : k < 2^bits :=
  Nat.lt_of_le_of_lt small (Nat.lt_trans (by decide : 3 < 16) wide)

private def lit (wide : 16 < 2^bits) (k : Nat) (small : k ≤ 3) : Word bits :=
  ⟨k, litFit wide k small⟩

private def projectOps (wide : 16 < 2^bits) : List (Op bits) :=
  [.constant 2 (lit wide 3 (by decide)), .constant 3 (lit wide 2 (by decide)), .read 1 3,
    .add 3 1 1, .add 3 3 1, .add 3 3 2, .constant 4 (lit wide 3 (by decide)),
    .constant 5 (lit wide 1 (by decide)), .constant 0 0]

private def prepareOps (wide : 16 < 2^bits) : List (Op bits) :=
  [.constant 2 (lit wide 2 (by decide)), .read 0 2, .constant 1 (lit wide 3 (by decide)),
    .add 2 0 0, .add 2 2 0, .add 1 1 2, .add 2 1 0]

private def phases (wide : 16 < 2^bits) : List (Phase M) :=
  [RamLayoutStraight.phase (projectOps wide), RamStridedColumn.scan,
    RamLayoutStraight.phase (prepareOps wide), RamOrderedTreeBuild.build wide]

/-- The size is stored at cell 2, followed by the packed jump records.
    Both local tree indexes are built from those records. -/
def build (wide : 16 < 2^bits) : Phase M := pipelinePhase (phases wide)

private def image (s : State M) : Image :=
  ⟨fun r => (reg s r).val, fun i => (s.data[i]?).map Fin.val⟩

private theorem represents (s : State M) : Represents s (image s) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem parent_earlier {F : JumpForest} (valid : ValidJumpForest F) (positive : 0 < F.size)
    (v : Fin F.size) (nonroot : v ≠ (⟨0,positive⟩ : Fin F.size)) :
    (boundedJumpParent valid v).val < v.val := by
  have vPos : 0 < v.val :=
    Nat.pos_of_ne_zero (fun zero => nonroot (Fin.ext zero))
  exact (valid.exists_forestInvariant.choose_spec.nodes v.val v.isLt).pos_parent_lt vPos

private theorem unchanged {s t : State M} {ops : List (Op bits)}
    (r : Represents t (eval ops (image s))) (noStores : ∀ j, (eval ops (image s)).cell j = (image s).cell j) :
    t.data = s.data := by
  apply Array.ext_getElem?
  intro j
  apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
  exact (r.2 j).trans (noStores j)

theorem run_build {F : JumpForest} (valid : ValidJumpForest F) (positive : 0 < F.size)
    (wide : 16 < 2^bits) (word : arenaWords F.size < 2^bits)
    {hi : inputCap ≤ 2^bits} {hw : arenaWords F.size ≤ 2^bits}
    (input : Input (layout bits inputCap (arenaWords F.size) hi hw))
    (s : State (layout bits inputCap (arenaWords F.size) hi hw))
    (count : atCell s.data 2 F.size) (raw : Records 3 F s.data)
    {queryCap : Nat} (queryFit : queryCap ≤ 2^bits) :
    ∃ t work states, work ≤ 21730*(F.size*L F.size) ∧
      run (build wide).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (build wide).code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint (layout bits inputCap (arenaWords F.size) hi hw) ∧
      RamTreeStaticBuild.Resident (banks F.size positive) (arena_fits positive)
        (Nat.lt_of_le_of_lt (arena_fits positive) word) (RamDropWeightInputs.validTree valid positive)
        (parent_earlier valid positive) queryFit t.data := by
  let n := F.size
  let B := banks n positive
  let P := projection n positive
  let I := image s
  have countI : (image s).cell (2 : Nat) = some n := count
  have projectSafe : Fits (arenaWords n) (projectOps wide) I := by
    simp [projectOps, Fits, Op.fits, Op.eval, Image.setReg, lit, I]
    rw [countI]
    simp
    unfold arenaWords at word ⊢
    omega
  obtain ⟨a, _, ra, _, _, outA⟩ :=
    RamLayoutStraight.run_phase input s (projectOps wide) (represents s) projectSafe
  have dataA : a.data = s.data := unchanged outA (by intro j; rfl)
  have cursor : RamStridedColumn.Cursor P 0 a := by
    unfold RamStridedColumn.Cursor
    simp only [outA.1, P, projection, banks]
    simp [eval, projectOps, Op.eval, Image.setReg, lit]
    rw [countI]
    simp
    omega
  have parentA : RamStridedColumn.Source P (fun x => (boundedJumpParent valid x).val) a.data := by
    intro v
    unfold RamLadder.atCell
    rw [dataA]
    exact raw.parent v.val v.isLt
  have destFit : P.dest+P.count < 2^bits := Nat.lt_of_le_of_lt P.fits word
  obtain ⟨b, _, rb, _, _, dense, keepB, _⟩ :=
    RamStridedColumn.run_scan input P destFit (fun x => (boundedJumpParent valid x).val) a cursor parentA
  have parentB : RamTreeRecords.ParentAt B (boundedJumpParent valid) b.data := dense
  have countB : (image b).cell 2 = some n := by
    change (b.data[2]?).map Fin.val = some n
    rw [keepB _ (.inl (by change 2 < 3+3*n; omega)), dataA]
    exact count
  have readySafe : Fits (arenaWords n) (prepareOps wide) (image b) := by
    simp [prepareOps, Fits, Op.fits, Op.eval, Image.setReg, lit]
    rw [countB]
    simp
    unfold arenaWords at word ⊢
    omega
  obtain ⟨c, _, rc, _, _, outC⟩ :=
    RamLayoutStraight.run_phase input b (prepareOps wide) (represents b) readySafe
  have dataC : c.data = b.data := unchanged outC (by intro j; rfl)
  have entry : RamTreeRecords.Build.InputAt B c := by
    constructor <;> rw [outC.1] <;>
      simp [eval, prepareOps, Op.eval, Image.setReg, lit, countB, B, banks] <;> omega
  have traversal : RamTreeTraversal.Banks (bits := bits) B := by
    have localRoom : B.limit+11*n+2 ≤ arenaWords n := by
      simp only [B, banks, RamTreeRecords.Banks.limit, RamTreeRecords.Banks.depth, RamTreeRecords.Banks.rank, arenaWords]
      omega
    exact ⟨localRoom, Nat.lt_of_le_of_lt localRoom word, by change 3 ≤ 3+3*n; omega⟩
  obtain ⟨d, w, _, cost, rd, _, _, resident, _, _⟩ :=
    RamOrderedTreeBuild.run_build wide input c B traversal (arena_fits positive)
      (Nat.lt_of_le_of_lt (arena_fits positive) word) (RamDropWeightInputs.validTree valid positive)
      rfl (parent_earlier valid positive) entry (dataC.symm ▸ parentB) queryFit
  let total := 10+((7*n+2)+(8+(w+1)))
  have chain : PhasesRun input (phases wide) s (Phase.initial d) total :=
    .cons ra (.cons rb (.cons rc (.cons rd .nil)))
  obtain ⟨t, states, _, mem, ran, trace, peak⟩ := run_pipeline chain
  have nL : n ≤ n*L n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (one_le_L n)
  refine ⟨t,total,states,?_,?_,?_,peak,?_⟩
  · change total ≤ 21730*(n*L n)
    change w ≤ 21700*(n*L n) at cost
    dsimp [total]
    omega
  · simpa only [build, pipelinePhase_code] using ran
  · simpa only [build, pipelinePhase_code] using trace
  · rwa [mem, Phase.initial_data]

end PaperB.StaticLookup.RamPairTreeBuild
