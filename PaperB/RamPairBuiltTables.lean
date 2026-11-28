module

public import PaperB.RamOrderedTreeBuild
public import PaperB.RamPairCandidate

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamPairBuiltTables

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamTreeSourceDirectory (source)
open RamStaticTreeBanks (placement banks tourWords retained_le_arena)
open RamLadder (atCell)
open RamForestProgram.DepthSeek (Records)
open _root_.EX24.PreStep (boundedJumpParent)

variable {bits inputCap workCap arena : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
variable {F : JumpForest} {valid : ValidJumpForest F}
local notation "M" => outerLayout bits inputCap workCap hi hw
local notation "n" => F.size
local notation "E" => tourWords n
local notation "W" => blockWidth E
local notation "K" => blockCount E W

def words (B : RamTreeRecords.Banks n arena) : Nat := (placement n (source B).limit).header + 12

def readLayout (B : RamTreeRecords.Banks n arena) (board : RamDropControl.Board bits workCap)
    (base records : Nat) (pin ptr : Word bits)
    (before : base+words B ≤ board.base.val)
    (pinBefore : pin.val < board.base.val) (ptrBefore : ptr.val < board.base.val) :
    RamPairCandidate.Layout bits workCap :=
  ⟨board, ⟨base, words B, Nat.le_trans before (Nat.le_trans (Nat.le_add_right _ _) board.fits)⟩,
    pin, ptr, records, .inl before, .inl pinBefore, .inl ptrBefore⟩

/-- Turn the static constructor's local prefix into the in-place
pair lookup's immutable input window. Only the proof views the prefix
as an array. The reader accesses it by address. -/
theorem installed (B : RamTreeRecords.Banks n arena)
    (room : (placement n (source B).limit).endOfArena ≤ arena)
    (fit : (placement n (source B).limit).endOfArena < 2^bits)
    (pos : 0 < n) (board : RamDropControl.Board bits workCap)
    (base records : Nat) (pin ptr : Word bits)
    (before : base+words B ≤ board.base.val)
    (pinBefore : pin.val < board.base.val) (ptrBefore : ptr.val < board.base.val)
    (earlier : ∀ v : Fin n, v ≠ (⟨0,pos⟩ : Fin n) → (boundedJumpParent valid v).val < v.val)
    (s : State M) (built : Array (Word bits))
    (builtTree : RamTreeStaticBuild.Resident B room fit (RamDropWeightInputs.validTree valid pos)
      earlier (queryCap := board.scratch.slot.words) (Nat.le_trans
        (Nat.le_trans (Nat.le_add_left _ _) board.scratch.slot.fits) hw) built)
    (atWindow : (readLayout B board base records pin ptr before pinBefore ptrBefore).window.view s.data =
      built.extract 0 (words B))
    (packed : Records records F s.data)
    (recordsBefore : records+3*n ≤ board.base.val)
    (readPtr : atCell s.data pin.val base) (scratchPtr : atCell s.data ptr.val board.scratch.base) :
    ∃ R : RamPairCandidate.Resident (readLayout B board base records pin ptr before pinBefore ptrBefore)
        valid pos s,
      R.tables.length = E ∧ R.tables.firstBase = (source B).first ∧
      R.tables.visitBase = (source B).visits ∧ R.tables.header = (placement n (source B).limit).header ∧
      R.tables.banks.euler.metadata.source = (placement n (source B).limit).tourDepth ∧
      R.tables.banks.micro.base = (placement n (source B).limit).minTable ∧
      R.tables.banks.euler.control = (placement n (source B).limit).blockDesc+4*K := by
  let S := source B
  let P := placement n S.limit
  let L := readLayout B board base records pin ptr before pinBefore ptrBefore
  let index := banks S pos room
  have length : E ≤ 2^bits := by
    change P.endOfArena < 2^bits at fit
    dsimp [P, placement] at fit
    omega
  have twice : W+W < 2^bits := by
    have size := RamStaticTreeBanks.width_le pos
    dsimp [P, placement] at fit
    omega
  have depth : n+W < 2^bits := by
    have size := RamStaticTreeBanks.width_le pos
    dsimp [P, placement] at fit
    unfold tourWords at size
    unfold tourWords at fit
    omega
  obtain ⟨_, live, ⟨levels⟩, euler, cols⟩ := builtTree
  have localEq :
      RamReadWindow.localInput L.window board.scratch.slot s =
        RamStaticEulerSeal.prefixInput (hi := Nat.le_of_lt (Nat.lt_of_le_of_lt (retained_le_arena S) fit))
          (hw := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) board.scratch.slot.fits) hw) built live := by
    unfold RamReadWindow.localInput RamStaticEulerSeal.prefixInput
    congr 1
  rw [← localEq] at levels euler cols
  let tables : RamPairCandidate.Tables L valid pos (RamReadWindow.localInput L.window board.scratch.slot s) :=
    ⟨E, W, Nat.log2 K, arena, P.header, S.first, S.visits, blockWidth_pos E, length, twice, depth,
      buildEulerColumns (RamDropWeightInputs.validTree valid pos), RamTreeRecords.Build.ladderOrder earlier,
      index.euler, euler, cols, levels⟩
  exact ⟨⟨tables,packed,.inl recordsBefore,readPtr,scratchPtr⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end PaperB.StaticLookup.RamPairBuiltTables
