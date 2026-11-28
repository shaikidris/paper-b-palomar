module

public import PaperB.RamOwnerLookupPlacement

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace PaperB.StaticLookup.RamOwnerLookupFront

open Machine (Word)
open RamProgram RamProgram.FixedROM
open LabelledQuotient
open ForestHead (Vertex)
open RamForestProgram.RawBuild (RawQuotientInput ForestColumns ranksBase labelsBase)
open RamForestProgram.Sweep (slNext)
open RamWeightedSlices (outerLayout)
open RamOwnerLookupPlacement
open RamQuotientSeed (image Sources Registers)
open RamQuotientSources (smallInput)
open RamQuotientWindows (Windows)
open RamCanonicalDrops (PackedDrops NumberedColumns)
open ExitActualContract (ActualBuiltBank)
open ExitMap.JumpMapRoute.StoredExit (Region DecodedOccupied)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

def build (wide : 2500 < 2 ^ bits) : Phase M :=
  (occurrenceProgram wide).link ((dropProgram wide).link (reload wide))

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : ForestDictionary.Rows H} {order : Array (Vertex H)} {orderSize : order.size = H.vertexCount}
variable {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
variable {r : OrderedReaderResult p order orderSize rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}
variable (B : ActualBuiltBank H p order orderSize rank large r entryRank rankArc flat bits endpoints)
local notation "n" => B.bundle.F.size
local notation "Number" => Occurrence.ActualBuiltBank.numbering B
local notation "Occ" => Occurrence.ActualBuiltBank.occurrenceForest B

private theorem keepTable {before after : Array (Word bits)} {count floor records bases top : Nat}
    (table : TableAt before count floor records bases top)
    (frame : ∀ j, j < 33 → after[j]? = before[j]?) :
    TableAt after count floor records bases top := by
  intro q hq
  have bound : q.1 < 33 := by
    simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [frame _ bound]
  exact table q hq

/-- Run the complete native source stage and initialize the lookup
constructor's registers, with all owner addresses read at runtime. -/
theorem run_build (wide : 2500 < 2 ^ bits) (input : Input M)
    (raw : RawQuotientInput (smallInput input) H) (s : State M)
    (forest : ForestColumns H rank B.bundle.F s.data)
    (number : NumberedColumns (Number) s.data)
    (R : Region bits s.data.size)
    (decoded : DecodedOccupied s.data R B.bundle.F B.ref B.wFit.tags B.live)
    (O : Occurrence.Scan.Banks n workCap)
    (mapAt : O.records = R.base.val)
    {floor bases top : Nat} (outAt : O.output = occurrence floor n)
    (table : TableAt s.data n floor O.records bases top)
    (tableBelow : 33 ≤ floor)
    (above : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ floor)
    (word : workCap < 2 ^ bits)
    (C : Windows n workCap) (S : Sources n C.weighted.base)
    (sourceAt : S.records = RamForestProgram.RawBuild.jumpBase H.vertexCount H.arcCount ∧
      S.drops = floor + 4 ∧ S.occurrence = O.output)
    (windows : C.weighted.drops.base = dropWindow floor n ∧
      C.weighted.lower.base = lowerWindow floor n ∧ C.weighted.upper.base = upperWindow floor n) :
    let K := RamCanonicalDropPack.banks H.vertexCount H.arcCount n floor workCap forest.occupied above
      (by have := O.fits; unfold occurrence at outAt; omega)
    ∃ t work states, work ≤ 426 * n + 123 ∧
      run (build wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      RamPairLabels.Columns (Number) (ranksBase H.vertexCount H.arcCount)
        (labelsBase H.vertexCount H.arcCount) t.data ∧
      RamDropSlots.KeyColumns (Number) K t.data ∧ RamDecodeDrops.Directory K t.data ∧
      PackedDrops (Number) K t.data ∧ Occurrence.Scan.PackedTree (Occ) O.output t.data ∧
      Registers C.weighted S top t ∧
      RamQuotientHeader.Values ⟨K.left,K.records,dropDirectory floor n,occurrenceDirectory floor n,top,bases⟩
        K.right (scratch floor n) t ∧
      (∀ j, (j < floor ∨ floor + 4 + 5 * n ≤ j) →
        (j < O.output ∨ O.row n ≤ j) → t.data[j]? = s.data[j]?) := by
  intro K
  have outEnd : O.row n < 2 ^ bits := by
    have room := O.fits
    exact Nat.lt_of_le_of_lt room word
  obtain ⟨a, wa, _, costA, ranA, _, _, occ, frameA⟩ :=
    run_occurrenceProgram wide input s B R decoded O mapAt outAt table forest.count outEnd
  have hOrder : floor + 4 + 5 * n = O.output := outAt.symm
  have bankFrame (j : Nat) (hj : j < labelsBase H.vertexCount H.arcCount + H.vertexCount) :
      a.data[j]? = s.data[j]? := frameA j (.inl (by omega))
  have colsA := RamForestDropColumns.keepColumns forest (by rw [a.data_size, s.data_size]) bankFrame
  have keysA := number.keep forest.occupied bankFrame
  have tableA := keepTable table (fun j hj => frameA j (.inl (by omega)))
  have dropRoom : floor + 4 + 5 * n ≤ workCap := by have := O.fits; omega
  obtain ⟨b, wb, _, costB, ranB, _, _, lab, keys, dir, drops, frameB⟩ :=
    run_dropProgram wide input raw a B colsA keysA tableA above dropRoom word
  change RamDropSlots.KeyColumns (Number) K b.data at keys
  change RamDecodeDrops.Directory K b.data at dir
  change PackedDrops (Number) K b.data at drops
  have tableB := keepTable tableA (fun j hj => frameB j (.inl (by omega)))
  have countB : RamLadder.atCell b.data slNext n := by
    unfold RamLadder.atCell
    rw [frameB _ (.inl (by unfold slNext; omega)), frameA _ (.inl (by unfold slNext; omega))]
    exact forest.count
  have desc : K.descriptor = floor := rfl
  have sourceB : S.records = K.records ∧ S.drops = K.rows ∧ S.occurrence = occurrence floor n :=
    ⟨sourceAt.1, sourceAt.2.1, sourceAt.2.2.trans outAt⟩
  obtain ⟨c, _, ranC, _, _, regsC, queryC, memC⟩ :=
    run_reload wide input b C S K desc sourceB windows tableB countB dir
  let tail := (dropProgram (hi := hi) (hw := hw) wide).link (reload wide)
  obtain ⟨bc, _, regsBC, memBC, ranBC, _, _⟩ :=
    run_linked_pair (dropProgram wide) (reload (hi := hi) (hw := hw) wide).code
      (Nat.zero_lt_of_lt (reload (hi := hi) (hw := hw) wide).haltFits) ranB ranC
  obtain ⟨t, trace, regsT, memT, ran, success, peak⟩ :=
    run_linked_pair (occurrenceProgram wide) tail.code
      (Nat.zero_lt_of_lt tail.haltFits) ranA ranBC
  have mem : t.data = b.data := memT.trans (memBC.trans memC)
  have img : image t = image c := by
    simp only [image, reg, readReg, regsT.trans regsBC, memT.trans memBC]
  refine ⟨t, wa + (wb + 33), trace, by omega, ran, success, peak,
    mem.symm ▸ lab, mem.symm ▸ keys, mem.symm ▸ dir, mem.symm ▸ drops, ?_, ?_, ?_, ?_⟩
  · apply RamQuotientHeader.keep_occurrence occ
    intro j hj
    rw [mem, frameB _ (.inr (by omega))]
  · exact ⟨by rw [img]; exact regsC.count, by rw [img]; exact regsC.records,
      by rw [img]; exact regsC.drops, by rw [img]; exact regsC.occurrence,
      by rw [img]; exact regsC.first, by rw [img]; exact regsC.second,
      by rw [img]; exact regsC.third, by rw [img]; exact regsC.ceiling⟩
  · exact ⟨by rw [img]; exact queryC.first, by rw [img]; exact queryC.second,
      by rw [img]; exact queryC.drop, by rw [img]; exact queryC.occurrence,
      by rw [img]; exact queryC.bases, by rw [img]; exact queryC.scratchPtr⟩
  · intro j dSafe oSafe
    rw [mem, frameB j dSafe, frameA j oSafe]

end PaperB.StaticLookup.RamOwnerLookupFront
