module

public import PaperB.RamForestHandoff
public import PaperB.RamExitBankView
public import PaperB.RamQuotientArena

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamOwnerLookupHandoff

open Machine (Word)
open LabelledQuotient
open ForestHead (Vertex)
open RamProgram RamProgram.FixedROM
open RamForestProgram.RawBuild
open RamForestProgram.Sweep (slNext)
open RamProgram.ExitSummaryBuild (ramBankRegion)
open ExitActualContract
open ExitMap.Retention (rankBound_mono)
open ExitMap.JumpMapRoute.StoredExit
open ExitMap.SealedPriorBase (BaseView)
open RamCanonicalDrops (NumberedColumns)

variable {bits : Nat} {M : Layout bits}
variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {rank : Vertex H → Nat} {F : JumpForest} {before : Array (Word bits)}
variable {entryRank : Fin H.origVertexCount → Nat} {endpoints : Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat}

/-- Restore the count and expose the inputs to the quotient lookup
constructor on one machine state. The retained forest and the lifted exit
summary use the same ordered-reader result and physical pair numbering. -/
theorem finish_steps {code : Program M} {input : Input M}
    (completed : CompletedSweep H rank F before) (forest : ForestColumns H rank F before)
    (C : ActualSealedContract H completed.rows completed.order completed.orderSize rank
      completed.large completed.reader entryRank rankArc flat bits endpoints)
    (src dst tmp : Fin M.registerCount) (distinct : dst ≠ tmp)
    {s : State M} {entry header offset : Nat}
    (placed : Placed code entry [.loadData tmp src, .storeData dst tmp])
    (start : s.pc = entry) (room : entry + 2 < code.size)
    (srcAt : (reg s src).val = header + 2) (dstAt : (reg s dst).val = slNext)
    (headerCount : (s.data[header + 2]?).map Fin.val = some completed.reader.out.tables.next)
    (sameSize : s.data.size = before.size)
    (source : ∀ j, ranksBase H.vertexCount H.arcCount ≤ j →
      j < labelsBase H.vertexCount H.arcCount + H.vertexCount →
      s.data[j]? = before[j]?)
    {native : Array (Word bits)}
    (nativeFit : 19 * completed.reader.out.tables.next ≤ native.size)
    (nativeWord : 19 * completed.reader.out.tables.next ≤ 2 ^ bits)
    (sealFit : 19 * completed.reader.out.tables.next + 6 * C.built.bases.data.size ≤ native.size)
    (decoded : DecodedOccupied native
      (ramBankRegion native completed.reader.out.tables.next nativeFit nativeWord)
      C.built.bundle.F C.built.ref C.wFit.tags C.built.live)
    (sealed : ExitMap.SealedPriorBase.Placed C.wFit C.built.bases.data
      (fun v => ⟨rankBound_mono (Nat.le_max_right _ _) (C.baseBound v).1,
        rankBound_mono (Nat.le_max_right _ _) (C.baseBound v).2⟩) native
      ⟨19 * completed.reader.out.tables.next, sealFit⟩)
    (aboveCount : slNext < offset)
    (fit : offset + 19 * completed.reader.out.tables.next + 6 * C.built.bases.data.size ≤ M.workCap)
    (slice : ∀ j < 19 * completed.reader.out.tables.next + 6 * C.built.bases.data.size,
      s.data[offset + j]? = native[j]?) :
    ∃ t, Steps code input 2 s t ∧ t.pc = entry + 2 ∧
      (∀ j, j ≠ slNext → t.data[j]? = s.data[j]?) ∧
      (∀ k, k ≠ tmp → reg t k = reg s k) ∧
      ForestColumns H rank C.built.bundle.F t.data ∧
      NumberedColumns (Occurrence.ActualBuiltBank.numbering C.built) t.data ∧
      ∃ R : Region bits t.data.size, ∃ B : BaseView C.built.bases.data.size t.data.size,
        R.base.val = offset + completed.reader.out.tables.next ∧
        B.start = offset + 19 * completed.reader.out.tables.next ∧
        DecodedOccupied t.data R C.built.bundle.F C.built.ref C.wFit.tags C.built.live ∧
        ExitMap.SealedPriorBase.Placed C.wFit C.built.bases.data
          (fun v => ⟨rankBound_mono (Nat.le_max_right _ _) (C.baseBound v).1,
            rankBound_mono (Nat.le_max_right _ _) (C.baseBound v).2⟩) t.data B := by
  let N := completed.reader.out.tables.next
  obtain ⟨oldForest, oldNumber⟩ := RamQuotientArena.numbering_from_completed completed C.built forest
  obtain ⟨t, steps, pc, frame, regs, count, _⟩ :=
    RamForestHandoff.restoreCount_steps (input := input) completed forest src dst tmp distinct placed
      start room srcAt dstAt headerCount sameSize source
  have low : slNext < ranksBase H.vertexCount H.arcCount := by
    unfold slNext ranksBase orderBase stampsBase indegBase csrArenaWords
    omega
  have keep (j : Nat) (lo : ranksBase H.vertexCount H.arcCount ≤ j)
      (hi : j < labelsBase H.vertexCount H.arcCount + H.vertexCount) :
      t.data[j]? = before[j]? := (frame j (by omega)).trans (source j lo hi)
  have sameSizeT : t.data.size = before.size := (t.data_size.trans s.data_size.symm).trans sameSize
  have columns := oldForest.keep sameSizeT count keep
  have loB : ranksBase H.vertexCount H.arcCount ≤ backFstBase H.vertexCount H.arcCount := by
    unfold backFstBase jumpBase dictBase candSndBBase candFstBBase candSndABase candFstABase
      predBufBase rowEndBase rowStartBase
    omega
  have spanL : backFstBase H.vertexCount H.arcCount + C.built.bundle.F.size ≤
      backSndBase H.vertexCount H.arcCount := by
    unfold backSndBase
    have := columns.occupied
    omega
  have spanR : backSndBase H.vertexCount H.arcCount + C.built.bundle.F.size ≤
      labelsBase H.vertexCount H.arcCount := by
    unfold labelsBase
    have := columns.occupied
    omega
  have labelLo : ranksBase H.vertexCount H.arcCount ≤ labelsBase H.vertexCount H.arcCount := by omega
  have numbered : NumberedColumns (Occurrence.ActualBuiltBank.numbering C.built) t.data := by
    constructor
    · intro a
      have := a.isLt
      unfold RamLadder.atCell
      rw [keep _ (by omega) (by omega)]
      exact oldNumber.left a
    · intro a
      have := a.isLt
      unfold RamLadder.atCell
      rw [keep _ (by omega) (by omega)]
      exact oldNumber.right a
    · intro a
      have := a.isLt
      unfold RamLadder.atCell
      rw [keep _ (by omega) (by omega)]
      exact oldNumber.labels a
  have actualFit : offset + 19 * N + 6 * C.built.bases.data.size ≤ t.data.size :=
    t.data_size.symm ▸ fit
  have bankFit : offset + 19 * N ≤ t.data.size := by omega
  have word : t.data.size ≤ 2 ^ bits := t.data_size.symm ▸ M.workFits
  have positive : 0 < N := by
    change 0 < completed.reader.out.tables.next
    rw [← completed.ground.size_eq]
    exact forest.rootExists
  have keepSlice (j : Nat) (hj : j < 19 * N + 6 * C.built.bases.data.size) :
      t.data[offset + j]? = native[j]? := (frame _ (by omega)).trans (slice j hj)
  let R := RamExitBankView.region offset N positive bankFit word
  let B : BaseView C.built.bases.data.size t.data.size := ⟨offset + 19 * N, actualFit⟩
  refine ⟨t, steps, pc, frame, regs, columns, numbered, R, B, rfl, rfl, ?_, ?_⟩
  · exact RamExitBankView.decoded_at_offset nativeFit nativeWord positive bankFit word decoded
      (fun j hj => keepSlice j (by omega))
  · exact RamExitBankView.bases_at_offset C.wFit ⟨19 * N, sealFit⟩ rfl sealed actualFit keepSlice

end PaperB.StaticLookup.RamOwnerLookupHandoff
