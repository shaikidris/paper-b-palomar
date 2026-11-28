module

public import PaperB.RamIntervalColumn
public import PaperB.RamOccurrenceScan
public import PaperB.RamDropWeightInputs

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Occurrence.Weights

open LabelledQuotient
open ExitMap
open ExitMap.Retention (RankBound)
open RamStaticTreeBanks (placement)
open RamTreeSourceDirectory (source)
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open Reconstruction.UnionForest (nodeCount final final_tree final_parent_earlier)
open Reconstruction.UnionForest.RamMerge

variable {n : Nat}

def parent (F : Forest n) (i : Fin (4*n+1)) : Fin (4*n+1) :=
  (F.entering (Site.ofId i)).1.id

theorem parentEarlier (F : Forest n) (i : Fin (4*n+1)) (nonroot : i ≠ 0) :
    (parent F i).val < i.val := by
  have real : Site.ofId i ≠ .root := by
    intro eq
    apply nonroot
    rw [← Site.id_ofId i, eq]
    rfl
  have h := F.entering_earlier real
  rwa [Site.id_ofId] at h

def depth (F : Forest n) (i : Fin (4*n+1)) : Nat :=
  if real : i = 0 then 0 else depth F (parent F i) + 1
termination_by i.val
decreasing_by exact parentEarlier F i real

theorem validTree (F : Forest n) : ValidDepthTree 0 (parent F) (depth F) := by
  refine ⟨?_, ?_, ?_⟩
  · have root := Site.ofId_id (.root : Site n)
    change Site.ofId (0 : Fin (4*n+1)) = .root at root
    simp [parent, root, Forest.entering, Site.id]
  · rw [depth, dite_eq_left rfl]
  · intro i real
    conv => lhs; rw [depth, dite_eq_right real]

def encode (upper : Bool) (top : Nat) : Interval → Nat
  | .empty => if upper then 0 else top
  | .span lo hi => if upper then hi else lo

private theorem codeFits (upper : Bool) (top : Nat) (I : Interval) (ok : RankBound top I) :
    encode upper top I ≤ top := by
  cases I with
  | empty => cases upper <;> simp [encode]
  | span lo hi =>
    change lo < top ∧ hi < top at ok
    cases upper <;> simp [encode] <;> omega

theorem encode_join (upper : Bool) (top : Nat) {I J : Interval}
    (iFit : RankBound top I) (jFit : RankBound top J) :
    encode upper top (I.join J) =
      if upper then max (encode upper top I) (encode upper top J)
      else min (encode upper top I) (encode upper top J) := by
  have i := codeFits upper top I iFit
  have j := codeFits upper top J jFit
  cases upper <;> cases I <;> cases J <;> simp [encode, Interval.join] at * <;> omega

def weight (upper : Bool) (top : Nat) (F : Forest n) (i : Fin (4*n+1)) : Nat :=
  encode upper top (F.entering (Site.ofId i)).2

theorem weightFits (upper : Bool) (top : Nat) (F : Forest n)
    (bounds : ∀ v : Site n, RankBound top (F.entering v).2) (i : Fin (4*n+1)) :
    weight upper top F i ≤ top :=
  codeFits upper top _ (bounds _)

private theorem encodeWords (upper : Bool) (top : Nat) (w : Words) :
    encode upper top w.interval =
      if w.kind = 1 then (if upper then w.hi else w.lo) else (if upper then 0 else top) := by
  unfold Words.interval
  split <;> rfl

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def resetOps (wide : 4 < 2 ^ bits) (parents upper : Bool) : List (Op bits) :=
  [.constant 0 0, .copy 1 11, .copy 2 12, .copy 3 (if parents then 10 else 9),
    .constant 4 ⟨4, wide⟩, .constant 5 ⟨1, Nat.lt_trans (by decide : 1 < 4) wide⟩,
    (if parents then .copy 2 2 else .add 2 2 5),
    .constant 7 (if upper then ⟨2, Nat.lt_trans (by decide : 2 < 4) wide⟩
      else ⟨1, Nat.lt_trans (by decide : 1 < 4) wide⟩),
    (if upper then .constant 8 0 else .copy 8 13)]

private def reset (wide : 4 < 2 ^ bits) (parents upper : Bool) : Phase M :=
  RamLayoutStraight.phase (resetOps wide parents upper)

private theorem run_reset (wide : 4 < 2 ^ bits) (input : Input M) (s : State M)
    (parents upper : Bool) (B : RamStridedColumn.Banks workCap) (src top : Nat)
    (_word : B.dest+B.count < 2^bits)
    (count : (reg s 11).val = B.count) (before : (reg s 12).val = src)
    (dest : (reg s (if parents then 10 else 9)).val = B.dest)
    (stride : B.stride = 4) (start : B.source = src + (if parents then 0 else 1))
    (topAt : (reg s 13).val = top) :
    ∃ t, run (reset (hi := hi) (hw := hw) wide parents upper).code input 10 (Phase.initial s) = some ⟨t, 10⟩ ∧
      RamStridedColumn.Cursor B 0 t ∧ t.data = s.data ∧
      (reg t 7).val = (if upper then 2 else 1) ∧ (reg t 8).val = (if upper then 0 else top) ∧
      (∀ r : Fin 15, 9 ≤ r.val → (reg t r).val = (reg s r).val) := by
  let I : Image := ⟨fun j => (reg s j).val, fun a => (s.data[a]?).map Fin.val⟩
  have beforeI : I.reg 12 = src := before
  have safe : Fits workCap (resetOps wide parents upper) I := by
    have apart := B.separated
    cases parents <;> cases upper <;> simp [resetOps, Fits, Op.fits, Op.eval, Image.setReg, beforeI]
    <;> simp at start <;> omega
  obtain ⟨t, _, ran, _, _, rep⟩ :=
    RamLayoutStraight.run_phase input s (resetOps wide parents upper) (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [rep.1]; cases parents <;> cases upper <;> rfl
  · rw [rep.1]; cases parents <;> cases upper <;> exact count
  · rw [rep.1, Nat.mul_zero, Nat.add_zero, start]
    cases parents <;> cases upper <;> simp [eval, resetOps, Op.eval, Image.setReg, beforeI]
  · rw [rep.1, Nat.add_zero]
    cases parents <;> cases upper <;> exact dest
  · rw [rep.1, stride]; cases parents <;> cases upper <;> rfl
  · rw [rep.1]; cases parents <;> cases upper <;> rfl
  · apply Array.ext_getElem?
    intro a
    exact Option.map_injective (f := (Fin.val : Word bits → Nat))
      (fun _ _ eq => Fin.ext eq) (by cases parents <;> cases upper <;> exact rep.2 a)
  · rw [rep.1]; cases parents <;> cases upper <;> rfl
  · rw [rep.1]; cases parents <;> cases upper <;> first | exact topAt | rfl
  · intro r high
    rw [rep.1 r]
    apply RamLayoutStraight.eval_reg_eq
    have other (j : Fin 15) (low : j.val < 9) : r ≠ j :=
      fun eq => by rw [eq] at high; omega
    cases parents <;> cases upper <;>
      simp [resetOps, Op.destination, other 0 (by decide), other 1 (by decide),
        other 2 (by decide), other 3 (by decide), other 4 (by decide), other 5 (by decide),
        other 7 (by decide), other 8 (by decide)]

def pack (wide : 4 < 2 ^ bits) (upper : Bool) : Phase M :=
  pipelinePhase [reset wide false upper, RamIntervalColumn.scan, reset wide true upper, RamStridedColumn.scan]

/-- Project the original parent column and one numerical interval
coordinate, interpreting empty intervals before sorting the weights. -/
theorem run_pack (wide : 4 < 2 ^ bits) (input : Input M) (s : State M)
    (F : Forest n) (occBase top : Nat) (upper : Bool)
    (rows : Scan.PackedTree F occBase s.data)
    (A : Build.Arena (4*n+1) workCap)
    (before : occBase+1+4*(4*n+1) ≤ A.weights.base)
    (word : A.parents.parents+(4*n+1) < 2^bits)
    (dstWeights : (reg s 9).val = A.weights.base) (dstParents : (reg s 10).val = A.parents.parents)
    (count : (reg s 11).val = 4*n+1) (src : (reg s 12).val = occBase)
    (topAt : (reg s 13).val = top) :
    ∃ t states work, work = 22*(4*n+1)+25 ∧
      run (pack (hi := hi) (hw := hw) wide upper).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (pack (hi := hi) (hw := hw) wide upper).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ v : Fin (4*n+1), atCell t.data (A.weights.base+v.val) (weight upper top F v)) ∧
      Gather.Parents A.parents (parent F) t.data ∧
      (∀ j, j < A.weights.base ∨ A.parents.parents+(4*n+1) ≤ j → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, 9 ≤ r.val → (reg t r).val = (reg s r).val) := by
  have apart := A.apart
  let W : RamStridedColumn.Banks workCap :=
    ⟨4*n+1, occBase+1, 4, A.weights.base, before, by decide, A.weights.fits⟩
  have edgesBefore : A.edges.base ≤ A.columns.base := Nat.le_of_add_right_le A.edges.before
  have colsBefore : A.columns.base ≤ A.columns.limit := by
    unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass
    omega
  have parentFit := Nat.le_trans A.parents.before
    (Nat.le_trans edgesBefore (Nat.le_trans colsBefore A.columns.limit_le))
  let P : RamStridedColumn.Banks workCap :=
    ⟨4*n+1, occBase, 4, A.parents.parents, by omega, by decide, parentFit⟩
  have weightWord : W.dest+W.count < 2^bits := by dsimp [W]; omega
  obtain ⟨a, start, curA, memA, field, neutral, keepA⟩ :=
    run_reset wide input s false upper W occBase top weightWord count src dstWeights rfl rfl topAt
  have ws : RamIntervalColumn.Source W (if upper then 2 else 1) (if upper then 0 else top)
      (weight upper top F) a.data := by
    intro i
    obtain ⟨w, stored, exactRow⟩ := rows (Site.ofId i)
    rw [Site.id_ofId] at stored
    refine ⟨w.kind, if upper then w.hi else w.lo, ?_, ?_, ?_⟩
    · unfold atCell
      rw [memA, show W.source+W.stride*i.val = occBase+4*i.val+1 from by dsimp [W]; omega]
      exact stored.kind
    · cases upper <;> unfold atCell <;> rw [memA]
      · rw [show W.source+W.stride*i.val+(if false then 2 else 1) = occBase+4*i.val+2 from by dsimp [W]; omega]
        exact stored.lo
      · rw [show W.source+W.stride*i.val+(if true then 2 else 1) = occBase+4*i.val+3 from by dsimp [W]; omega]
        exact stored.hi
    · unfold weight
      rw [← congrArg Prod.snd exactRow]
      exact encodeWords upper top w
  obtain ⟨b, _, weightsRun, _, _, weights, memB, keepB⟩ :=
    RamIntervalColumn.run_scan input W a curA weightWord (by cases upper <;> change _ < 4 <;> decide) field neutral _ ws
  have hold (r : Fin 15) (high : 9 ≤ r.val) : (reg b r).val = (reg s r).val :=
    (keepB r (Nat.le_trans (by decide) high)).trans (keepA r high)
  obtain ⟨c, reload, curC, memC, _, _, keepC⟩ :=
    run_reset wide input b true upper P occBase top word
      ((hold 11 (by decide)).trans count) ((hold 12 (by decide)).trans src)
      ((hold 10 (by decide)).trans dstParents) rfl rfl ((hold 13 (by decide)).trans topAt)
  have ps : RamStridedColumn.Source P (fun i => (parent F i).val) c.data := by
    intro i
    have fit : i.val < 4*n+1 := i.isLt
    obtain ⟨w, stored, exactRow⟩ := rows (Site.ofId i)
    rw [Site.id_ofId] at stored
    have old : occBase+4*i.val < A.weights.base := by omega
    unfold atCell
    change (c.data[occBase+4*i.val]?).map Fin.val = some ((parent F i).val)
    rw [memC, memB _ (Or.inl old), memA]
    have pe : w.parent = (parent F i).val := congrArg Prod.fst exactRow
    rw [← pe]
    exact stored.parent
  obtain ⟨d, _, parentsRun, _, _, parents, memD, keepD⟩ :=
    RamStridedColumn.run_scan input P word _ c curC ps
  have phases : PhasesRun input
      [reset wide false upper, RamIntervalColumn.scan, reset wide true upper, RamStridedColumn.scan]
      s (Phase.initial d) (10+((15*(4*n+1)+2)+(10+((7*(4*n+1)+2)+1)))) :=
    .cons start (.cons weightsRun (.cons reload (.cons parentsRun .nil)))
  obtain ⟨t, states, regEq, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  refine ⟨t, states, _, by omega, ran, trace, peak, ?_, ?_, ?_, ?_⟩
  · intro i
    have il := i.isLt
    unfold atCell
    rw [mem, Phase.initial_data, memD _ (Or.inl (by dsimp [P]; omega)), memC]
    exact weights i
  · intro i
    unfold atCell
    rw [mem, Phase.initial_data]
    exact parents i
  · intro j outside
    rw [mem, Phase.initial_data, memD _ (by dsimp [P]; omega), memC,
      memB _ (by dsimp [W]; omega), memA]
  · intro r high
    have same : reg t r = reg d r := by
      change t.regs[r.val]'_ = (Phase.initial d).regs[r.val]'_
      simp only [regEq]
      rfl
    rw [same, keepD r (Nat.le_trans (by decide) high), keepC r high, hold r high]

private theorem narrow (wide : 16 < 2 ^ bits) : 4 < 2 ^ bits := Nat.lt_trans (by decide : 4 < 16) wide
private theorem sortWide (wide : 16 < 2 ^ bits) : 7 < 2 ^ bits := Nat.lt_trans (by decide : 7 < 16) wide

/-- Build an occurrence-tree index for the minimum of the lower
endpoints or the maximum of the upper endpoints. -/
def build (wide : 16 < 2 ^ bits) (upper : Bool) : Phase M :=
  pipelinePhase [pack (narrow wide) upper, RamDropWeightInputs.sortSetupFrom (sortWide wide) 13,
    WeightedStatic.build wide (!upper)]

theorem run_build (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (F : Forest n) (occBase top : Nat) (upper : Bool)
    (rows : Scan.PackedTree F occBase s.data)
    (bounds : ∀ v : Site n, RankBound top (F.entering v).2)
    (A : Build.Arena (4*n+1) workCap)
    (before : occBase+1+4*(4*n+1) ≤ A.weights.base)
    (endWord : A.parents.parents+(4*n+1) < 2^bits)
    (room : A.columns.limit+5*nodeCount (4*n+1) ≤ workCap)
    (space : WeightedStatic.arenaEnd A room ≤ workCap)
    (word : WeightedStatic.arenaEnd A room < 2 ^ bits)
    (header : Gather.Header A.parents 0 s.data)
    (dstWeights : (reg s 9).val = A.weights.base) (dstParents : (reg s 10).val = A.parents.parents)
    (count : (reg s 11).val = 4*n+1) (src : (reg s 12).val = occBase)
    (topAt : (reg s 13).val = top) {queryCap : Nat} (queryFit : queryCap ≤ 2^bits) :
    let R := TreeRecords.recordBanks A room
    let p := placement (nodeCount (4*n+1)) (source R).limit
    let arena : p.endOfArena ≤ workCap := Nat.le_trans (Nat.le_max_right _ _) space
    let fits : p.endOfArena < 2^bits := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) word
    ∃ t work states, work ≤ WeightedStatic.buildWork (4*n+1)+22*(4*n+1)+40 ∧
      run (build (hi := hi) (hw := hw) wide upper).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build (hi := hi) (hw := hw) wide upper).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∃ xs, ∃ ordered : Reconstruction.WeightedOrder.Sorted (0 : Fin (4*n+1)) (!upper) top (weight upper top F) xs,
        Columns A.columns (final (parent F) ordered.order) t.data ∧
        RamTreeStaticBuild.Resident R arena fits (final_tree (validTree F) ordered.order)
          (final_parent_earlier (validTree F) ordered.order) queryFit t.data) ∧
      (∀ v : Fin (4*n+1), atCell t.data (A.weights.base+v.val) (weight upper top F v)) := by
  intro R p arena fits
  obtain ⟨a, _, wp, cost, packed, _, _, weightsA, parentsA, memA, keepA⟩ :=
    run_pack (narrow wide) input s F occBase top upper rows A before endWord dstWeights dstParents count src topAt
  have weightWord : A.weights.base < 2^bits := by have := A.apart; omega
  obtain ⟨b, setupDone, raw, memB⟩ :=
    RamDropWeightInputs.run_sortSetupFrom (sortWide wide) input a 13 A (by omega) weightWord
      ((keepA 11 (by decide)).trans count) ((keepA 9 (by decide)).trans dstWeights)
      ((keepA 13 (by decide)).trans topAt)
  have headerB : Gather.Header A.parents 0 b.data := by
    rw [memB]
    have headerSpace : 6 ≤ A.weights.base := by
      have span := A.weights.above
      unfold RamForestProgram.RawBuild.dictBase RamForestProgram.RawBuild.candSndBBase
        RamForestProgram.RawBuild.candFstBBase RamForestProgram.RawBuild.candSndABase
        RamForestProgram.RawBuild.candFstABase RamForestProgram.RawBuild.predBufBase
        RamForestProgram.RawBuild.rowEndBase RamForestProgram.RawBuild.rowStartBase
        RamForestProgram.RawBuild.ranksBase RamForestProgram.RawBuild.orderBase
        RamForestProgram.RawBuild.stampsBase RamForestProgram.RawBuild.indegBase
        RamForestProgram.RawBuild.csrArenaWords at span
      omega
    constructor
    · unfold atCell
      rw [memA 0 (Or.inl (by omega))]
      exact header.parents
    · unfold atCell
      rw [memA 5 (Or.inl (by omega))]
      exact header.destination
    · unfold atCell
      rw [memA 1 (Or.inl (by omega))]
      exact header.union
    · unfold atCell
      rw [memA 2 (Or.inl (by omega))]
      exact header.rootAt
  obtain ⟨d, wi, _, costI, indexed, _, _, resident, weightsD⟩ :=
    WeightedStatic.run_build wide input b A room space word (validTree F) (!upper) top (weight upper top F)
      raw headerB (by rw [memB]; exact weightsA) (by rw [memB]; exact parentsA)
      (weightFits upper top F bounds) queryFit
  have phases : PhasesRun input
      [pack (narrow wide) upper, RamDropWeightInputs.sortSetupFrom (sortWide wide) 13,
        WeightedStatic.build wide (!upper)]
      s (Phase.initial d) (wp+(14+(wi+1))) := .cons packed (.cons setupDone (.cons indexed .nil))
  obtain ⟨t, states, _, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  refine ⟨t, _, states, by omega, ran, trace, peak, ?_, ?_⟩
  · rw [mem, Phase.initial_data]
    exact resident
  · rw [mem, Phase.initial_data]
    exact weightsD

section NativeBounds

open ExitMap.Retention (MapBound)
open PaperB.ForestHead (Vertex)
open PaperB.ExitActualContract
open ExitMap.JumpMapRoute.StoredExit (recordAt)

private theorem coordBound {n : Nat} (F : Forest n) {top : Nat}
    (bounds : ∀ i, MapBound top (F.maps i)) (i : Fin n) (j : Fin 2) :
    RankBound top (Two.get (F.maps i) j).base := by
  have cases : j = 0 ∨ j = 1 := by
    have small := j.isLt
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases cases with eq | eq
  · rw [eq, Two.get_zero]
    exact (bounds i).1
  · rw [eq, Two.get_one]
    exact (bounds i).2

theorem enteringRankBound {n : Nat} (F : Forest n) {top : Nat}
    (bounds : ∀ i, MapBound top (F.maps i)) (v : Site n) :
    RankBound top (F.entering v).2 := by
  cases v with
  | root => trivial
  | endpoint i j =>
    cases par : F.parent i with
    | none => simp [Forest.entering, par, RankBound]
    | some p =>
      cases slot : F.sourceSlot i j with
      | none => simp [Forest.entering, par, slot, RankBound]
      | some k =>
        rw [Forest.entering, par, slot]
        exact coordBound F bounds i k
  | drop i j =>
    cases par : F.parent i with
    | none => simp [Forest.entering, par, RankBound]
    | some p =>
      cases slot : (Two.get (F.maps i) j).slot with
      | some k => simp [Forest.entering, par, slot, RankBound]
      | none =>
        rw [Forest.entering, par, slot]
        exact coordBound F bounds i j

/-- The bound on native decoded parent maps also bounds every
occurrence edge, including the artificially attached neutral sites. -/
theorem actualOccurrenceBounds
    {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {p : PaperB.ForestDictionary.Rows H} {data : Array (Vertex H)}
    {size_data : data.size = H.vertexCount} {rank : Vertex H → Nat}
    {large : 3 ≤ H.vertexCount} {r : PaperB.OrderedReaderResult p data size_data rank large}
    {entryRank : Fin H.origVertexCount → Nat}
    {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
    {flat : H.IsFlat} {bits endpoints : Nat}
    (B : ActualBuiltBank H p data size_data rank large r entryRank rankArc flat bits endpoints)
    (bounds : ∀ i, i < B.bundle.F.size → MapBound endpoints (B.ref i).parentMap)
    (v : Site B.bundle.F.size) :
    RankBound endpoints ((ActualBuiltBank.occurrenceForest B).entering v).2 := by
  apply enteringRankBound
  intro i
  change MapBound endpoints (recordAt B.bank.mem (actualBankRegion r.out.tables.next B.hLayout B.bank)
    B.wFit.tags i.val).parentMap
  rw [B.decoded.record_exact i.val (B.all_live i.val i.isLt)]
  exact bounds i.val i.isLt


end NativeBounds

end PaperB.StaticLookup.Occurrence.Weights
