module

public import PaperB.RamCanonicalDropPack
public import PaperB.RamWeightedStaticTree
public import PaperB.RamStridedColumn

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamDropWeightInputs

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.RawBuild (candFstABase candSndABase candFstBBase candSndBBase
  dictBase predBufBase rowEndBase rowStartBase ranksBase orderBase stampsBase indegBase csrArenaWords)
open RamForestProgram.DepthSeek (Records)
open _root_.EX24.PreStep (boundedJumpParent CanonNode)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open RamStaticTreeBanks (placement)
open RamTreeSourceDirectory (source)
open Reconstruction.UnionForest (nodeCount final final_tree final_parent_earlier)
open Reconstruction.UnionForest.RamMerge

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def resetOps (wide : 5 < 2 ^ bits) (parents : Bool) : List (Op bits) :=
  [.constant 0 0, .copy 1 11, .copy 2 (if parents then 7 else 8),
    .copy 3 (if parents then 10 else 9),
    .constant 4 (if parents then ⟨3, Nat.lt_trans (by decide : 3 < 5) wide⟩ else ⟨5, wide⟩),
    .constant 5 ⟨1, Nat.lt_trans (by decide : 1 < 5) wide⟩]

def reset (wide : 5 < 2 ^ bits) (parents : Bool) : Phase M :=
  RamLayoutStraight.phase (resetOps wide parents)

private theorem run_reset (wide : 5 < 2 ^ bits) (input : Input M) (s : State M)
    (parents : Bool) (B : RamStridedColumn.Banks workCap)
    (count : (reg s 11).val = B.count)
    (source : (reg s (if parents then 7 else 8)).val = B.source)
    (dest : (reg s (if parents then 10 else 9)).val = B.dest)
    (stride : B.stride = if parents then 3 else 5) :
    ∃ t, run (reset (hi := hi) (hw := hw) wide parents).code input 7 (Phase.initial s) = some ⟨t, 7⟩ ∧
      RamStridedColumn.Cursor B 0 t ∧ t.data = s.data ∧
      (∀ r : Fin 15, 7 ≤ r.val → (reg t r).val = (reg s r).val) := by
  let I : Image := ⟨fun j => (reg s j).val, fun a => (s.data[a]?).map Fin.val⟩
  have safe : Fits workCap (resetOps wide parents) I := by cases parents <;> simp [resetOps, Fits, Op.fits]
  obtain ⟨t, _, ran, _, _, rep⟩ :=
    RamLayoutStraight.run_phase input s (resetOps wide parents) (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [rep.1]; rfl
  · rw [rep.1]; exact count
  · rw [rep.1, Nat.mul_zero, Nat.add_zero]
    cases parents <;> exact source
  · rw [rep.1, Nat.add_zero]
    cases parents <;> exact dest
  · rw [rep.1, stride]; cases parents <;> rfl
  · rw [rep.1]; rfl
  · apply Array.ext_getElem?
    intro a
    exact Option.map_injective (f := (Fin.val : Word bits → Nat))
      (fun _ _ eq => Fin.ext eq) (rep.2 a)
  · intro r high
    rw [rep.1 r]
    apply RamLayoutStraight.eval_reg_eq
    have other (j : Fin 15) (low : j.val < 7) : r ≠ j :=
      fun eq => by rw [eq] at high; omega
    simp [resetOps, Op.destination, other 0 (by decide), other 1 (by decide),
      other 2 (by decide), other 3 (by decide), other 4 (by decide), other 5 (by decide)]

/-- Use the ordinary packed pair-forest parents with their jump-record depths. -/
theorem validTree {F : JumpForest} (valid : ValidJumpForest F) (pos : 0 < F.size) :
    ValidDepthTree (⟨0, pos⟩ : Fin F.size) (boundedJumpParent valid) (fun v => F.depthOf v.val) := by
  obtain ⟨_, inv⟩ := valid.exists_forestInvariant
  refine ⟨Fin.ext inv.root_parent, inv.root_depth, ?_⟩
  intro v nonroot
  have positive : 0 < v.val := by
    by_cases h : v.val = 0
    · exact False.elim (nonroot (Fin.ext h))
    · omega
  change F.depthOf v.val = F.depthOf (F.parentOf v.val) + 1
  have node := inv.nodes v.val v.isLt
  cases node <;> first | omega | (simp_all <;> omega) | grind

noncomputable def dropWeightAt {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F} (D : RamCanonicalDrops.Numbering H rank F valid)
    (i : Fin F.size) : Nat :=
  dropWeight (buildProperLossForest H rank) D.birth F.size (D.image i)

theorem dropWeightAt_le {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F} (D : RamCanonicalDrops.Numbering H rank F valid)
    (rankArc : ∀ u v : Fin H.vertexCount, H.HasQuotientArc u v → rank u < rank v)
    (flat : H.IsFlat) (i : Fin F.size) : dropWeightAt D i ≤ F.size := by
  classical
  let G := buildProperLossForest H rank
  let p := G.parent (D.image i)
  change dropWeight G D.birth F.size (D.image i) ≤ _
  unfold dropWeight
  change (match G.nodeKey? p with
    | none => F.size
    | some B => min _ _) ≤ F.size
  cases key : G.nodeKey? p with
  | none => exact Nat.le_refl _
  | some B =>
    apply Nat.le_trans (Nat.min_le_left _ _)
    change (if Carries G B.fst (D.image i) then F.size else D.birth B.fst p) ≤ F.size
    split
    · exact Nat.le_refl _
    · have absent : ¬ Carries G B.fst G.rootNode := by
        rintro ⟨C, found, _⟩
        rw [buildProperLossForest_nodeKey?_root H rank] at found
        cases found
      have here : Carries G B.fst p := ⟨B, key, Or.inl rfl⟩
      have le := (birth_le_iff_present (buildProperLossForest_validDepthTree rankArc flat)
        absent (D.birthDepths B.fst) (carries_convex rankArc flat) .refl here).mpr here
      exact Nat.le_trans le (Nat.le_of_lt (D.depth_fits p))

/-- Densify the canonical drop-weight and parent columns. The copy
passes leave the source records in place for interpreting query hits. -/
def pack (wide : 5 < 2 ^ bits) : Phase M :=
  pipelinePhase [reset wide false, RamStridedColumn.scan, reset wide true, RamStridedColumn.scan]

theorem run_pack (wide : 5 < 2 ^ bits) (input : Input M) (s : State M)
    {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat} {F : JumpForest}
    {recordBase : Nat} (records : Records recordBase F s.data)
    (D : RamCanonicalDrops.Numbering H rank F records.valid)
    (drop : RamEndpointRows.Banks F.size workCap) (stored : RamCanonicalDrops.PackedDrops D drop s.data)
    (A : Build.Arena F.size workCap)
    (oldParent : recordBase+3*F.size ≤ A.weights.base)
    (oldDrop : drop.rows+4+5*F.size ≤ A.weights.base)
    (endWord : A.parents.parents+F.size < 2 ^ bits)
    (srcParents : (reg s 7).val = recordBase) (srcWeights : (reg s 8).val = drop.rows+4)
    (dstWeights : (reg s 9).val = A.weights.base) (dstParents : (reg s 10).val = A.parents.parents)
    (count : (reg s 11).val = F.size) :
    ∃ t states work, work = 14*F.size+19 ∧
      run (pack (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (pack (hi := hi) (hw := hw) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ v : Fin F.size, atCell t.data (A.weights.base+v.val) (dropWeightAt D v)) ∧
      Gather.Parents A.parents (boundedJumpParent records.valid) t.data ∧
      (∀ j, j < A.weights.base ∨ A.parents.parents+F.size ≤ j → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, 7 ≤ r.val → (reg t r).val = (reg s r).val) := by
  have apart := A.apart
  let W : RamStridedColumn.Banks workCap :=
    ⟨F.size, drop.rows+4, 5, A.weights.base, oldDrop, by decide, A.weights.fits⟩
  have edgesBefore : A.edges.base ≤ A.columns.base := Nat.le_of_add_right_le A.edges.before
  have colsBefore : A.columns.base ≤ A.columns.limit := by
    unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass
    omega
  have parentFit : A.parents.parents+F.size ≤ workCap :=
    Nat.le_trans A.parents.before (Nat.le_trans edgesBefore (Nat.le_trans colsBefore A.columns.limit_le))
  let P : RamStridedColumn.Banks workCap :=
    ⟨F.size, recordBase, 3, A.parents.parents, by omega, by decide, parentFit⟩
  obtain ⟨a, start, cW, mA, keepA⟩ := run_reset wide input s false W count srcWeights dstWeights rfl
  have weightRows : RamStridedColumn.Source W (dropWeightAt D) a.data := by
    intro v
    have h := stored.minimum D (D.image v)
    rw [D.packed_image] at h
    unfold atCell
    rw [mA, show W.source+W.stride*v.val = drop.rows+5*v.val+4 from by dsimp [W]; omega]
    exact h
  have wtWord : W.dest+W.count < 2^bits := by dsimp [W]; omega
  obtain ⟨b, _, wScan, _, _, weights, mB, keepB⟩ :=
    RamStridedColumn.run_scan input W wtWord (dropWeightAt D) a cW weightRows
  have hold (r : Fin 15) (high : 7 ≤ r.val) : (reg b r).val = (reg s r).val :=
    (keepB r high).trans (keepA r high)
  obtain ⟨c, next, cP, mC, keepC⟩ := run_reset wide input b true P
    ((hold 11 (by decide)).trans count) ((hold 7 (by decide)).trans srcParents)
    ((hold 10 (by decide)).trans dstParents) rfl
  have parentRows : RamStridedColumn.Source P
      (fun v => (boundedJumpParent records.valid v).val) c.data := by
    intro v
    have fit : v.val < F.size := v.isLt
    have before : recordBase+3*v.val < A.weights.base := by omega
    unfold atCell
    change (c.data[recordBase+3*v.val]?).map Fin.val = some (F.parentOf v.val)
    rw [mC, mB _ (Or.inl before), mA]
    exact records.parent _ fit
  obtain ⟨d, _, pScan, _, _, parents, mD, keepD⟩ :=
    RamStridedColumn.run_scan input P endWord _ c cP parentRows
  have phases : PhasesRun input [reset wide false, RamStridedColumn.scan, reset wide true, RamStridedColumn.scan]
      s (Phase.initial d) (7+((7*F.size+2)+(7+((7*F.size+2)+1)))) :=
    .cons start (.cons wScan (.cons next (.cons pScan .nil)))
  obtain ⟨t, states, regEq, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  refine ⟨t, states, _, by omega, ran, trace, peak, ?_, ?_, ?_, ?_⟩
  · intro v
    have fit := v.isLt
    unfold atCell
    rw [mem, Phase.initial_data, mD _ (Or.inl (by dsimp [P]; omega)), mC]
    exact weights v
  · intro v
    unfold atCell
    rw [mem, Phase.initial_data]
    exact parents v
  · intro j outside
    rw [mem, Phase.initial_data, mD _ (by dsimp [P]; omega), mC,
      mB _ (by dsimp [W]; omega), mA]
  · intro r high
    have same : reg t r = reg d r := by
      change t.regs[r.val]'_ = (Phase.initial d).regs[r.val]'_
      simp only [regEq]
      rfl
    rw [same, keepD r high, keepC r high, hold r high]

private def sortOps (wide : 7 < 2 ^ bits) (boundReg : Fin 15) : List (Op bits) :=
  [.copy 4 boundReg, .copy 0 11, .copy 2 9, .constant 3 0,
    .add 6 0 0, .add 13 6 6, .add 14 13 13, .add 14 14 13,
    .constant 6 ⟨7, wide⟩, .add 14 14 6,
    .add 1 14 0, .add 11 1 0, .add 12 11 0]

def sortSetupFrom (wide : 7 < 2 ^ bits) (boundReg : Fin 15) : Phase M :=
  RamLayoutStraight.phase (sortOps wide boundReg)

def sortSetup (wide : 7 < 2 ^ bits) : Phase M := sortSetupFrom wide 11

theorem run_sortSetupFrom (wide : 7 < 2 ^ bits) (input : Input M) (s : State M)
    {n bound : Nat} (boundReg : Fin 15) (A : Build.Arena n workCap) (positive : 0 < n)
    (word : A.weights.base < 2 ^ bits)
    (count : (reg s 11).val = n) (base : (reg s 9).val = A.weights.base)
    (top : (reg s boundReg).val = bound) :
    ∃ t, run (sortSetupFrom (hi := hi) (hw := hw) wide boundReg).code input 14 (Phase.initial s) = some ⟨t, 14⟩ ∧
      Reconstruction.WeightedSort.Prepare.Raw A.weights (⟨0, positive⟩ : Fin n) bound t ∧ t.data = s.data := by
  let I : Image := ⟨fun j => (reg s j).val, fun a => (s.data[a]?).map Fin.val⟩
  have nVal : I.reg 11 = n := count
  have baseVal : I.reg 9 = A.weights.base := base
  have fstA : candFstABase n 0 = 12*n+7 := by
    unfold candFstABase predBufBase rowEndBase rowStartBase ranksBase orderBase stampsBase indegBase csrArenaWords
    omega
  have sndA : candSndABase n 0 = 12*n+7+n := by rw [candSndABase, fstA]
  have fstB : candFstBBase n 0 = 12*n+7+n+n := by rw [candFstBBase, sndA]
  have sndB : candSndBBase n 0 = 12*n+7+n+n+n := by rw [candSndBBase, fstB]
  have dict := A.weights.above
  rw [dictBase, sndB] at dict
  have safe : Fits workCap (sortOps wide boundReg) I := by
    simp [sortOps, Fits, Op.fits, Op.eval, Image.setReg, nVal]
    omega
  obtain ⟨t, _, ran, _, _, rep⟩ :=
    RamLayoutStraight.run_phase input s (sortOps wide boundReg) (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [rep.1]; exact baseVal
  · rw [rep.1]; rfl
  · rw [rep.1]; exact top
  · rw [rep.1, fstA]
    simp [eval, sortOps, Op.eval, Image.setReg, nVal]
    omega
  · rw [rep.1, sndA]
    simp [eval, sortOps, Op.eval, Image.setReg, nVal]
    omega
  · rw [rep.1]; exact nVal
  · rw [rep.1, fstB]
    simp [eval, sortOps, Op.eval, Image.setReg, nVal]
    omega
  · rw [rep.1, sndB]
    simp [eval, sortOps, Op.eval, Image.setReg, nVal]
    omega
  · apply Array.ext_getElem?
    intro a
    exact Option.map_injective (f := (Fin.val : Word bits → Nat))
      (fun _ _ eq => Fin.ext eq) (rep.2 a)


theorem run_sortSetup (wide : 7 < 2 ^ bits) (input : Input M) (s : State M)
    {n : Nat} (A : Build.Arena n workCap) (positive : 0 < n)
    (word : A.weights.base < 2 ^ bits)
    (count : (reg s 11).val = n) (base : (reg s 9).val = A.weights.base) :
    ∃ t, run (sortSetup (hi := hi) (hw := hw) wide).code input 14 (Phase.initial s) = some ⟨t, 14⟩ ∧
      Reconstruction.WeightedSort.Prepare.Raw A.weights (⟨0, positive⟩ : Fin n) n t ∧ t.data = s.data :=
  run_sortSetupFrom wide input s 11 A positive word count base count

private theorem narrow (wide : 16 < 2 ^ bits) : 7 < 2 ^ bits := Nat.lt_trans (by decide : 7 < 16) wide

/-- Build the drop-depth minimum index directly from the canonical drop
rows and the pair-forest jump records. Header words describe its destination. -/
def build (wide : 16 < 2 ^ bits) : Phase M :=
  pipelinePhase [pack (Nat.lt_trans (by decide : 5 < 7) (narrow wide)),
    sortSetup (narrow wide), WeightedStatic.build wide true]

theorem run_build (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat} {F : JumpForest}
    {recordBase : Nat} (records : Records recordBase F s.data)
    (D : RamCanonicalDrops.Numbering H rank F records.valid)
    (drop : RamEndpointRows.Banks F.size workCap) (stored : RamCanonicalDrops.PackedDrops D drop s.data)
    (rankArc : ∀ u v : Fin H.vertexCount, H.HasQuotientArc u v → rank u < rank v) (flat : H.IsFlat)
    (A : Build.Arena F.size workCap)
    (oldParent : recordBase+3*F.size ≤ A.weights.base)
    (oldDrop : drop.rows+4+5*F.size ≤ A.weights.base)
    (endWord : A.parents.parents+F.size < 2 ^ bits)
    (room : A.columns.limit+5*nodeCount F.size ≤ workCap)
    (space : WeightedStatic.arenaEnd A room ≤ workCap)
    (word : WeightedStatic.arenaEnd A room < 2 ^ bits)
    (header : Gather.Header A.parents (⟨0, D.positive⟩ : Fin F.size) s.data)
    (srcParents : (reg s 7).val = recordBase) (srcWeights : (reg s 8).val = drop.rows+4)
    (dstWeights : (reg s 9).val = A.weights.base) (dstParents : (reg s 10).val = A.parents.parents)
    (count : (reg s 11).val = F.size) {queryCap : Nat} (queryFit : queryCap ≤ 2 ^ bits) :
    let T := validTree records.valid D.positive
    let R := TreeRecords.recordBanks A room
    let p := placement (nodeCount F.size) (source R).limit
    let arena : p.endOfArena ≤ workCap := Nat.le_trans (Nat.le_max_right _ _) space
    let fits : p.endOfArena < 2^bits := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) word
    ∃ t work states, work ≤ WeightedStatic.buildWork F.size+14*F.size+34 ∧
      run (build (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (build (hi := hi) (hw := hw) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∃ xs, ∃ ordered : Reconstruction.WeightedOrder.Sorted (⟨0, D.positive⟩ : Fin F.size) true F.size (dropWeightAt D) xs,
        Columns A.columns (final (boundedJumpParent records.valid) ordered.order) t.data ∧
        RamTreeStaticBuild.Resident R arena fits (final_tree T ordered.order)
          (final_parent_earlier T ordered.order) queryFit t.data) ∧
      (∀ v : Fin F.size, atCell t.data (A.weights.base+v.val) (dropWeightAt D v)) := by
  intro T R p arena fits
  let small : 5 < 2^bits := Nat.lt_trans (by decide : 5 < 7) (narrow wide)
  obtain ⟨a, _, wp, cost, packed, _, _, weightsA, parentsA, memA, keepA⟩ :=
    run_pack small input s records D drop stored A oldParent oldDrop endWord srcParents srcWeights
      dstWeights dstParents count
  have weightWord : A.weights.base < 2^bits := by have := A.apart; omega
  obtain ⟨b, setupDone, raw, memB⟩ :=
    run_sortSetup (narrow wide) input a A D.positive weightWord
      ((keepA 11 (by decide)).trans count) ((keepA 9 (by decide)).trans dstWeights)
  have headerB : Gather.Header A.parents (⟨0, D.positive⟩ : Fin F.size) b.data := by
    rw [memB]
    have sizePos := D.positive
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
    WeightedStatic.run_build wide input b A room space word T true F.size (dropWeightAt D) raw headerB
      (by rw [memB]; exact weightsA) (by rw [memB]; exact parentsA) (dropWeightAt_le D rankArc flat) queryFit
  have phases : PhasesRun input [pack small, sortSetup (narrow wide), WeightedStatic.build wide true]
      s (Phase.initial d) (wp+(14+(wi+1))) := .cons packed (.cons setupDone (.cons indexed .nil))
  obtain ⟨t, states, _, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  refine ⟨t, _, states, by omega, ran, trace, peak, ?_, ?_⟩
  · rw [mem, Phase.initial_data]
    exact resident
  · rw [mem, Phase.initial_data]
    exact weightsD

end PaperB.StaticLookup.RamDropWeightInputs
