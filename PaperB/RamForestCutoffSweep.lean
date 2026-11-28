module

public import PaperB.RamForestCutoffRowLoop
public import PaperB.ForestCutoffRefinement
public import PaperB.ForestCanonicalLaws

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.Sweep

open PaperB.RamProgram
open PaperB.RamForestProgram.RawBuild
open PaperB.RamForestProgram.CutoffRowControl (Frame)
open PaperB.LabelledQuotient
open PaperB.ForestHead
open PaperB.ForestDictionary (Rows)
open PaperB.RetainedProperLoss (encodeBackPair)
open _root_.EX24
open _root_.EX24.PreStep (packedSelector_depth packedSelector_atDepth packedSelector_ancestor)
open _root_.EX24.PreparedSweep (orderedConfig orderedVertexAt)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

section PackedSemantics

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {rows dictRows : Rows H} {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
variable {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount} {F : JumpForest}
variable {sRef : _root_.EX24.State H} {idx : Nat}

local notation "cfg" => orderedConfig dictRows large
local notation "packed" => _root_.EX24.selectors cfg sRef
local notation "readLabel" => (fun v : Vertex H => _root_.EX24.State.labelAt sRef (Fin.val v))

private theorem directReady {s : PaperB.RamProgram.State L}
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large) F sRef idx s)
    {view : Nat → List (CutPair H)} {m y : Vertex H}
    (ready : Ready packed view rank y m (rows.row y)) :
    Ready (ForestCutoffRefinement.selectors F readLabel (packed).key) view rank y m (rows.row y) := by
  have fit (v : Vertex H) : sRef.labelAt v.val < F.size :=
    inv.grounded.size_eq ▸ inv.labelsLt v
  have dEq : (packed).depth ((packed).label m) = F.depthOf (sRef.labelAt m.val) :=
    packedSelector_depth cfg sRef inv.grounded.layout ⟨_, fit m⟩
  have atEq (d : Nat) :
      (packed).atDepth ((packed).label m) d = F.ancestorAtDepth (sRef.labelAt m.val) d :=
    packedSelector_atDepth cfg sRef inv.grounded.layout ⟨_, fit m⟩ d
  have depth := dEq.symm.trans ready.depth_eq
  refine ⟨depth, ?_, ?_, ?_, ready.nested, ready.legacy_pass⟩
  · intro d hd
    have p := ready.view_at d (by rw [dEq]; exact hd)
    simpa only [nodeAt, ForestCutoffRefinement.selectors, atEq] using p
  · intro k hk
    have key := ready.key_at k hk
    rw [atEq] at key
    exact key
  · intro k hk u hu
    have fits : k + 1 ≤ F.depthOf (sRef.labelAt m.val) := by omega
    have ancFit := (inv.records.valid.ancestorAtDepth_spec (fit m) fits).1
    have anc := packedSelector_ancestor cfg sRef inv.grounded.layout ⟨_, ancFit⟩ ⟨_, fit u⟩
    have loss := ready.raw_loss k hk u hu
    rw [atEq k.succ] at loss
    exact (or_congr Iff.rfl (congrArg (· = true) anc).to_iff.symm).trans loss

omit [DecidableEq (CutPair H)] in
private theorem active_cut_eq_of_ready
    {S T : Selectors H} {viewS viewT : Nat → List (CutPair H)} {m y : Vertex H}
    (readyS : Ready S viewS rank y m (rows.row y))
    (readyT : Ready T viewT rank y m (rows.row y)) (key : Option (CutPair H)) :
    (active S (rows.row y) m key).search.cut = (active T (rows.row y) m key).search.cut := by
  obtain ⟨sBound, sCases⟩ := active_cut (rows.spec y) readyS key
  obtain ⟨tBound, tCases⟩ := active_cut (rows.spec y) readyT key
  apply Nat.le_antisymm
  · generalize hs : (active S (rows.row y) m key).search.cut = d at *
    cases d with
    | zero => exact Nat.zero_le _
    | succ d =>
      have occurs : d < (sweepChain H rank m).length := by omega
      exact (tCases d occurs).mp ((sCases d occurs).mpr (Nat.le_refl _))
  · generalize ht : (active T (rows.row y) m key).search.cut = d at *
    cases d with
    | zero => exact Nat.zero_le _
    | succ d =>
      have occurs : d < (sweepChain H rank m).length := by omega
      exact (sCases d occurs).mp ((tCases d occurs).mpr (Nat.le_refl _))

private theorem encoded_or_eq {s : PaperB.RamProgram.State L}
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large) F sRef idx s)
    {a : Nat} (aFits : a < F.size) (u : Vertex H) :
    (IsAncestor F a (sRef.labelAt u.val) ∨
      (encodeBackPair (sRef.tables.back[a]?.join)).1 = u.val + 1 ∨
      (encodeBackPair (sRef.tables.back[a]?.join)).2 = u.val) ↔
    (IsAncestor F a (sRef.labelAt u.val) ∨ decide (((packed).key a).Mem u) = true) := by
  by_cases h : a = 0
  · subst a
    have root := inv.records.valid.zero_isAncestor (inv.grounded.size_eq ▸ inv.labelsLt u)
    simp only [root, true_or]
  · obtain ⟨q, qAt⟩ := inv.backPos a (by omega) (inv.grounded.size_eq ▸ aFits)
    have enc : sRef.tables.back[a]?.join = some q := by rw [qAt]; rfl
    have key : (packed).key a = q := by simp [_root_.EX24.selectors, qAt]
    rw [enc, key, decide_eq_true_eq, CutoffTest.encodedEndpoint_iff]

/-- The packed coverage read matches the semantic prefix classifier,
including the dummy root where endpoint fields have sentinel values. -/
theorem packed_predecessor_prefix {s : PaperB.RamProgram.State L}
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large) F sRef idx s)
    {view : Nat → List (CutPair H)} {m y u : Vertex H}
    (ready : Ready packed view rank y m (rows.row y)) (mem : u ∈ rows.row y) :
    let c := sRef.labelAt m.val
    let z := sRef.labelAt u.val
    let cut := (OnlineForestCutoff.predecessorCut F c z
      (fun a => decide (((packed).key a).Mem u))).1
    cut ≤ F.depthOf c ∧ ∀ a, IsAncestor F a c →
      ((IsAncestor F a z ∨ (encodeBackPair (sRef.tables.back[a]?.join)).1 = u.val + 1 ∨
        (encodeBackPair (sRef.tables.back[a]?.join)).2 = u.val) ↔ F.depthOf a ≤ cut) := by
  let c := sRef.labelAt m.val
  let z := sRef.labelAt u.val
  have hc : c < F.size := inv.grounded.size_eq ▸ inv.labelsLt m
  have hz : z < F.size := inv.grounded.size_eq ▸ inv.labelsLt u
  have nodes : F.numInserted ≤ H.vertexCount := by
    have h := inv.sRefNextLe
    have h' := inv.idxLe
    rw [← inv.grounded.size_eq] at h
    change F.size - 1 ≤ H.vertexCount
    omega
  have power : H.vertexCount + 2 ≤ 2 ^ OracleContract.L H.vertexCount :=
    vertexCount_lt_two_pow_L H.vertexCount
  obtain ⟨cut, fits, classifies⟩ := ForestCutoffRefinement.predecessor_prefix
    inv.records.valid (directReady inv ready) hc hz mem
  have hCalc := (OnlineForestCutoff.predecessorCut_spec inv.records.valid hc hz fits
      (fun a => decide (((packed).key a).Mem u)) classifies nodes power).1
  dsimp only
  rw [hCalc]
  refine ⟨fits, fun a path => ?_⟩
  have ha : a < F.size := by
    obtain ⟨k, hk⟩ := path
    rw [← hk]
    exact inv.records.valid.iterParent_lt_size hc k
  exact (encoded_or_eq inv ha u).trans (classifies a path)

/-- Equality with the cutoff consumed by parent selection. The reference
search is used in the proof of equality only. -/
theorem packed_rowCut_eq {s : PaperB.RamProgram.State L}
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large) F sRef idx s)
    {view : Nat → List (CutPair H)} {m y : Vertex H}
    (ready : Ready packed view rank y m (rows.row y)) :
    ForestCutoffRefinement.rowCut F readLabel (packed).key (rows.row y) m =
      (measuredLog (probe packed (rows.row y) m) (F.depthOf (sRef.labelAt m.val) + 1)).cut := by
  have fit (v : Vertex H) : sRef.labelAt v.val < F.size :=
    inv.grounded.size_eq ▸ inv.labelsLt v
  have nodes : F.numInserted ≤ H.vertexCount := by
    have h := inv.sRefNextLe
    have h' := inv.idxLe
    rw [← inv.grounded.size_eq] at h
    change F.size - 1 ≤ H.vertexCount
    omega
  have power : H.vertexCount + 2 ≤ 2 ^ OracleContract.L H.vertexCount :=
    vertexCount_lt_two_pow_L H.vertexCount
  have direct := directReady inv ready
  calc
    _ = (active (ForestCutoffRefinement.selectors F readLabel (packed).key) (rows.row y) m none).search.cut :=
      ForestCutoffRefinement.rowCut_eq_active inv.records.valid (rows.spec y) direct
        (fit m) (fun v _ => fit v) none nodes power
    _ = (active packed (rows.row y) m none).search.cut :=
      active_cut_eq_of_ready direct ready none
    _ = _ := by
      have dEq : (packed).depth ((packed).label m) = F.depthOf (sRef.labelAt m.val) :=
        packedSelector_depth cfg sRef inv.grounded.layout ⟨_, fit m⟩
      unfold active
      rw [dEq]

/-- The earlier topological embedding supplies the ready-head facts
for the packed row. No extra graph work is needed to obtain these facts. -/
theorem packed_ready_of_embedding {s : PaperB.RamProgram.State L}
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large) F sRef idx s)
    {y m : Vertex H}
    (E : PreStep.Embedding cfg sRef F rank (PreStep.boundedJumpParent inv.grounded.layout.valid)
      (fun v => rank v < rank y))
    (rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v)
    (distinct : ∀ u v : Vertex H, rank u = rank v → u = v) (flat : H.IsFlat)
    (latest : H.HasQuotientArc m y) :
    Ready packed (PreStep.view E) rank y m (rows.row y) := by
  have positive : 0 < F.size := by
    have fit : sRef.labelAt m.val < F.size := inv.grounded.size_eq ▸ inv.labelsLt m
    omega
  have laws := PreStep.wordLaws_of_packed_grounded cfg sRef inv.grounded
  exact PreStep.ready E rankArc distinct flat laws (PreStep.canonicalLaws_of_flat_forward rankArc flat)
    positive (rankArc m y latest) (fun u hu => rankArc u y (((rows.spec y).cover u).mp hu))

/-- Replacing the midpoint search with the packed row loop delivers the
same cutoff, with a single logarithmic instruction charge per listed
predecessor. This contract matches the old parent-selection entry. -/
theorem sweepCutoffBlock_step {s : PaperB.RamProgram.State L} {prog : Program L}
    (input : Input L) (width : 30 ≤ 2 ^ bits)
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large) F sRef idx s)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    {view : Nat → List (CutPair H)} {y m : Vertex H}
    (ready : Ready packed view rank y m (rows.row y))
    {pc after rowLo rowHi : Nat} (ordered : rowLo ≤ rowHi)
    (rowSize : rowHi - rowLo = (rows.row y).length)
    (row : ∀ i : Fin (rows.row y).length,
      (s.data[predBufBase H.vertexCount H.arcCount + rowLo + i.val]?).map Fin.val =
        some ((rows.row y)[i.val]'i.isLt).val)
    (p : Placed prog pc (CutoffRowLoop.searchCode hi hw width pc after)) (atPC : s.pc = pc)
    (room : pc + (CutoffRowLoop.searchCode hi hw width pc after).length < prog.size)
    (afterFits : after < prog.size)
    (zero : (reg s registers.zero).val = 0) (one : (reg s registers.one).val = 1)
    (startCell : (s.data[slRowLo]?).map Fin.val = some rowLo)
    (endCell : (s.data[slRowHi]?).map Fin.val = some rowHi)
    (mCell : (s.data[slMNode]?).map Fin.val = some (sRef.labelAt m.val))
    (depthCell : (s.data[slHiBS]?).map Fin.val = some (F.depthOf (sRef.labelAt m.val) + 1)) :
    let cut := (measuredLog (probe packed (rows.row y) m)
      (F.depthOf (sRef.labelAt m.val) + 1)).cut
    ∃ t work, work ≤ 14 + (rows.row y).length * (336 * OracleContract.L H.vertexCount + 175) ∧
      Steps prog input work s t ∧ t.pc = after ∧
      (t.data[slLoBS]?).map Fin.val = some cut ∧
      (reg t registers.zero).val = 0 ∧ (reg t registers.one).val = 1 ∧ Frame s t := by
  let c := sRef.labelAt m.val
  let localCut := fun u : Vertex H =>
    (OnlineForestCutoff.predecessorCut F c (sRef.labelAt u.val)
      (fun a => decide (((packed).key a).Mem u))).1
  let cutAt := fun j => (((rows.row y)[j - rowLo]?).map localCut).getD 0
  have fitsScratch : slPredJ < workCap := scratch_lt_workCap30 capacity large (by decide)
  have len : F.numInserted ≤ H.vertexCount := by
    have h := inv.sRefNextLe
    have h' := inv.idxLe
    rw [← inv.grounded.size_eq] at h
    change F.size - 1 ≤ H.vertexCount
    omega
  have power : H.vertexCount + 2 ≤ 2 ^ OracleContract.L H.vertexCount :=
    vertexCount_lt_two_pow_L H.vertexCount
  have predHigh : 30 ≤ predBufBase H.vertexCount H.arcCount := by
    have h := scratch_lt_orderBase (m := H.arcCount) large (sl := 29) (by decide)
    have le : orderBase H.vertexCount H.arcCount ≤ predBufBase H.vertexCount H.arcCount := by
      simp only [predBufBase, rowEndBase, rowStartBase, ranksBase]
      omega
    omega
  have entries {t : PaperB.RamProgram.State L} (frame : Frame s t) (j : Nat)
      (lo : rowLo ≤ j) (hj : j < rowHi) :
      ∃ u z, CutoffRowInput.Cells j (predBufBase H.vertexCount H.arcCount)
        (labelsBase H.vertexCount H.arcCount) (jumpBase H.vertexCount H.arcCount)
        (backFstBase H.vertexCount H.arcCount) (backSndBase H.vertexCount H.arcCount) c z u F
        (fun a => encodeBackPair (sRef.tables.back[a]?.join)) t ∧
        cutAt j ≤ F.depthOf c ∧ ∀ a, IsAncestor F a c →
          ((IsAncestor F a z ∨ (encodeBackPair (sRef.tables.back[a]?.join)).1 = u + 1 ∨
            (encodeBackPair (sRef.tables.back[a]?.join)).2 = u) ↔ F.depthOf a ≤ cutAt j) := by
    have preserve (w : Nat) (outside : w < 19 ∨ 30 ≤ w) : t.data[w]? = s.data[w]? :=
      frame w (by change w ≠ 27; omega) (by change w ≠ 23; omega)
    have invT := inv.of_scratch19 preserve
    have mAt : (t.data[slMNode]?).map Fin.val = some c := by
      rw [frame slMNode (by decide) (by decide)]
      exact mCell
    have indexFits : j - rowLo < (rows.row y).length := by omega
    let i : Fin (rows.row y).length := ⟨j - rowLo, indexFits⟩
    let u := (rows.row y)[i.val]'i.isLt
    have uAt : (t.data[predBufBase H.vertexCount H.arcCount + j]?).map Fin.val = some u.val := by
      rw [preserve _ (Or.inr (by omega)),
        show predBufBase H.vertexCount H.arcCount + j =
          predBufBase H.vertexCount H.arcCount + rowLo + i.val by dsimp [i]; omega]
      exact row i
    have cu : cutAt j = localCut u := by
      dsimp only [cutAt, u, i]
      rw [List.getElem?_eq_getElem indexFits]
      rfl
    exact ⟨u.val, sRef.labelAt u.val, CutoffRowInput.Cells.ofSweepInv invT capacity mAt uAt,
      cu.symm ▸ packed_predecessor_prefix inv ready (List.getElem_mem _)⟩
  obtain ⟨t, work, time, run, tp, _, minimum, tz, to, frame⟩ :=
    CutoffRowLoop.run_from_scan input width p atPC room afterFits fitsScratch ordered
      startCell endCell depthCell zero one entries len power
  have vals : ((List.range' rowLo (rowHi - rowLo)).map cutAt) = (rows.row y).map localCut := by
    apply List.ext_getElem
    · simpa only [List.length_map, List.length_range'] using rowSize
    · intro i leftFits rightFits
      have h : i < (rows.row y).length := by simpa only [List.length_map] using rightFits
      rw [List.getElem_map, List.getElem_map, List.getElem_range']
      dsimp only [cutAt]
      rw [show rowLo + 1 * i - rowLo = i by omega, List.getElem?_eq_getElem h]
      rfl
  have rowCut : (((rows.row y).map localCut).foldl min (F.depthOf c)) =
      ForestCutoffRefinement.rowCut F readLabel (packed).key (rows.row y) m := by
    rw [List.foldl_map]
    rfl
  rw [rowSize] at time
  rw [vals, rowCut, packed_rowCut_eq inv ready] at minimum
  exact ⟨t, work, time, run, tp, minimum, tz, to, frame⟩

private def restrictEmbedding {processed next : Vertex H → Prop}
    {st : _root_.EX24.State H} {forest : JumpForest} {up : Fin forest.size → Fin forest.size}
    (E : PreStep.Embedding cfg st forest rank up processed)
    (past : ∀ v, next v → processed v) : PreStep.Embedding cfg st forest rank up next where
  image := E.image
  injective := E.injective
  root_eq := E.root_eq
  label_lt := fun v hv => E.label_lt v (past v hv)
  label_eq := fun v hv => E.label_eq v (past v hv)
  depth_eq := E.depth_eq
  parent_eq := E.parent_eq
  back_eq := E.back_eq

/-- Carry the semantic embedding across the same prepared step that the
packed installer performs. The index tracks exactly the processed ranks. -/
theorem advance_cutoff_embedding {s : PaperB.RamProgram.State L}
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large) F sRef idx s)
    (idxFits : idx < H.vertexCount)
    (E : PreStep.Embedding cfg sRef F rank (PreStep.boundedJumpParent inv.grounded.layout.valid)
      (fun v => rank v < idx))
    (flat : H.IsFlat) {r : HeadResult H}
    (step : let y := orderedVertexAt order size_order ⟨idx, idxFits⟩
      stepPrepared cfg sRef rank y (dictRows.row y) = some r)
    (nextValid : ValidJumpForest (if r.installed.allocated then
      F.appendLeaf r.measured.step.parent else F)) :
    let next := if r.installed.allocated then F.appendLeaf r.measured.step.parent else F
    Nonempty (PreStep.Embedding cfg r.state next rank (PreStep.boundedJumpParent nextValid)
      (fun v => rank v < idx + 1)) := by
  let y := orderedVertexAt order size_order ⟨idx, idxFits⟩
  have rankY : rank y = idx := inv.stage1.rank_at ⟨idx, idxFits⟩
  have headE : PreStep.Embedding cfg sRef F rank (PreStep.boundedJumpParent inv.grounded.layout.valid)
      (fun v => rank v < rank y) := restrictEmbedding E (fun _ h => rankY ▸ h)
  have distinct : ∀ u v : Vertex H, rank u = rank v → u = v :=
    fun _ _ h => distinctRanks_of_stage1 inv.stage1 h
  let row : PreparedSweep.Row H := ⟨y, dictRows.row y⟩
  obtain ⟨up, parent, nextE, _⟩ := PreparedSweep.prepared_step_invariant
    (row := row) rfl headE inv.grounded (fun _ => rfl) (dictRows.spec y)
    inv.stage1.rank_arc distinct flat step
  have upEq : up = PreStep.boundedJumpParent nextValid := by
    funext b
    exact Fin.ext (parent b)
  rw [upEq] at nextE
  refine ⟨restrictEmbedding nextE (fun v hv => ?_)⟩
  change rank v < rank y ∨ v = y
  by_cases hv' : rank v < idx
  · exact Or.inl (rankY.symm ▸ hv')
  · exact Or.inr (distinct v y (by rw [rankY]; omega))

end PackedSemantics

end PaperB.RamForestProgram.Sweep
