module

public import PaperB.RamForestRawBuild

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.RawBuild

open PaperB.LabelledQuotient
open PaperB.Machine (Word)
open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram.Sweep
open PaperB.RamForestProgram.DictSort
open PaperB.RamForestProgram.Finish (packedPayload packedPayload_size)
open PaperB.RamForestProgram.DepthSeek (Records)
open PaperB.ForestHead (Vertex)
open PaperB.ForestDictionary (Rows)
open PaperB.RetainedProperLoss (encodeBackPair)
open _root_.EX24 (Grounded)
open _root_.EX24 (selectors)
open _root_.EX24.PreStep (Embedding CanonNode boundedJumpParent)
open _root_.EX24.PreparedSweep (orderedConfig orderedVertexAt)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

/-- All Lemma 3.2 columns, on the original arena, just before static
lookup construction. The forest is represented up to a renumbering of
the dense pair IDs. -/
structure ForestColumns (H : LabelledQuotient) (rank : Vertex H → Nat)
    (F : JumpForest) (data : Array (Word bits)) : Prop where
  occupied : F.size ≤ H.vertexCount + 1
  rootExists : 0 < F.size
  rankFits : ∀ v : Vertex H, rank v < H.vertexCount
  rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v
  rankDistinct : ∀ u v : Vertex H, rank u = rank v → u = v
  rankWords : ∀ v : Vertex H,
    (data[ranksBase H.vertexCount H.arcCount + v.val]?).map Fin.val = some (rank v)
  records : Records (jumpBase H.vertexCount H.arcCount) F data
  count : (data[slNext]?).map Fin.val = some F.size
  bankFits : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ data.size
  bankSpan : labelsBase H.vertexCount H.arcCount + H.vertexCount -
    jumpBase H.vertexCount H.arcCount ≤ 11 * H.vertexCount
  represents :
    ∃ image : Fin F.size → CanonNode H rank,
      (Function.Injective image ∧ Function.Surjective image) ∧
      image ⟨0, rootExists⟩ = (buildProperLossForest H rank).rootNode ∧
      (∀ a : Fin F.size,
        image (boundedJumpParent records.valid a) = (buildProperLossForest H rank).parent (image a) ∧
        F.depthOf a.val = (buildProperLossForest H rank).depth (image a) ∧
        (data[backFstBase H.vertexCount H.arcCount + a.val]?).map Fin.val =
          some (encodeBackPair ((buildProperLossForest H rank).nodeKey? (image a))).1 ∧
        (data[backSndBase H.vertexCount H.arcCount + a.val]?).map Fin.val =
          some (encodeBackPair ((buildProperLossForest H rank).nodeKey? (image a))).2) ∧
      ∀ v : Vertex H, ∃ a : Fin F.size,
        (data[labelsBase H.vertexCount H.arcCount + v.val]?).map Fin.val = some a.val ∧
        image a = (buildProperLossForest H rank).label v

/-- The completed lookup columns survive any staging step that preserves
the live count and the occupied span from the ranks through the labels. -/
theorem ForestColumns.keep {H : LabelledQuotient} {rank : Vertex H → Nat}
    {F : JumpForest} {before after : Array (Word bits)}
    (columns : ForestColumns H rank F before)
    (size : after.size = before.size)
    (count : after[slNext]? = before[slNext]?)
    (frame : ∀ j, ranksBase H.vertexCount H.arcCount ≤ j →
      j < labelsBase H.vertexCount H.arcCount + H.vertexCount →
        after[j]? = before[j]?) :
    ForestColumns H rank F after := by
  let n := H.vertexCount
  let m := H.arcCount
  have ranksLe : ranksBase n m + n ≤ jumpBase n m := by
    unfold jumpBase dictBase candSndBBase candFstBBase candSndABase candFstABase
      predBufBase rowEndBase rowStartBase
    omega
  have jumpEnd : jumpBase n m + 3 * F.size ≤ backFstBase n m := by
    unfold backFstBase
    have := columns.occupied
    omega
  have leftEnd : backFstBase n m + F.size ≤ backSndBase n m := by
    unfold backSndBase
    have := columns.occupied
    omega
  have rightEnd : backSndBase n m + F.size ≤ labelsBase n m := by
    unfold labelsBase
    have := columns.occupied
    omega
  dsimp only [n, m] at ranksLe jumpEnd leftEnd rightEnd
  obtain ⟨image, bij, root, nodes, labels⟩ := columns.represents
  have records : Records (jumpBase H.vertexCount H.arcCount) F after := by
    refine ⟨columns.records.valid, size.symm ▸ columns.records.fit, ?_, ?_, ?_⟩
    · intro j hj
      rw [frame _ (by omega) (by omega)]
      exact columns.records.parent j hj
    · intro j hj
      rw [frame _ (by omega) (by omega)]
      exact columns.records.depth j hj
    · intro j hj
      rw [frame _ (by omega) (by omega)]
      exact columns.records.jump j hj
  refine ⟨columns.occupied, columns.rootExists, columns.rankFits, columns.rankArc,
    columns.rankDistinct, ?_, records, ?_, size.symm ▸ columns.bankFits, columns.bankSpan,
    image, bij, root, ?_, ?_⟩
  · intro v
    have := v.isLt
    rw [frame _ (by omega) (by omega)]
    exact columns.rankWords v
  · rw [count]
    exact columns.count
  · intro u
    have := u.isLt
    obtain ⟨hp, hd, hl, hr⟩ := nodes u
    refine ⟨hp, hd, ?_, ?_⟩
    · rw [frame _ (by omega) (by omega)]
      exact hl
    · rw [frame _ (by omega) (by omega)]
      exact hr
  · intro v
    have := v.isLt
    obtain ⟨u, word, key⟩ := labels v
    exact ⟨u, by rw [frame _ (by omega) (by omega)]; exact word, key⟩

private theorem embedding_surjective {H : LabelledQuotient} {cfg : _root_.EX24.Config H}
    {sRef : _root_.EX24.State H} {F : JumpForest} {rank : Vertex H → Nat}
    {up : Fin F.size → Fin F.size} {past : Vertex H → Prop}
    (E : Embedding cfg sRef F rank up past) (positive : 0 < F.size)
    (covered : ∀ v, past v)
    (rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v)
    (distinct : ∀ u v : Vertex H, rank u = rank v → u = v) (flat : H.IsFlat) :
    Function.Surjective E.image := by
  intro b
  let G := buildProperLossForest H rank
  cases hk : G.nodeKey? b with
  | none =>
    refine ⟨⟨0, positive⟩, (E.root_eq positive).trans ?_⟩
    apply buildProperLossForest_nodeKey?_inj H rank
    exact (buildProperLossForest_nodeKey?_root H rank).trans hk.symm
  | some q =>
    obtain ⟨_, y, loss⟩ := (buildProperLossForest_exists_node_iff rankArc flat q).mp ⟨b, hk⟩
    have anc := (buildProperLossForest_properLoss_iff_of_node rankArc distinct flat hk y).mp loss
    obtain ⟨k, path⟩ := (isForestAncestor_iff_iterParentFin G.parent b (G.label y)).mp anc
    let a : Fin F.size := ⟨(selectors cfg sRef).label y, E.label_lt y (covered y)⟩
    have mapUp (i : Nat) : ∀ a : Fin F.size,
        E.image (iterParentFin up i a) = iterParentFin G.parent i (E.image a) := by
      induction i with
      | zero => intro a; rfl
      | succ i ih =>
        intro a
        simp only [iterParentFin, ih]
        rw [E.parent_eq a]
    refine ⟨iterParentFin up k a, ?_⟩
    have labelImage : E.image a = G.label y := E.label_eq y (covered y)
    rw [mapUp, labelImage]
    exact path

private theorem columns_of_sweep {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {rows dictRows : Rows H} {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount} {F : JumpForest}
    {sRef : _root_.EX24.State H} {s : State L}
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large)
      F sRef H.vertexCount s)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap) (flat : H.IsFlat)
    (E : Embedding (orderedConfig dictRows large) sRef F rank (boundedJumpParent inv.records.valid)
      (fun v => rank v < H.vertexCount)) :
    ForestColumns H rank F s.data := by
  let n := H.vertexCount
  let m := H.arcCount
  have occupied : F.size ≤ n + 1 := by rw [inv.grounded.size_eq]; exact inv.sRefNextLe
  have positive : 0 < F.size := by
    have fit := inv.grounded.size_eq ▸ inv.labelsLt H.root
    omega
  have allPast (v : Vertex H) : rank v < n := by
    obtain ⟨i, eq⟩ := inv.stage1.covers v
    rw [← eq, inv.stage1.rank_at]
    exact i.isLt
  have distinct : ∀ u v : Vertex H, rank u = rank v → u = v :=
    fun _ _ h => distinctRanks_of_stage1 inv.stage1 h
  have bankFits : labelsBase n m + n ≤ s.data.size := by
    rw [s.data_size]
    have h : sourceBase n m ≤ rawWorkCap n m := by
      simpa only [Nat.add_zero] using sourceBase_plus_prefix_le n m 0 (by omega)
    have first : labelsBase n m + n ≤ sourceBase n m := by
      unfold sourceBase parentsBase
      omega
    exact Nat.le_trans first (Nat.le_trans h capacity)
  have span : labelsBase n m + n - jumpBase n m ≤ 11 * n := by
    simp only [labelsBase, backSndBase, backFstBase]
    have := Fin.pos H.root
    change 1 ≤ n at this
    omega
  refine ⟨occupied, positive, allPast, inv.stage1.rank_arc, distinct, inv.stage1.ranks_mem,
    inv.records, inv.grounded.size_eq.symm ▸ inv.slNextVal,
    bankFits, span, E.image, ⟨E.injective, embedding_surjective E positive allPast
      inv.stage1.rank_arc distinct flat⟩, E.root_eq positive, ?_, ?_⟩
  · intro a
    have atDepth := _root_.EX24.PreStep.packedSelector_depth
      (orderedConfig dictRows large) sRef inv.grounded.layout a
    have pair := inv.backMem a.val (by have := a.isLt; omega)
    rw [E.back_eq a] at pair
    exact ⟨E.parent_eq a, atDepth.symm.trans (E.depth_eq a), pair.1, pair.2⟩
  · intro v
    exact ⟨⟨sRef.labelAt v.val, inv.grounded.size_eq ▸ inv.labelsLt v⟩, inv.labelsMem v,
      E.label_eq v (allPast v)⟩

/-- The raw build branch that yields all the forest columns in place.
Its final halt is replaced by the static reader's entry when the two
programs are linked. -/
def cutoffColumnsPhase (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits)
    (wide : 30 ≤ 2 ^ bits) : Phase (layout bits inputCap workCap hi hw) :=
  let smallWidth : 8 ≤ 2 ^ bits := Nat.le_trans (by decide : 8 ≤ 30) wide
  (stage1Phase (hi := hi) (hw := hw) (by omega)).link
    ((dictSortPhase hi hw smallWidth).link (modeForestColumnsPhase hi hw smallWidth (.cutoff wide)))

/-- The build's completed ordered sweep and the physical endpoint
columns used by both the forest and the compiled exit maps. -/
structure CompletedSweep (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (rank : Vertex H → Nat) (F : JumpForest) (data : Array (Word bits)) where
  rows : Rows H
  order : Array (Vertex H)
  orderSize : order.size = H.vertexCount
  large : 3 ≤ H.vertexCount
  reader : OrderedReaderResult rows order orderSize rank large
  increasing : ∀ i j : Fin H.vertexCount, i.val < j.val →
    rank (orderedVertexAt order orderSize i) < rank (orderedVertexAt order orderSize j)
  covers : ∀ v : Vertex H, ∃ i : Fin H.vertexCount, orderedVertexAt order orderSize i = v
  ground : Grounded (orderedConfig rows large) F reader.out.tables
  back : ∀ a : Fin F.size,
    (data[backFstBase H.vertexCount H.arcCount+a.val]?).map Fin.val =
      some (encodeBackPair ((reader.out.tables.back[a.val]?).join)).1 ∧
    (data[backSndBase H.vertexCount H.arcCount+a.val]?).map Fin.val =
      some (encodeBackPair ((reader.out.tables.back[a.val]?).join)).2

/-- The existing cutoff sweep stages the legacy payload while retaining all
columns of the same completed forest for the constant-time lookup builder. -/
theorem run_cutoffStage2Columns (wide : 30 ≤ 2 ^ bits) (H : LabelledQuotient)
    [DecidableEq (CutPair H)] (flat : H.IsFlat)
    (input : Input L) (raw : RawQuotientInput input H)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (rows : Rows H) (large : 3 ≤ H.vertexCount)
    {order : Array (Vertex H)} {orderSize : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {preds : Rows H} {s : State L}
    (sorted : DictSortOutput H s order orderSize rank preds (Nat.le_trans capacity hw))
    (r : OrderedReaderResult rows order orderSize rank large)
    (width : 1 + 18 * H.vertexCount < 2 ^ bits) :
    let small : 8 ≤ 2 ^ bits := Nat.le_trans (by decide : 8 ≤ 30) wide
    let phase := modeSweepPhase hi hw small (.cutoff wide)
    ∃ F t states work,
      work ≤ 5200 * ((H.vertexCount + H.arcCount + 1) *
        sweepFactor (.cutoff wide) (OracleContract.L H.vertexCount)) ∧
      run phase.code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace phase.code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = inputCap + workCap + 15 ∧
      Nonempty (Stage2Output H r width t) ∧ ForestColumns H rank F t.data ∧
      ∃ completed : CompletedSweep H rank F t.data,
        HEq completed.reader r ∧ Nonempty (Stage2Output H completed.reader width t) := by
  intro small phase
  obtain ⟨t, states, work, bound, ran, trace, peak, stage, F, mid, inv, sem, frame, size⟩ :=
    run_modeSweep_with_frame small (.cutoff wide) H input raw capacity rows large sorted r width flat
  obtain ⟨_, ⟨embed⟩⟩ := sem
  have old := columns_of_sweep inv capacity flat embed
  have labelsEnd : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤
      sourceBase H.vertexCount H.arcCount := by
    unfold sourceBase parentsBase
    omega
  have count : t.data[slNext]? = mid.data[slNext]? :=
    frame _ (by rw [sourceBase_eq]; unfold slNext; omega) (Or.inl (by unfold slNext; omega))
  have keep (j : Nat) (lo : ranksBase H.vertexCount H.arcCount ≤ j)
      (hi : j < labelsBase H.vertexCount H.arcCount + H.vertexCount) :
      t.data[j]? = mid.data[j]? :=
    frame j (Nat.lt_of_lt_of_le hi labelsEnd) (Or.inr lo)
  have ranksBeforeBack : ranksBase H.vertexCount H.arcCount ≤
      backFstBase H.vertexCount H.arcCount := by
    unfold backFstBase jumpBase dictBase candSndBBase candFstBBase candSndABase candFstABase
      predBufBase rowEndBase rowStartBase
    omega
  have leftEnd : backFstBase H.vertexCount H.arcCount + F.size ≤
      backSndBase H.vertexCount H.arcCount := by
    unfold backSndBase
    have := old.occupied
    omega
  have rightEnd : backSndBase H.vertexCount H.arcCount + F.size ≤
      labelsBase H.vertexCount H.arcCount := by
    unfold labelsBase
    have := old.occupied
    omega
  refine ⟨F, t, states, work, bound, ran, trace, peak, stage, old.keep size count keep,
    ⟨rows, order, orderSize, large, r, inv.stage1.rank_increasing, inv.stage1.covers, inv.grounded, ?_⟩,
    HEq.rfl, stage⟩
  intro a
  have ha := a.isLt
  obtain ⟨left, right⟩ := inv.backMem a.val (by have := old.occupied; omega)
  constructor
  · rw [keep _ (by omega) (by omega)]
    exact left
  · rw [keep _ (by omega) (by omega)]
    exact right

/-- The large-quotient path constructs the complete canonical pair forest.
The halt state exposes the actual fields that later static lookups need. -/
theorem run_cutoffCompleted (wide : 30 ≤ 2 ^ bits) (H : LabelledQuotient)
    [DecidableEq (CutPair H)] (flat : H.IsFlat) (acyc : H.IsAcyclic) (large : 3 ≤ H.vertexCount)
    (input : Input L) (raw : RawQuotientInput input H)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (start : State L) :
    ∃ rank : Vertex H → Nat, ∃ F t states work,
      work ≤ 6000 * ((H.vertexCount + H.arcCount) * OracleContract.L H.vertexCount) ∧
      run (cutoffColumnsPhase hi hw wide).code input work (Phase.initial start) = some ⟨t, work⟩ ∧
      SuccessfulTrace (cutoffColumnsPhase hi hw wide).code input (Phase.initial start) states ⟨t, work⟩ ∧
      tracePeakWords input states = inputCap + workCap + 15 ∧ ForestColumns H rank F t.data ∧
      Nonempty (CompletedSweep H rank F t.data) := by
  let smallWidth : 8 ≤ 2 ^ bits := Nat.le_trans (by decide : 8 ≤ 30) wide
  let p1 := stage1Phase (hi := hi) (hw := hw) (show 4 ≤ 2 ^ bits by omega)
  let p2 := dictSortPhase hi hw smallWidth
  let p3 := modeForestColumnsPhase hi hw smallWidth (.cutoff wide)
  obtain ⟨t1, _, w1, order, size_order, rank, rows, hw1, run1, _, _, stage1⟩ :=
    run_stage1 input raw acyc capacity start
  obtain ⟨t2, _, w2, hw2, run2, _, _, dso⟩ :=
    run_dict_sort smallWidth H input raw capacity t1 stage1
  let r : PaperB.OrderedReaderResult rows order size_order rank large :=
    runOrderedReaderFast rows order size_order rank large
      dso.stage1.rank_increasing dso.stage1.covers dso.stage1.rank_arc flat
  obtain ⟨F, t3, _, w3, hw3, run3, _, _, inv3, _, ⟨E⟩⟩ :=
    run_modeForestColumns smallWidth (.cutoff wide) H input raw capacity rows large dso r flat
  obtain ⟨t23, _, _, mem23, run23, _, _⟩ :=
    run_linked_pair p2 p3.code (Nat.zero_lt_of_lt p3.haltFits) run2 run3
  obtain ⟨t, states, _, mem, runAll, trace, peak⟩ :=
    run_linked_pair p1 (p2.link p3).code (Nat.zero_lt_of_lt (p2.link p3).haltFits) run1 run23
  let n := H.vertexCount
  let m := H.arcCount
  let lev := OracleContract.L n
  let mass := (n + m + 1) * lev
  have levPos : 1 ≤ lev := OracleContract.one_le_L n
  have span : n + m + 1 ≤ mass := Nat.le_mul_of_pos_right _ levPos
  have massPos : 1 ≤ mass := by omega
  have w1Le : w1 ≤ 275 * mass := by
    change w1 ≤ 275 * (n + m + 1) at hw1
    exact Nat.le_trans hw1 (Nat.mul_le_mul_left _ span)
  have w2Le : w2 ≤ 120 * mass := by
    change w2 ≤ 120 * (n + 1) * lev at hw2
    rw [Nat.mul_assoc] at hw2
    exact Nat.le_trans hw2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  have main : 1200 * (n + m) * (lev + 1) ≤ 2400 * mass := by
    rw [Nat.mul_assoc]
    calc
      _ ≤ 1200 * ((n + m + 1) * (2 * lev)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by
        rw [Nat.mul_left_comm (n + m + 1) 2 lev]
        change 1200 * (2 * mass) = 2400 * mass
        rw [← Nat.mul_assoc]
  change w3 ≤ 120 * (n + 1) + 36 + 1200 * (n + m) * (lev + 1) at hw3
  have sum : w1 + (w2 + w3) ≤ 3000 * mass := by omega
  have bound : 3000 * mass ≤ 6000 * ((n + m) * lev) := by
    calc
      _ ≤ 3000 * ((2 * (n + m)) * lev) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by rw [Nat.mul_assoc, ← Nat.mul_assoc]
  have finalData := mem.trans mem23
  refine ⟨rank, F, t, states, w1 + (w2 + w3), Nat.le_trans sum bound, runAll, trace, peak,
    finalData.symm ▸ columns_of_sweep inv3 capacity flat E, ?_⟩
  refine ⟨⟨rows,order,size_order,large,r,dso.stage1.rank_increasing,dso.stage1.covers,inv3.grounded,?_⟩⟩
  intro a
  obtain ⟨left,right⟩ := inv3.backMem a.val (by
    have ma := a.isLt
    have fit := inv3.sRefNextLe
    have sameSize := inv3.grounded.size_eq
    omega)
  rw [finalData]
  exact ⟨left,right⟩

/-- The same constructor, exposing only its packed forest columns. -/
theorem run_cutoffColumns (wide : 30 ≤ 2 ^ bits) (H : LabelledQuotient)
    [DecidableEq (CutPair H)] (flat : H.IsFlat) (acyc : H.IsAcyclic) (large : 3 ≤ H.vertexCount)
    (input : Input L) (raw : RawQuotientInput input H)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (start : State L) :
    ∃ rank : Vertex H → Nat, ∃ F t states work,
      work ≤ 6000 * ((H.vertexCount + H.arcCount) * OracleContract.L H.vertexCount) ∧
      run (cutoffColumnsPhase hi hw wide).code input work (Phase.initial start) = some ⟨t, work⟩ ∧
      SuccessfulTrace (cutoffColumnsPhase hi hw wide).code input (Phase.initial start) states ⟨t, work⟩ ∧
      tracePeakWords input states = inputCap + workCap + 15 ∧ ForestColumns H rank F t.data := by
  obtain ⟨rank,F,t,states,work,bound,ran,trace,peak,columns,_⟩ :=
    run_cutoffCompleted wide H flat acyc large input raw capacity start
  exact ⟨rank,F,t,states,work,bound,ran,trace,peak,columns⟩

/-- On the small branch there is only the dummy root. Its three
tree fields are zero and may all use the first zero word. The remaining
payload includes the zero labels and empty endpoint pair. -/
structure SmallForestColumns (H : LabelledQuotient) (data : Array (Word bits)) : Prop where
  small : H.vertexCount < 3
  zeroWord : (data[0]?).map Fin.val = some 0
  payload : ∃ h : 1 < 2 ^ bits,
    data.extract 0 (5 + H.vertexCount) = packedPayload (smallWordColumns H bits h)
  canonical : ∀ rank : Vertex H → Nat,
    buildProperLossForest H rank = SmallQuotient.smallRootOnlyForest H

inductive ForestColumnOutput (H : LabelledQuotient) (data : Array (Word bits)) : Prop where
  | small (columns : SmallForestColumns H data)
  | large (size : 3 ≤ H.vertexCount) (rank : Vertex H → Nat) (forest : JumpForest)
      (columns : ForestColumns H rank forest data)

private theorem small_columns (H : LabelledQuotient) (small : H.vertexCount < 3)
    {data : Array (Word bits)} (capacity : 5 + H.vertexCount ≤ data.size) (one : 1 < 2 ^ bits)
    (payload : data.extract 0 (5 + H.vertexCount) = packedPayload (smallWordColumns H bits one)) :
    SmallForestColumns H data := by
  have zero := congrArg (fun a : Array (Word bits) => a[0]?) payload
  simp only [Array.getElem?_extract, Nat.min_eq_left capacity, Nat.sub_zero, Nat.zero_add,
    smallWordColumns_packedPayload_getElem?] at zero
  have word : data[0]? = some ⟨0, Nat.two_pow_pos bits⟩ := by
    simpa only [ite_eq_left (show 0 < 5 + H.vertexCount by omega),
      ite_eq_left (show 0 < 4 + H.vertexCount by omega)] using zero
  refine ⟨small, by rw [word]; rfl, ⟨one, payload⟩, fun rank => ?_⟩
  have exactForest := SmallQuotient.buildProperLossForestSmallExact_eq H rank
  unfold SmallQuotient.buildProperLossForestSmallExact at exactForest
  rw [ite_eq_left (show H.vertexCount ≤ 2 by omega)] at exactForest
  exact exactForest.symm

def cutoffRawColumnsProgram (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits)
    (wide : 30 ≤ 2 ^ bits) : Program (layout bits inputCap workCap hi hw) :=
  dispatchProgram (smallBuildCode hi hw (by omega)) (cutoffColumnsPhase hi hw wide).code (by omega)

/-- One uniform program for all flat acyclic quotients. It includes the
four-word dispatch and leaves the Lemma 3.2 columns ready for construction
of the static reader. -/
theorem run_cutoffRawColumns (wide : 30 ≤ 2 ^ bits) (H : LabelledQuotient)
    [DecidableEq (CutPair H)] (flat : H.IsFlat) (acyc : H.IsAcyclic)
    (input : Input L) (raw : RawQuotientInput input H)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap) (start : State L) :
    ∃ t trace work, work ≤ 6004 * ((H.vertexCount + H.arcCount) * OracleContract.L H.vertexCount) ∧
      run (cutoffRawColumnsProgram hi hw wide) input work (Phase.initial start) = some ⟨t, work⟩ ∧
      SuccessfulTrace (cutoffRawColumnsProgram hi hw wide) input (Phase.initial start) trace ⟨t, work⟩ ∧
      tracePeakWords input trace = inputCap + workCap + 15 ∧ ForestColumnOutput H t.data := by
  have hpos : 1 ≤ H.vertexCount := Fin.pos H.root
  have nFits : H.vertexCount < 2 ^ bits := by
    unfold rawWorkCap at capacity
    omega
  have mass : 1 ≤ (H.vertexCount + H.arcCount) * OracleContract.L H.vertexCount :=
    Nat.mul_pos (by omega) (OracleContract.one_le_L _)
  let smallCode := smallBuildCode hi hw (show 4 < 2 ^ bits by omega)
  let largeCode := (cutoffColumnsPhase hi hw wide).code
  by_cases small : H.vertexCount < 3
  · have cutCap : 5 + H.vertexCount ≤ workCap := by unfold rawWorkCap at capacity; omega
    obtain ⟨t, trace, work, run, replay, peak, u, mem, bound, columns⟩ :=
      dispatch_run_small smallCode largeCode (by omega) (by unfold smallCode smallBuildCode; simp)
        input small nFits raw.hdr_n start
        (P := fun u k => k ≤ 33 ∧ SmallForestColumns H u.data)
        (fun s _ => by
          obtain ⟨u, _, k, _, bounded, payload, _, exec, _, _⟩ :=
            run_small_build input H raw small (by omega) (by omega) cutCap s
          rw [smallWordColumns_wordCount] at payload
          exact ⟨u, k, exec, bounded,
            small_columns H small (by rw [u.data_size]; exact cutCap) (by omega) payload⟩)
    have enough : 6004 ≤ 6004 * ((H.vertexCount + H.arcCount) * OracleContract.L H.vertexCount) :=
      Nat.le_mul_of_pos_right _ mass
    exact ⟨t, trace, 4 + work, by omega, run, replay, peak, .small (mem.symm ▸ columns)⟩
  · have large : 3 ≤ H.vertexCount := by omega
    obtain ⟨t, trace, work, run, replay, peak, u, mem, bound, rank, forest, columns⟩ :=
      dispatch_run_large smallCode largeCode (by omega)
        (Nat.zero_lt_of_lt (cutoffColumnsPhase hi hw wide).haltFits)
        input large nFits raw.hdr_n start
        (P := fun u k => k ≤ 6000 * ((H.vertexCount + H.arcCount) * OracleContract.L H.vertexCount) ∧
          ∃ rank forest, ForestColumns H rank forest u.data)
        (fun s _ => by
          obtain ⟨rank, F, u, _, k, bound, run, _, _, cols⟩ :=
            run_cutoffColumns wide H flat acyc large input raw capacity s
          exact ⟨u, k, run, bound, rank, F, cols⟩)
    exact ⟨t, trace, 4 + work, by omega, run, replay, peak,
      .large large rank forest (mem.symm ▸ columns)⟩

end PaperB.RamForestProgram.RawBuild

namespace PaperB

open PaperB.LabelledQuotient
open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram
open PaperB.RamForestProgram.RawBuild

/-- Paper B v1.4, Lemma 3.2. Charge the actual raw input, all construction
work and the peak arena while delivering the canonical tree, label and
endpoint columns for an arbitrary flat acyclic quotient. -/
theorem build_forest_columns_v14 (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (flat : H.IsFlat) (acyc : H.IsAcyclic) :
    let bits := OracleContract.wordBits 5 H.vertexCount H.arcCount
    let inCap := rawInputCap H.arcCount
    let workCap := rawWorkCap H.vertexCount H.arcCount
    have hi : inCap ≤ 2 ^ bits := (rawWordBits_fit H.vertexCount H.arcCount).1
    have hw : workCap ≤ 2 ^ bits := (rawWordBits_fit H.vertexCount H.arcCount).2.1
    have wide : 30 ≤ 2 ^ bits := by
      have := Fin.pos H.root
      unfold workCap rawWorkCap at hw
      omega
    let code := cutoffRawColumnsProgram hi hw wide
    let input := rawInputOfQuotient H
    let n := H.vertexCount
    let m := H.arcCount
    RawQuotientInput input H ∧
    ∀ start : State (layout bits inCap workCap hi hw),
      ∃ t trace work, work ≤ 6004 * ((n + m) * OracleContract.L n) ∧
        run code input work (Phase.initial start) = some ⟨t, work⟩ ∧
        SuccessfulTrace code input (Phase.initial start) trace ⟨t, work⟩ ∧
        tracePeakWords input trace = inCap + workCap + 15 ∧
        tracePeakWords input trace ≤ 70 * (n + m) ∧ ForestColumnOutput H t.data := by
  intro bits inCap workCap hi hw wide code input n m
  have raw := rawInputOfQuotient_spec H
  refine ⟨raw, ?_⟩
  intro start
  obtain ⟨t, trace, work, time, run, replay, peak, output⟩ :=
    run_cutoffRawColumns wide H flat acyc input raw (Nat.le_refl _) start
  have peakLinear : tracePeakWords input trace ≤ 70 * (n + m) := by
    rw [peak]
    change rawInputCap m + rawWorkCap n m + 15 ≤ 70 * (n + m)
    unfold rawInputCap rawWorkCap
    have positive : 1 ≤ n := Fin.pos H.root
    omega
  exact ⟨t, trace, work, time, run, replay, peak, peakLinear, output⟩

end PaperB
