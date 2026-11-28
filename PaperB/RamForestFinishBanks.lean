module

public import PaperB.RamForestSweepBase
public import PaperB.RamForestFinishAdapter

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.Sweep

open PaperB.LabelledQuotient
open PaperB.ForestHead (Vertex preparedKey)
open PaperB.ForestDictionary (Rows collectFrom dictionary dictionary_spec)
open PaperB.PairLookup (Key lexLess_irrefl)
open _root_.EX24.PreparedSweep (orderedConfig orderedPairCode)
open _root_.EX24 (Config State Grounded)
open _root_.EX24.PreStep (Embedding)

/-- Each collected pair comes from a distinct two-entry predecessor row. -/
theorem twice_dictionary_size_le_arcs (H : LabelledQuotient) (rows : Rows H)
    (large : 3 ≤ H.vertexCount) : 2 * (orderedConfig rows large).dict.size ≤ H.arcCount := by
  let c := orderedConfig rows large
  let full := List.finRange H.vertexCount
  have two {xs : List (Vertex H)} {q : CutPair H} (hq : preparedKey H xs = some q) :
      xs.length = 2 := by
    cases xs with
    | nil => contradiction
    | cons a as =>
      cases as with
      | nil => contradiction
      | cons b bs =>
        cases bs with
        | nil => rfl
        | cons d ds => contradiction
  have weighted (ys : List (Vertex H)) :
      2 * (collectFrom rows orderedPairCode ys).length ≤ (ys.map fun v => (rows.row v).length).sum := by
    induction ys with
    | nil => exact Nat.le_refl 0
    | cons v vs ih =>
      cases h : preparedKey H (rows.row v) with
      | none =>
        simp only [collectFrom, List.filterMap_cons, h, Option.map_none,
          List.map_cons, List.sum_cons] at ih ⊢
        omega
      | some q =>
        have size := two h
        simp only [collectFrom, List.filterMap_cons, h, Option.map_some,
          List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
        omega
  have nd : c.dict.toList.Nodup := by
    refine List.pairwise_iff_getElem.mpr (fun i j hi hj bij eq => ?_)
    have lt := c.sorted i j (by simpa only [Array.length_toList] using hi)
      (by simpa only [Array.length_toList] using hj) bij
    change c.dict[i] = c.dict[j] at eq
    rw [eq] at lt
    exact lexLess_irrefl _ lt
  have included : ∀ k ∈ c.dict.toList, k ∈ collectFrom rows orderedPairCode full := by
    intro k hk
    change k ∈ (dictionary rows orderedPairCode).toList at hk
    rw [(dictionary_spec rows orderedPairCode).2.1] at hk
    obtain ⟨v, q, hv, hq⟩ := hk
    exact (PaperB.ForestDictionary.mem_collectFrom rows orderedPairCode full k).mpr
      ⟨v, List.mem_finRange v, q, hv, hq⟩
  have bound := nodup_length_le_of_subset _ _ nd included
  rw [Array.length_toList] at bound
  have mass := row_length_sum_le_arcCount H rows
  have w := weighted full
  change _ ≤ (full.map fun y => (rows.row y).length).sum at w
  change (full.map fun y => (rows.row y).length).sum ≤ _ at mass
  change 2 * c.dict.size ≤ _
  omega

/-- Each occupied nonroot node has a distinct dictionary slot. -/
theorem occupied_le_dictionary {H : LabelledQuotient} {c : Config H}
    {s : State H} {F : JumpForest} {rank : Vertex H → Nat} {up : Fin F.size → Fin F.size}
    {past : Vertex H → Prop} (ground : Grounded c F s.tables)
    (E : Embedding c s F rank up past) (positive : 0 < F.size) :
    F.size ≤ c.dict.size + 1 := by
  have alive (i : Fin (F.size - 1)) :
      ∃ j : Fin c.dict.size, s.tables.slotAt j.val = i.val + 1 := by
    let a : Fin F.size := ⟨i.val + 1, by have := i.isLt; omega⟩
    have nonroot : E.image a ≠ (buildProperLossForest H rank).rootNode := by
      intro root
      have eq := E.injective (root.trans (E.root_eq positive).symm)
      have value := congrArg Fin.val eq
      change i.val + 1 = 0 at value
      omega
    cases key : (buildProperLossForest H rank).nodeKey? (E.image a) with
    | none =>
      exact (nonroot (buildProperLossForest_nodeKey?_inj H rank
        (key.trans (buildProperLossForest_nodeKey?_root H rank).symm))).elim
    | some q =>
      have back := (E.back_eq a).trans (congrArg some key)
      obtain ⟨_, _, j, hit, value⟩ := ground.backward a.val q back
      have within := ((PaperB.PairLookup.lookup_eq_some_iff c.dict (c.code q) c.sorted j).mp hit).1
      exact ⟨⟨j, within⟩, value⟩
  let slot := fun i => Classical.choose (alive i)
  have nodup : (List.ofFn slot).Nodup := by
    refine List.pairwise_iff_getElem.mpr (fun i j hi hj ij eq => ?_)
    have hi' : i < F.size - 1 := by simpa only [List.length_ofFn] using hi
    have hj' : j < F.size - 1 := by simpa only [List.length_ofFn] using hj
    have si := Classical.choose_spec (alive ⟨i, hi'⟩)
    have sj := Classical.choose_spec (alive ⟨j, hj'⟩)
    change s.tables.slotAt (slot ⟨i, hi'⟩).val = i + 1 at si
    change s.tables.slotAt (slot ⟨j, hj'⟩).val = j + 1 at sj
    simp only [List.getElem_ofFn] at eq
    rw [eq, sj] at si
    omega
  have enough := nodup_length_le_of_subset _ (List.finRange c.dict.size) nodup
    (fun i _ => List.mem_finRange i)
  rw [List.length_ofFn, List.length_finRange] at enough
  omega


open PaperB.RamProgram PaperB.RamForestProgram.Finish PaperB.RamForestProgram.RawBuild
open PaperB.ForestSlimIndex
open PaperB.RetainedProperLoss (packWordColumns ofOrderedReader packBackWords_size)
open PaperB.EX24.FinalDFS (nodeCount nodeCount_eq_next packedInput)

/-- The packed finish arena ends before the quotient ranks. Nonroot nodes
use separate dictionary slots, and each candidate row uses two incoming arcs. -/
theorem stage2_finish_before_ranks {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {rows : Rows H} {order : Array (Vertex H)} {orderSize : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
    (r : OrderedReaderResult rows order orderSize rank large)
    (width : 1 + 18 * H.vertexCount < 2 ^ bits)
    {s : PaperB.RamProgram.State (PaperB.RamForestProgram.layout bits inputCap workCap hi hw)}
    (o : Stage2Output H r width s) :
    o.arena.payload + o.arena.children ≤ ranksBase H.vertexCount H.arcCount := by
  let D := (orderedConfig rows large).dict.size
  let N := nodeCount (orderedConfig rows large) r.out
  have positive : 0 < N := Nat.zero_lt_of_lt (packedInput r.index.ok).root.isLt
  obtain ⟨F, _, ground, _, ⟨embed⟩⟩ := r.index.ok.2.2
  have hNF : N = F.size := (nodeCount_eq_next r.index.ok).trans ground.size_eq.symm
  have enough : N ≤ D + 1 := by
    rw [hNF]
    exact occupied_le_dictionary ground embed (hNF ▸ positive)
  have budget : 2 * D ≤ H.arcCount := twice_dictionary_size_le_arcs H rows large
  let w := packWordColumns r width
  have dict : w.dictionary.size = 1 + 3 * D := by
    change (FlatPairDictionary.serialize (ofOrderedReader r) _).size = _
    rw [FlatPairDictionary.retained_words]
    change 1 + D + D + r.out.tables.slots.size = _
    rw [ground.slot_size]
    change 1 + D + D + D = _
    omega
  have backSize : (ofOrderedReader r).back.size = H.vertexCount + 1 := by
    exact ground.back_size
  have packedBack := packBackWords_size (ofOrderedReader r)
    (by omega : H.vertexCount < 2 ^ bits)
  have labels : w.labels.size = H.vertexCount := by
    change (BoundedScalarArray.pack (ofOrderedReader r).labels _ _).size = _
    rw [BoundedScalarArray.size_pack]
    exact r.index.ok.1
  have prefixSize : (packedPrefix w).size = 3 * H.vertexCount + 3 * D + 3 := by
    unfold packedPrefix
    rw [Array.size_append, Array.size_append, Array.size_append, dict, labels]
    change 1 + 3 * D + _ + _ + H.vertexCount = _
    have first : w.back.tagAndFirst.size = H.vertexCount + 1 := packedBack.1.trans backSize
    have second : w.back.second.size = H.vertexCount + 1 := packedBack.2.trans backSize
    rw [first, second]
    omega
  have base : o.arena.base = 3 * H.vertexCount + 3 * D + 3 + 2 * N :=
    o.place.trans (congrArg (fun k => k + 2 * N) prefixSize)
  have children : o.arena.children ≤ N := o.children
  unfold Arena.payload
  rw [base]
  unfold ranksBase orderBase stampsBase indegBase csrArenaWords
  change 3 * H.vertexCount + 3 * D + 3 + 2 * N + 5 * N + 1 + o.arena.children ≤ _
  omega
/-- The old packed finish preserves the raw rank and forest banks at
their actual offsets for every large quotient. -/
theorem run_stage2_finish_keeps_banks {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {rows : Rows H} {order : Array (Vertex H)} {orderSize : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
    (input : Input (PaperB.RamForestProgram.layout bits inputCap workCap hi hw))
    (r : OrderedReaderResult rows order orderSize rank large)
    (width : 1 + 18 * H.vertexCount < 2 ^ bits)
    {s t : PaperB.RamProgram.State (PaperB.RamForestProgram.layout bits inputCap workCap hi hw)}
    (o : Stage2Output H r width s) {fuel work : Nat}
    (ran : run fullPackedFinishProgram input fuel (FixedROM.Phase.initial s) = some ⟨t, work⟩) :
    ∀ j, ranksBase H.vertexCount H.arcCount ≤ j → t.data[j]? = s.data[j]? :=
  fun j hj => run_stage2_finish_suffix input r width o ran j
    (Nat.le_trans (stage2_finish_before_ranks r width o) hj)

end PaperB.RamForestProgram.Sweep
