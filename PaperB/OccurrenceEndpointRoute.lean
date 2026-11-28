module

public import PaperB.RamDecodeDrops
public import PaperB.StaticOccurrenceTree

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Occurrence

open LabelledQuotient ExitMap BuiltExit
open RamCanonicalDrops (Numbering)
open RamDropWeightInputs (validTree)
open RamDecodeDrops (Leaf)
open _root_.EX24.PreStep (boundedJumpParent)

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F} {m : Nat}
variable {W : Model H m} {O : Forest F.size}
local notation "G" => buildProperLossForest H rank

/-- The same packed row IDs are used by the exit maps and by the decoder. -/
structure CanonicalRows (D : Numbering H rank F valid) (rows : MapRows W O) : Prop where
  parent : ∀ i, boundedJumpParent valid (rows.row (W.child i)) = rows.row (W.parent i)
  childKey : ∀ i, (G).nodeKey? (D.image (rows.row (W.child i))) = some (W.child i)
  parentKey : ∀ i, (G).nodeKey? (D.image (rows.row (W.parent i))) = some (W.parent i)
  first : ∀ B, W.endpoint B 0 = B.fst
  second : ∀ B, W.endpoint B 1 = B.snd

namespace CanonicalRows

variable {D : Numbering H rank F valid} {rows : MapRows W O}
variable (ok : CanonicalRows D rows)

private theorem slot_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  by_cases zero : j = 0
  · exact .inl zero
  · apply Or.inr
    apply Fin.ext
    have := j.isLt
    exact Nat.eq_of_le_of_lt_succ (Nat.pos_of_ne_zero (fun h => zero (Fin.ext h))) this

include ok in
theorem leaf_at (i : Fin m) (j : Fin 2)
    (missing : ¬ (W.child i).Mem (W.endpoint (W.parent i) j)) :
    Leaf D (W.endpoint (W.parent i) j) (rows.row (W.child i))
      (Site.drop (rows.row (W.child i)) j).id.val := by
  have parentKey : (G).nodeKey? ((G).parent (D.image (rows.row (W.child i)))) = some (W.parent i) := by
    rw [← D.parent, ok.parent]
    exact ok.parentKey i
  have drop : EndpointDrop G (W.endpoint (W.parent i) j) (D.image (rows.row (W.child i))) := by
    unfold EndpointDrop Carries
    rw [parentKey, ok.childKey]
    refine ⟨⟨_, rfl, W.endpoint_mem _ _⟩, ?_⟩
    rintro ⟨_, eq, mem⟩
    cases Option.some.inj eq
    exact missing mem
  refine ⟨W.parent i, parentKey, drop, ?_⟩
  rcases slot_cases j with rfl | rfl
  · exact .inl ⟨ok.first _, rfl⟩
  · exact .inr ⟨ok.second _, rfl⟩

include ok in
private theorem route_ancestor {S : Fin m → Prop} {y : Fin H.vertexCount}
    {A C : CutPair H} (r : BuiltExit.Route W S y A) (owner : W.owner y = some C) :
    IsForestAncestor (boundedJumpParent valid) (rows.row A) (rows.row C) := by
  induction r with
  | seed h => cases Option.some.inj (h.symm.trans owner); exact .refl
  | step i _ _ tail ih =>
    exact (IsForestAncestor.step (rows.row (W.child i)) (ok.parent i ▸ .refl)).trans ih

include ok in
/-- Construct the exact termination site and interval for one endpoint. In
the drop case the same physical leaf ID satisfies the decoder's contract. -/
theorem route_endpoint {S : Fin m → Prop} {y : Fin H.vertexCount}
    {A C : CutPair H} (r : BuiltExit.Route W S y A) (owner : W.owner y = some C) (j : Fin 2) :
    (∃ k w, W.endpoint C k = W.endpoint A j ∧
      Path O (.endpoint (rows.row A) j) (.endpoint (rows.row C) k) w ∧
      Two.get (W.ref A y) j = w.join (Two.get (W.wantBase y) k)) ∨
    (∃ e k w, OnDownPath (boundedJumpParent valid) (rows.row A) (rows.row C) e ∧
      Leaf D (W.endpoint A j) e (Site.drop e k).id.val ∧
      Path O (.endpoint (rows.row A) j) (.drop e k) w ∧
      Two.get (W.ref A y) j = w) := by
  induction r generalizing j with
  | seed h =>
    cases Option.some.inj (h.symm.trans owner)
    exact .inl ⟨j, .empty, rfl, .empty _, by simp [Model.wantBase, owner, Interval.empty_join]⟩
  | step i _ proper tail ih =>
    let a := rows.row (W.parent i)
    let c := rows.row (W.child i)
    let coord := Two.get (O.maps c) j
    have lift : Two.get (W.ref (W.parent i) y) j =
        coord.eval (W.ref (W.child i) y) := by
      change _ = (Two.get (O.maps (rows.row (W.child i))) j).eval _
      rw [rows.maps]
      have eq := congrArg (fun v => Two.get v j) (W.wantMap_lifts i y proper).symm
      exact eq.trans (Two.get_map _ _ _)
    have read : coord.slot = W.slot (W.child i) (W.endpoint (W.parent i) j) := by
      change (Two.get (O.maps (rows.row (W.child i))) j).slot = _
      simp only [rows.maps, Model.wantMap, Model.pack, get_tab]
    have parent : O.parent c = some a := rows.parents i
    have descend : IsForestAncestor (boundedJumpParent valid) a c :=
      .step c (ok.parent i ▸ .refl)
    cases slot : coord.slot with
    | none =>
      have missing := (W.slot_none _ _).mp (read.symm.trans slot)
      have firstEdge : OnDownPath (boundedJumpParent valid) a (rows.row C) c := by
        refine ⟨ok.route_ancestor tail owner, ?_⟩
        intro back
        let tree := validTree valid D.positive
        have same := tree.eq_of_isForestAncestor_le_depth descend (tree.depth_le_of_isForestAncestor back)
        exact Nat.ne_of_lt (O.earlier parent) (congrArg Fin.val same)
      have path : Path O (.endpoint a j) (.drop c j) coord.base := by
        have one := Path.extend (by intro no; cases no)
          (O.entering_drop parent slot) (.empty (.endpoint a j))
        simpa only [Interval.empty_join] using one
      exact .inr ⟨c, j, coord.base, firstEdge, ok.leaf_at i j missing,
        path, by simpa only [Coord.eval, slot] using lift⟩
    | some k =>
      have same := W.slot_sound (read.symm.trans slot)
      have edge := O.entering_copy parent slot
      have join : Two.get (W.ref (W.parent i) y) j =
          coord.base.join (Two.get (W.ref (W.child i) y) k) := by
        simpa only [Coord.eval, slot] using lift
      rcases ih k with ⟨s, w, eq, path, spec⟩ | ⟨e, s, w, on, leaf, path, spec⟩
      · refine .inl ⟨s, coord.base.join w, eq.trans same,
          .prepend (by intro no; cases no) edge path, ?_⟩
        rw [join, spec, Interval.join_assoc]
      · exact .inr ⟨e, s, coord.base.join w, ⟨on.1, fun bad => on.2 (bad.trans descend)⟩,
          same ▸ leaf, .prepend (by intro no; cases no) edge path, by rw [join, spec]⟩

private theorem leaf_unique {e : Fin F.size} {s : Fin H.vertexCount} {i j : Nat}
    (first : Leaf D s e i) (second : Leaf D s e j) : i = j := by
  obtain ⟨B, hk, _, left⟩ := first
  obtain ⟨C, hc, _, right⟩ := second
  have same : C = B := Option.some.inj (hc.symm.trans hk)
  subst C
  rcases left with ⟨x, hi⟩ | ⟨x, hi⟩ <;>
    rcases right with ⟨y, hj⟩ | ⟨y, hj⟩
  · exact hi.trans hj.symm
  · exact (B.ne (x.symm.trans y)).elim
  · exact (B.ne (y.symm.trans x)).elim
  · exact hi.trans hj.symm

theorem image_ancestor {a c : Fin F.size}
    (path : IsForestAncestor (boundedJumpParent valid) a c) :
    IsForestAncestor (G).parent (D.image a) (D.image c) := by
  induction path with
  | refl => exact .refl
  | step u _ ih => exact .step _ (D.parent u ▸ ih)

include ok in
/-- The decoded zero selects the matching terminal slot. A positive word
selects the unique drop leaf, whose interval needs no terminal base. -/
theorem decoded_endpoint
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {S : Fin m → Prop} {y : Fin H.vertexCount} {A C : CutPair H}
    (r : BuiltExit.Route W S y A) (owner : W.owner y = some C) (j : Fin 2)
    (startKey : (G).nodeKey? (D.image (rows.row A)) = some A)
    (endKey : (G).nodeKey? (D.image (rows.row C)) = some C)
    {id : Nat} (result : RamDecodeDrops.Result D (W.endpoint A j) (rows.row A) (rows.row C) id) :
    if id = 0 then
      ∃ k w, W.endpoint C k = W.endpoint A j ∧
        Path O (.endpoint (rows.row A) j) (.endpoint (rows.row C) k) w ∧
        Two.get (W.ref A y) j = w.join (Two.get (W.wantBase y) k)
    else
      ∃ e k w, (Site.drop e k).id.val = id ∧
        Path O (.endpoint (rows.row A) j) (.drop e k) w ∧
        Two.get (W.ref A y) j = w := by
  rcases ok.route_endpoint r owner j with live | ⟨e, k, w, on, leaf, path, value⟩
  · obtain ⟨k, w, same, path, value⟩ := live
    have present : Carries G (W.endpoint A j) (D.image (rows.row C)) :=
      ⟨C, endKey, same ▸ W.endpoint_mem C k⟩
    rw [ite_eq_left (result.retained.mpr present)]
    exact ⟨k, w, same, path, value⟩
  · have start : Carries G (W.endpoint A j) (D.image (rows.row A)) :=
      ⟨A, startKey, W.endpoint_mem A j⟩
    have anc := image_ancestor (D := D) (ok.route_ancestor r owner)
    have gone := endpointDrop_iff_absent rankArc flat anc start
    have drop := leaf.choose_spec.2.1
    have nz : id ≠ 0 := fun zero =>
      gone.mp ⟨D.image e, D.image_downPath.mp on, drop⟩ (result.retained.mp zero)
    rw [ite_eq_right nz]
    obtain ⟨f, fOn, fLeaf⟩ := result.drop (Nat.pos_of_ne_zero nz)
    have same := D.injective (endpointDrop_unique rankArc flat anc start
      (D.image_downPath.mp on) (D.image_downPath.mp fOn) drop fLeaf.choose_spec.2.1)
    subst f
    exact ⟨e, k, w, leaf_unique leaf fLeaf, path, value⟩

end CanonicalRows
end PaperB.StaticLookup.Occurrence
