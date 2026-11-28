module

public import PaperB.StaticDropChildren

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 1600

namespace PaperB.StaticLookup.RamCanonicalDrops

open LabelledQuotient
open RamDropWeightInputs (dropWeightAt validTree)
open _root_.EX24.PreStep (boundedJumpParent)

noncomputable section

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F}
local notation "G" => buildProperLossForest H rank
local notation "parent" => boundedJumpParent valid

theorem image_ancestor (D : Numbering H rank F valid) {a b : Fin F.size}
    (h : IsForestAncestor parent a b) : IsForestAncestor (G).parent (D.image a) (D.image b) := by
  induction h with
  | refl => exact .refl
  | step u _ ih =>
    apply IsForestAncestor.step
    rw [← D.parent]
    exact ih

theorem packed_ancestor (D : Numbering H rank F valid) {a b : EX24.PreStep.CanonNode H rank}
    (h : IsForestAncestor (G).parent a b) : IsForestAncestor parent (D.packed a) (D.packed b) := by
  induction h with
  | refl => exact .refl
  | step u _ ih =>
    apply IsForestAncestor.step
    rw [D.packed_parent]
    exact ih

theorem Numbering.image_downPath (D : Numbering H rank F valid) {a c e : Fin F.size} :
    OnDownPath parent a c e ↔ OnDownPath (G).parent (D.image a) (D.image c) (D.image e) := by
  constructor
  · intro h
    refine ⟨image_ancestor D h.1, ?_⟩
    intro anc
    exact h.2 (by simpa only [D.packed_image] using packed_ancestor D anc)
  · intro h
    refine ⟨?_, fun anc => h.2 (image_ancestor D anc)⟩
    simpa only [D.packed_image] using packed_ancestor D h.1

theorem Numbering.dropWeightAt_qualifies (D : Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {A : CutPair H} {a c e : Fin F.size} (aKey : (G).nodeKey? (D.image a) = some A)
    (path : IsForestAncestor parent a c) (hit : OnDownPath parent a c e) :
    dropWeightAt D e ≤ F.depthOf a.val ↔ DropsFrom G A (D.image e) := by
  have up := image_ancestor D (hit.aboveParent (validTree valid D.positive) path)
  rw [D.parent] at up
  rw [D.depth, dropWeightAt, ← D.weight]
  exact D.threshold rankArc flat aKey up

/-- Inspect the two stored birth depths independently. One child edge
can report both endpoints of the original pair. -/
theorem Numbering.drop_slots_qualify (D : Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {A B : CutPair H} {a c e : Fin F.size}
    (aKey : (G).nodeKey? (D.image a) = some A)
    (bKey : (G).nodeKey? ((G).parent (D.image e)) = some B)
    (path : IsForestAncestor parent a c) (hit : OnDownPath parent a c e) :
    ((D.row (D.image e)).dropLeft ≤ F.depthOf a.val ↔
      A.Mem B.fst ∧ ¬ Carries G B.fst (D.image e)) ∧
    ((D.row (D.image e)).dropRight ≤ F.depthOf a.val ↔
      A.Mem B.snd ∧ ¬ Carries G B.snd (D.image e)) := by
  have up := image_ancestor D (hit.aboveParent (validTree valid D.positive) path)
  rw [D.parent] at up
  have below : F.depthOf a.val < F.size := by rw [D.depth]; exact D.depth_fits _
  have slot (s : Fin H.vertexCount) (inParent : B.Mem s) :
      (if Carries G s (D.image e) then F.size else
        D.birth s ((G).parent (D.image e))) ≤ F.depthOf a.val ↔
      A.Mem s ∧ ¬ Carries G s (D.image e) := by
    by_cases present : Carries G s (D.image e)
    · simp [present, Nat.not_le_of_gt below]
    · rw [ite_eq_right present, D.depth,
        drop_birth_qualifies rankArc flat (D.birthDepths s) up ⟨B, bKey, inParent⟩]
      have member : Carries G s (D.image a) ↔ A.Mem s := by simp [Carries, aKey]
      rw [member]
      exact ⟨fun mem => ⟨mem, present⟩, And.left⟩
  obtain ⟨left, right⟩ := D.drop_slots bKey
  rw [left, right]
  exact ⟨slot B.fst (Or.inl rfl), slot B.snd (Or.inr rfl)⟩

/-- Three distinct edges cannot all pass the starting pair's threshold. -/
theorem Numbering.noThreeOnDownPath (D : Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {A : CutPair H} {a c : Fin F.size} (aKey : (G).nodeKey? (D.image a) = some A)
    (path : IsForestAncestor parent a c) (x y z : Fin F.size)
    (xp : OnDownPath parent a c x) (yp : OnDownPath parent a c y) (zp : OnDownPath parent a c z)
    (xw : dropWeightAt D x ≤ F.depthOf a.val) (yw : dropWeightAt D y ≤ F.depthOf a.val)
    (zw : dropWeightAt D z ≤ F.depthOf a.val)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : False := by
  let T := validTree valid D.positive
  have ordered {v w : Fin F.size} (vp : OnDownPath parent a c v) (wp : OnDownPath parent a c w)
      (before : F.depthOf v.val < F.depthOf w.val) : IsForestAncestor (G).parent (D.image v) ((G).parent (D.image w)) := by
    have vw := ancestor_of_common_depth_le T vp.1 wp.1 (Nat.le_of_lt before)
    have up := (show OnDownPath parent v w w from
      ⟨.refl, fun bad => Nat.not_le_of_gt before (T.depth_le_of_isForestAncestor bad)⟩).aboveParent T vw
    simpa only [D.parent] using image_ancestor D up
  have xd := (D.dropWeightAt_qualifies rankArc flat aKey path xp).mp xw
  have yd := (D.dropWeightAt_qualifies rankArc flat aKey path yp).mp yw
  have zd := (D.dropWeightAt_qualifies rankArc flat aKey path zp).mp zw
  have xy' : F.depthOf x.val ≠ F.depthOf y.val := fun h => xy (T.eq_of_ancestors_same_depth xp.1 yp.1 h)
  have xz' : F.depthOf x.val ≠ F.depthOf z.val := fun h => xz (T.eq_of_ancestors_same_depth xp.1 zp.1 h)
  have yz' : F.depthOf y.val ≠ F.depthOf z.val := fun h => yz (T.eq_of_ancestors_same_depth yp.1 zp.1 h)
  by_cases xyOrder : F.depthOf x.val < F.depthOf y.val <;>
    by_cases xzOrder : F.depthOf x.val < F.depthOf z.val <;>
    by_cases yzOrder : F.depthOf y.val < F.depthOf z.val
  all_goals
    first
    | omega
    | exact no_three_qualifying_drops rankArc flat (ordered xp yp (by omega)) (ordered yp zp (by omega)) xd yd zd
    | exact no_three_qualifying_drops rankArc flat (ordered xp zp (by omega)) (ordered zp yp (by omega)) xd zd yd
    | exact no_three_qualifying_drops rankArc flat (ordered yp xp (by omega)) (ordered xp zp (by omega)) yd xd zd
    | exact no_three_qualifying_drops rankArc flat (ordered yp zp (by omega)) (ordered zp xp (by omega)) yd zd xd
    | exact no_three_qualifying_drops rankArc flat (ordered zp xp (by omega)) (ordered xp yp (by omega)) zd xd yd
    | exact no_three_qualifying_drops rankArc flat (ordered zp yp (by omega)) (ordered yp xp (by omega)) zd yd xd

/-- The packed reader reports precisely the children on the requested path
where an endpoint of the starting pair disappears. -/
theorem Numbering.dropChildren_correct (D : Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {A : CutPair H} {a c : Fin F.size} (aKey : (G).nodeKey? (D.image a) = some A)
    (path : IsForestAncestor parent a c) (Q : DownMinimum parent (dropWeightAt D)) :
    let hits := dropChildren Q a c (F.depthOf a.val)
    hits.length ≤ 2 ∧ ∀ e, e ∈ hits ↔ OnDownPath parent a c e ∧ DropsFrom G A (D.image e) := by
  let T := validTree valid D.positive
  have noTriple := D.noThreeOnDownPath rankArc flat aKey path
  refine ⟨dropChildren_length_le_two T Q path noTriple, ?_⟩
  intro e
  rw [mem_dropChildren_iff T Q path noTriple]
  exact and_congr_right (D.dropWeightAt_qualifies rankArc flat aKey path)

end
end PaperB.StaticLookup.RamCanonicalDrops
