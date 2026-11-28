module

public import PaperB.StaticDropChildren
public import PaperB.StaticBirthDepth

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 2048

namespace PaperB.StaticLookup

open LabelledQuotient

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
local notation "G" => buildProperLossForest H rank

/-- A named endpoint is carried by the parent but absent at the child. -/
def EndpointDrop (F : ProperLossForest H) (s : Fin H.vertexCount)
    (e : Fin (F.realNodeCount+1)) : Prop :=
  Carries F s (F.parent e) ∧ ¬ Carries F s e

private theorem drop_on_path_exists
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {a c : Fin ((G).realNodeCount+1)} {s : Fin H.vertexCount}
    (path : IsForestAncestor (G).parent a c) (start : Carries G s a) (absent : ¬ Carries G s c) :
    ∃ e, OnDownPath (G).parent a c e ∧ EndpointDrop G s e := by
  classical
  have tree := buildProperLossForest_validDepthTree rankArc flat
  induction path with
  | refl => exact (absent start).elim
  | step c prev ih =>
    by_cases parent : Carries G s ((G).parent c)
    · have neq : c ≠ a := fun eq => absent (eq.symm ▸ start)
      have notBack : ¬ IsForestAncestor (G).parent c a := by
        intro back
        have le := tree.depth_le_of_isForestAncestor (IsForestAncestor.step c prev)
        exact neq (tree.eq_of_isForestAncestor_le_depth back le)
      exact ⟨c, ⟨.refl, notBack⟩, parent, absent⟩
    · obtain ⟨e, ⟨path, notBack⟩, drop⟩ := ih parent
      exact ⟨e, ⟨.step c path, notBack⟩, drop⟩

private theorem drop_forces_absence
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {a c e : Fin ((G).realNodeCount+1)} {s : Fin H.vertexCount}
    (path : IsForestAncestor (G).parent a c) (start : Carries G s a)
    (on : OnDownPath (G).parent a c e) (drop : EndpointDrop G s e) :
    ¬ Carries G s c := by
  intro finish
  have first := (on.aboveParent (buildProperLossForest_validDepthTree rankArc flat) path)
  exact drop.2 (carries_convex rankArc flat (.step e first) on.1 start finish)

/-- A start slot either survives at the final pair or has a unique drop
edge on the inclusive child range below the start. -/
theorem endpointDrop_iff_absent
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {a c : Fin ((G).realNodeCount+1)} {s : Fin H.vertexCount}
    (path : IsForestAncestor (G).parent a c) (start : Carries G s a) :
    (∃ e, OnDownPath (G).parent a c e ∧ EndpointDrop G s e) ↔ ¬ Carries G s c := by
  constructor
  · rintro ⟨e, on, drop⟩
    exact drop_forces_absence rankArc flat path start on drop
  · exact drop_on_path_exists rankArc flat path start

theorem endpointDrop_unique
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {a c e f : Fin ((G).realNodeCount+1)} {s : Fin H.vertexCount}
    (path : IsForestAncestor (G).parent a c) (start : Carries G s a)
    (onE : OnDownPath (G).parent a c e) (onF : OnDownPath (G).parent a c f)
    (dropE : EndpointDrop G s e) (dropF : EndpointDrop G s f) : e = f := by
  have tree := buildProperLossForest_validDepthTree rankArc flat
  have cannot {u v : Fin ((G).realNodeCount+1)}
      (up : OnDownPath (G).parent a c u) (vp : OnDownPath (G).parent a c v)
      (ud : EndpointDrop G s u) (vd : EndpointDrop G s v)
      (earlier : (G).depth u < (G).depth v) : False := by
    have uv := ancestor_of_common_depth_le tree up.1 vp.1 (Nat.le_of_lt earlier)
    have vp' : OnDownPath (G).parent u v v :=
      ⟨.refl, fun back => Nat.not_le_of_gt earlier (tree.depth_le_of_isForestAncestor back)⟩
    exact ud.2 (carries_convex rankArc flat (.step u (up.aboveParent tree path))
      (vp'.aboveParent tree uv) start vd.1)
  rcases Nat.lt_trichotomy ((G).depth e) ((G).depth f) with lt | eq | gt
  · exact (cannot onE onF dropE dropF lt).elim
  · exact tree.eq_of_ancestors_same_depth onE.1 onF.1 eq
  · exact (cannot onF onE dropF dropE gt).elim

end PaperB.StaticLookup
