module

public import PaperB.RamCanonicalDrops
public import PaperB.StaticForestPair

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamCanonicalDrops

open LabelledQuotient
open _root_.EX24.PreStep (boundedJumpParent)

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F}
local notation "G" => buildProperLossForest H rank
local notation "parent" => boundedJumpParent valid

/-- The forest numbering preserves and reflects inclusive ancestry. -/
theorem Numbering.image_ancestor_iff (D : Numbering H rank F valid)
    {a c : Fin F.size} :
    IsForestAncestor (G).parent (D.image a) (D.image c) ↔ IsForestAncestor parent a c := by
  have forward {x z : Fin F.size} (h : IsForestAncestor parent x z) :
      IsForestAncestor (G).parent (D.image x) (D.image z) := by
    induction h with
    | refl => exact .refl
    | step u _ ih => exact .step _ (D.parent u ▸ ih)
  have backward {x z : Fin ((G).realNodeCount+1)} (h : IsForestAncestor (G).parent x z) :
      IsForestAncestor parent (D.packed x) (D.packed z) := by
    induction h with
    | refl => exact .refl
    | step u _ ih =>
      exact .step _ ((D.packed_parent u).symm ▸ ih)
  exact ⟨fun h => by simpa only [D.packed_image] using backward h, forward⟩

/-- Translate the two physical static-tree lookups into the canonical
forest. These functions express proof correspondence only. -/
noncomputable def Numbering.canonicalLookups (D : Numbering H rank F valid)
    (Q : TreeLookups parent (fun i => F.depthOf i.val)) :
    TreeLookups (G).parent (G).depth where
  lca x y := D.image (Q.lca (D.packed x) (D.packed y))
  lca_left x y := by
    simpa only [D.image_packed] using D.image_ancestor_iff.mpr
      (Q.lca_left (D.packed x) (D.packed y))
  lca_right x y := by
    simpa only [D.image_packed] using D.image_ancestor_iff.mpr
      (Q.lca_right (D.packed x) (D.packed y))
  lca_lowest := by
    intro x y a left right
    have lx : IsForestAncestor parent (D.packed a) (D.packed x) := by
      apply D.image_ancestor_iff.mp
      simpa only [D.image_packed] using left
    have ly : IsForestAncestor parent (D.packed a) (D.packed y) := by
      apply D.image_ancestor_iff.mp
      simpa only [D.image_packed] using right
    simpa only [D.image_packed] using D.image_ancestor_iff.mpr (Q.lca_lowest lx ly)
  level v h := D.image (Q.level (D.packed v) h)
  level_ancestor v h fit := by
    have limit : h ≤ F.depthOf (D.packed v).val := by rwa [D.packed_depth]
    simpa only [D.image_packed] using D.image_ancestor_iff.mpr
      (Q.level_ancestor (D.packed v) h limit)
  level_depth v h fit := by
    rw [← D.depth]
    exact Q.level_depth (D.packed v) h (by rwa [D.packed_depth])

/-- The candidate is found by one physical LCA and one level-ancestor
lookup. Read its key to decide whether it is the requested pair. -/
def candidate (Q : TreeLookups parent (fun i => F.depthOf i.val)) (other target : Fin F.size) :
    Option (Fin F.size) :=
  let common := Q.lca other target
  if target = common then none
  else some (Q.level target (F.depthOf common.val+1))

theorem candidate_key (D : Numbering H rank F valid)
    (Q : TreeLookups parent (fun i => F.depthOf i.val))
    {a c : Fin F.size} {u y : Fin H.vertexCount}
    (ha : D.image a = (G).label u) (hc : D.image c = (G).label y) :
    (candidate Q a c).bind (fun i => D.key i.val) =
      pairAtTarget G (D.canonicalLookups Q) u y := by
  have ap : D.packed ((G).label u) = a := ha ▸ D.packed_image a
  have cp : D.packed ((G).label y) = c := hc ▸ D.packed_image c
  have eq : (c = Q.lca a c) ↔ D.image c = D.image (Q.lca a c) :=
    ⟨congrArg D.image, fun h => D.injective h⟩
  unfold candidate pairAtTarget
  simp only [Numbering.canonicalLookups, ap, cp]
  rw [← hc]
  by_cases same : c = Q.lca a c
  · simp only [ite_eq_left same, ite_eq_left (eq.mp same), Option.bind_none]
  · simp only [ite_eq_right same, ite_eq_right (fun h => same (eq.mpr h)),
      Option.bind_some, D.key_val, D.depth]

/-- For genuine native labels, the returned pair ID has the requested
key precisely when the target is properly lost. Its physical ancestor
relation is the one the packed drop decoder consumes. -/
theorem candidate_hits_iff (D : Numbering H rank F valid)
    (Q : TreeLookups parent (fun i => F.depthOf i.val))
    (rankArc : ∀ u v, H.HasQuotientArc u v → rank u < rank v)
    (distinctRank : Function.Injective rank) (flat : H.IsFlat)
    {a c : Fin F.size} {u y : Fin H.vertexCount}
    (ha : D.image a = (G).label u) (hc : D.image c = (G).label y)
    {B : CutPair H} (canonical : B.fst < B.snd) (member : B.Mem u)
    (later : ∀ v, B.Mem v → rank v ≤ rank u) :
    (∃ i, candidate Q a c = some i ∧ D.key i.val = some B ∧ IsForestAncestor parent i c) ↔
      H.ProperLoss B y := by
  have key := candidate_key D Q ha hc
  have spec := pairAtTarget_eq_iff rankArc (fun _ _ e => distinctRank e) flat
    (D.canonicalLookups Q) (target := y) canonical member later
  constructor
  · rintro ⟨i, atId, cut, _⟩
    apply spec.mp
    rw [← key, atId]
    exact cut
  · intro loss
    have read := spec.mpr loss
    rw [← key] at read
    unfold candidate at read
    dsimp only at read
    let common := Q.lca a c
    by_cases same : c = common
    · rw [show Q.lca a c = common from rfl, ite_eq_left same] at read
      cases read
    · let tree := buildProperLossForest_validDepthTree rankArc flat
      have above : IsForestAncestor (G).parent (D.image common) (D.image c) :=
        D.image_ancestor_iff.mpr (Q.lca_right a c)
      have enough : F.depthOf common.val+1 ≤ F.depthOf c.val := by
        apply Classical.byContradiction
        intro small
        have reverse : (G).depth (D.image c) ≤ (G).depth (D.image common) := by
          rw [← D.depth, ← D.depth]
          omega
        exact same (D.injective (tree.eq_of_isForestAncestor_le_depth above reverse).symm)
      rw [show Q.lca a c = common from rfl, ite_eq_right same] at read
      refine ⟨Q.level c (F.depthOf common.val+1), ?_, read, Q.level_ancestor _ _ enough⟩
      unfold candidate
      exact ite_eq_right same

end PaperB.StaticLookup.RamCanonicalDrops
