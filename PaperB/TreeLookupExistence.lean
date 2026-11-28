module

public import PaperB.StaticForestPair

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.TreeLookups

open LabelledQuotient

variable {n : Nat} {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}

private theorem level_exists (tree : ValidDepthTree root parent depth) (v : Fin n)
    (h : Nat) (fits : h ≤ depth v) :
    ∃ a, IsForestAncestor parent a v ∧ depth a = h := by
  by_cases atDepth : depth v = h
  · exact ⟨v, .refl, atDepth⟩
  · have nonroot : v ≠ root := by
      intro same
      rw [same, tree.depth_root] at fits atDepth
      omega
    have step := tree.depth_step v nonroot
    obtain ⟨u, above, level⟩ := level_exists tree (parent v) h (by omega)
    exact ⟨u, .step v above, level⟩
termination_by depth v
decreasing_by omega

private theorem lca_exists (tree : ValidDepthTree root parent depth) (u v : Fin n) :
    ∃ a, IsForestAncestor parent a u ∧ IsForestAncestor parent a v ∧
      ∀ b, IsForestAncestor parent b u → IsForestAncestor parent b v → IsForestAncestor parent b a := by
  classical
  by_cases on : IsForestAncestor parent u v
  · exact ⟨u, .refl, on, fun _ bu _ => bu⟩
  · have real : u ≠ root := by
      intro same
      exact on (same ▸ tree.isForestAncestor_root v)
    have step := tree.depth_step u real
    obtain ⟨a, au, av, least⟩ := lca_exists tree (parent u) v
    refine ⟨a, .step u au, av, ?_⟩
    intro b bu bv
    cases bu with
    | refl => exact (on bv).elim
    | step _ prev => exact least _ prev bv
termination_by depth u
decreasing_by omega

private noncomputable def levelWitness (tree : ValidDepthTree root parent depth) (v : Fin n) (h : Nat) :
    Fin n :=
  if fits : h ≤ depth v then (level_exists tree v h fits).choose else root

/-- Proof-only choices for the two lookup relations. The RAM program
runs the resident Euler and ladder indexes. -/
noncomputable def ofTree (tree : ValidDepthTree root parent depth) : TreeLookups parent depth where
  lca u v := (lca_exists tree u v).choose
  lca_left u v := (lca_exists tree u v).choose_spec.1
  lca_right u v := (lca_exists tree u v).choose_spec.2.1
  lca_lowest hu hv := (lca_exists tree _ _).choose_spec.2.2 _ hu hv
  level := levelWitness tree
  level_ancestor v h fits := by
    rw [levelWitness, dite_eq_left fits]
    exact (level_exists tree v h fits).choose_spec.1
  level_depth v h fits := by
    rw [levelWitness, dite_eq_left fits]
    exact (level_exists tree v h fits).choose_spec.2

theorem lca_unique (tree : ValidDepthTree root parent depth) (Q : TreeLookups parent depth)
    {u v a : Fin n} (au : IsForestAncestor parent a u) (av : IsForestAncestor parent a v)
    (greatest : ∀ b, IsForestAncestor parent b u → IsForestAncestor parent b v → IsForestAncestor parent b a) :
    a = Q.lca u v :=
  tree.eq_of_isForestAncestor_le_depth (Q.lca_lowest au av)
    (tree.depth_le_of_isForestAncestor (greatest _ (Q.lca_left u v) (Q.lca_right u v)))

theorem level_unique (tree : ValidDepthTree root parent depth) (Q : TreeLookups parent depth)
    {v a : Fin n} {h : Nat} (fits : h ≤ depth v) (av : IsForestAncestor parent a v) (atDepth : depth a = h) :
    a = Q.level v h :=
  tree.eq_of_ancestors_same_depth av (Q.level_ancestor v h fits) (atDepth.trans (Q.level_depth v h fits).symm)

end PaperB.StaticLookup.TreeLookups
