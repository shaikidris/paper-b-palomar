module

public import PaperB.Forest

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
Endpoint occurrence along a descending path in the proper-loss forest.
Once the lookup finds a drop edge, the endpoint is absent below it.
-/

namespace PaperB.StaticLookup

open LabelledQuotient

private theorem fresh_of_drop {H : LabelledQuotient} {B P : CutPair H}
    {s : Fin H.vertexCount} (before : B.Mem s) (after : ¬ P.Mem s) :
    ∃ x, IsFreshEndpoint B P x := by
  by_cases first : B.Mem P.fst
  · by_cases second : B.Mem P.snd
    · exfalso
      have notFirst (eq : s = P.fst) : False := after (Or.inl eq)
      have notSecond (eq : s = P.snd) : False := after (Or.inr eq)
      rcases before with oldFirst | oldSecond
      · have fstEq : P.fst = B.snd :=
          first.resolve_left (fun eq => notFirst (oldFirst.trans eq.symm))
        have sndEq : P.snd = B.snd :=
          second.resolve_left (fun eq => notSecond (oldFirst.trans eq.symm))
        exact P.ne (fstEq.trans sndEq.symm)
      · have fstEq : P.fst = B.fst :=
          first.resolve_right (fun eq => notFirst (oldSecond.trans eq.symm))
        have sndEq : P.snd = B.fst :=
          second.resolve_right (fun eq => notSecond (oldSecond.trans eq.symm))
        exact P.ne (fstEq.trans sndEq.symm)
    · exact ⟨P.snd, Or.inr rfl, second⟩
  · exact ⟨P.fst, Or.inl rfl, first⟩

private theorem real_child_key {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {u : Fin ((buildProperLossForest H rank).realNodeCount + 1)}
    {B : CutPair H}
    (key : (buildProperLossForest H rank).nodeKey? ((buildProperLossForest H rank).parent u) = some B) :
    ∃ P, (buildProperLossForest H rank).nodeKey? u = some P := by
  let F := buildProperLossForest H rank
  cases hu : F.nodeKey? u with
  | some P => exact ⟨P, rfl⟩
  | none =>
    have root : u = F.rootNode := buildProperLossForest_nodeKey?_inj H rank
      (hu.trans (buildProperLossForest_nodeKey?_root H rank).symm)
    change F.nodeKey? (F.parent u) = some B at key
    rw [root, buildProperLossForest_parent_root H rank,
      buildProperLossForest_nodeKey?_root H rank] at key
    cases key

/-- If `s` disappears across a real edge, every real descendant of the
child omits `s`. The invariant carries a later endpoint, preventing
any fresh entry of `s` on a subsequent edge. Ancestry is inclusive,
so the statement also applies at the first child itself. -/
theorem endpoint_absent_after_drop {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    (rankArc : ∀ u v : Fin H.vertexCount, H.HasQuotientArc u v → rank u < rank v)
    (flat : H.IsFlat)
    {child below : Fin ((buildProperLossForest H rank).realNodeCount + 1)}
    {B P C : CutPair H} {s : Fin H.vertexCount}
    (parentKey : (buildProperLossForest H rank).nodeKey?
      ((buildProperLossForest H rank).parent child) = some B)
    (childKey : (buildProperLossForest H rank).nodeKey? child = some P)
    (before : B.Mem s) (after : ¬ P.Mem s)
    (desc : IsForestAncestor (buildProperLossForest H rank).parent child below)
    (belowKey : (buildProperLossForest H rank).nodeKey? below = some C) :
    ¬ C.Mem s := by
  let F := buildProperLossForest H rank
  have across : ∀ {u}, IsForestAncestor F.parent child u →
      ∃ A, F.nodeKey? u = some A ∧ ¬ A.Mem s ∧
        ∃ x, A.Mem x ∧ rank s < rank x := by
    intro u hu
    induction hu with
    | refl =>
      obtain ⟨x, fresh⟩ := fresh_of_drop before after
      have later := buildProperLossForest_edge_fresh_follows_parent
        rankArc flat childKey parentKey x fresh s before
      exact ⟨P, childKey, after, x, fresh.1, later⟩
    | step u _ ih =>
      obtain ⟨A, keyA, absentA, x, inA, later⟩ := ih
      obtain ⟨U, keyU⟩ := real_child_key keyA
      have freshLater := buildProperLossForest_edge_fresh_follows_parent
        rankArc flat keyU keyA
      have absentU : ¬ U.Mem s := by
        intro inU
        have impossible := freshLater s ⟨inU, absentA⟩ x inA
        omega
      refine ⟨U, keyU, absentU, ?_⟩
      by_cases inU : U.Mem x
      · exact ⟨x, inU, later⟩
      · obtain ⟨y, fresh⟩ := fresh_of_drop inA inU
        exact ⟨y, fresh.1, Nat.lt_trans later (freshLater y fresh x inA)⟩
  obtain ⟨A, keyA, absent, _⟩ := across desc
  have same := Option.some.inj (keyA.symm.trans belowKey)
  exact same ▸ absent

end PaperB.StaticLookup
