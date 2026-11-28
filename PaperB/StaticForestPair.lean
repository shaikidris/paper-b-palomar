module

public import PaperB.ForestIntervals

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! The forest pair lookup uses a single LCA and a single level ancestor.
The forest chooses the second input label by topological order, independently
of the stored order of the pair's endpoint IDs. -/

namespace PaperB.StaticLookup

open LabelledQuotient

/-- Among two ancestors of the same vertex, the shallower one is upstream. -/
theorem ancestor_of_common_depth_le {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) {a b v : Fin N}
    (av : IsForestAncestor parent a v) (bv : IsForestAncestor parent b v)
    (shallower : depth a ≤ depth b) :
    IsForestAncestor parent a b := by
  induction av generalizing b with
  | refl =>
    have same := tree.eq_of_isForestAncestor_le_depth bv shallower
    cases same
    exact .refl
  | step v prev ih =>
    cases bv with
    | refl => exact .step _ prev
    | step _ prevB => exact ih prevB shallower

private theorem ancestor_of_parent {N : Nat} {parent : Fin N → Fin N}
    {a b : Fin N} (anc : IsForestAncestor parent a b) (distinct : a ≠ b) :
    IsForestAncestor parent a (parent b) := by
  cases anc with
  | refl => exact False.elim (distinct rfl)
  | step _ prev => exact prev

private theorem edge_ancestor {N : Nat} (parent : Fin N → Fin N) (v : Fin N) :
    IsForestAncestor parent (parent v) v :=
  .step v .refl

private theorem parent_ancestor_of_later_endpoint
    {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (distinctRanks : ∀ a b : Fin H.vertexCount, rank a = rank b → a = b)
    (flat : H.IsFlat) {B : CutPair H} {v : Fin H.vertexCount}
    (inPair : B.Mem v) (latest : ∀ x, B.Mem x → rank x ≤ rank v)
    {b : Fin ((buildProperLossForest H rank).realNodeCount + 1)}
    (key : (buildProperLossForest H rank).nodeKey? b = some B) :
    IsForestAncestor (buildProperLossForest H rank).parent
      ((buildProperLossForest H rank).parent b) ((buildProperLossForest H rank).label v) := by
  let F := buildProperLossForest H rank
  have real : B ∈ realKeys H rank := nodeKeyOfList?_mem key
  have raw : B ∈ rawCandidatePairs H rank :=
    (mem_dedupFirst_iff _ _).mp real
  obtain ⟨z, _, candidate⟩ :=
    (mem_filterMapOpt_iff (sweepCandidate H) (topoVertices H rank) B).mp raw
  obtain ⟨notRoot, _, candidatePreds⟩ := sweepCandidate_some_elim candidate
  have keyPreds : ∀ x, H.HasQuotientArc x z ↔ B.Mem x :=
    ((candidatePairOfPreds_preds_iff H z B).mp candidatePreds).2
  obtain ⟨m, maxEq, mArc, maxRank⟩ :=
    maxByRank_preds_of_flat rank flat (fun eq => notRoot eq.symm)
  have same : m = v := distinctRanks m v
    (Nat.le_antisymm (latest m ((keyPreds m).mp mArc)) (maxRank v ((keyPreds v).mpr inPair)))
  subst m
  have parentKey := buildProperLossForest_nodeKey?_parent rankArc flat key
  by_cases root : F.parent b = F.rootNode
  · rw [root]
    exact (buildProperLossForest_validDepthTree rankArc flat).isForestAncestor_root _
  · have someKey : ∃ P, F.nodeKey? (F.parent b) = some P := by
      cases hp : F.nodeKey? (F.parent b) with
      | some P => exact ⟨P, rfl⟩
      | none =>
        exact False.elim (root (buildProperLossForest_nodeKey?_inj H rank
          (hp.trans (buildProperLossForest_nodeKey?_root H rank).symm)))
    obtain ⟨P, hp⟩ := someKey
    change F.nodeKey? (F.parent b) = _ at parentKey
    rw [hp] at parentKey
    have prefixLast := storedParentKey?_eq_at_candidate rankArc distinctRanks flat candidate maxEq
    have mem := mem_of_mem_takeWhile (mem_of_getLast?_eq_some (prefixLast.trans parentKey.symm))
    rw [buildProperLossForest_sweepChain_eq_nodeChain rankArc distinctRanks flat v] at mem
    exact (mem_nodeChain_iff_isForestAncestor rankArc flat hp _).mp mem

/-- Static query contracts for a rooted tree. The level lookup takes a
depth on the ancestor path. Proof arguments contribute no query words. -/
structure TreeLookups {N : Nat} (parent : Fin N → Fin N) (depth : Fin N → Nat) where
  lca : Fin N → Fin N → Fin N
  lca_left : ∀ x y, IsForestAncestor parent (lca x y) x
  lca_right : ∀ x y, IsForestAncestor parent (lca x y) y
  lca_lowest : ∀ {x y a}, IsForestAncestor parent a x →
    IsForestAncestor parent a y → IsForestAncestor parent a (lca x y)
  level : Fin N → Nat → Fin N
  level_ancestor : ∀ v h, h ≤ depth v → IsForestAncestor parent (level v h) v
  level_depth : ∀ v h, h ≤ depth v → depth (level v h) = h

/-- Constant-size lookup formula. Supply the topologically later endpoint. -/
def pairAtTarget {H : LabelledQuotient} (F : ProperLossForest H)
    (queries : TreeLookups F.parent F.depth) (later target : Fin H.vertexCount) :
    Option (CutPair H) :=
  let last := F.label target
  let common := queries.lca (F.label later) last
  if last = common then none
  else F.nodeKey? (queries.level last (F.depth common + 1))

/-- The LCA computation identifies the pair's parent. The child at the next
depth equals the requested pair node exactly when the pair properly loses
the target. -/
theorem pairAtTarget_eq_iff {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (distinctRanks : ∀ a b : Fin H.vertexCount, rank a = rank b → a = b)
    (flat : H.IsFlat)
    (queries : TreeLookups (buildProperLossForest H rank).parent (buildProperLossForest H rank).depth)
    {B : CutPair H} (ordered : B.fst < B.snd) {later target : Fin H.vertexCount}
    (inPair : B.Mem later) (latest : ∀ x, B.Mem x → rank x ≤ rank later) :
    pairAtTarget (buildProperLossForest H rank) queries later target = some B ↔
      H.ProperLoss B target := by
  let F := buildProperLossForest H rank
  let common := queries.lca (F.label later) (F.label target)
  have tree := buildProperLossForest_validDepthTree rankArc flat
  have commonRight := queries.lca_right (F.label later) (F.label target)
  have commonLeft := queries.lca_left (F.label later) (F.label target)
  have nextFits (neq : F.label target ≠ common) :
      F.depth common + 1 ≤ F.depth (F.label target) := by
    have le := tree.depth_le_of_isForestAncestor commonRight
    change F.depth common ≤ F.depth (F.label target) at le
    by_cases fit : F.depth common + 1 ≤ F.depth (F.label target)
    · exact fit
    · exact False.elim (neq ((tree.eq_of_isForestAncestor_le_depth commonRight (show F.depth (F.label target) ≤ F.depth common by omega)).symm))
  change (if F.label target = common then none
    else F.nodeKey? (queries.level (F.label target) (F.depth common + 1))) = some B ↔ _
  constructor
  · intro found
    by_cases eq : F.label target = common
    · simp [eq] at found
    rw [ite_eq_right eq] at found
    exact (buildProperLossForest_properLoss_iff_of_node rankArc distinctRanks flat found target).mpr
      (queries.level_ancestor _ _ (nextFits eq))
  · intro loss
    obtain ⟨b, bKey, bRight⟩ :=
      (buildProperLossForest_properLoss_iff_ancestor rankArc distinctRanks flat ordered target).mp loss
    have bNotLeft : ¬ IsForestAncestor F.parent b (F.label later) := fun anc =>
      ((buildProperLossForest_properLoss_iff_of_node rankArc distinctRanks flat bKey later).mpr anc).2 inPair
    have parentLeft := parent_ancestor_of_later_endpoint rankArc distinctRanks flat inPair latest bKey
    have parentRight := (edge_ancestor F.parent b).trans bRight
    have parentAbove := queries.lca_lowest parentLeft parentRight
    have commonNotBelow : ¬ IsForestAncestor F.parent b common :=
      fun anc => bNotLeft (anc.trans commonLeft)
    have commonAboveB : IsForestAncestor F.parent common b := by
      by_cases shallower : F.depth common ≤ F.depth b
      · exact ancestor_of_common_depth_le tree commonRight bRight shallower
      · exact False.elim (commonNotBelow (ancestor_of_common_depth_le tree bRight commonRight (show F.depth b ≤ F.depth common by omega)))
    have ne : common ≠ b := fun eq => commonNotBelow (eq ▸ IsForestAncestor.refl)
    have commonAboveParent := ancestor_of_parent commonAboveB ne
    have parentEq : common = F.parent b :=
      tree.eq_of_isForestAncestor_le_depth commonAboveParent (tree.depth_le_of_isForestAncestor parentAbove)
    have neq : F.label target ≠ common := fun eq => commonNotBelow (eq ▸ bRight)
    rw [ite_eq_right neq]
    have levelAnc := queries.level_ancestor (F.label target) (F.depth common + 1) (nextFits neq)
    have levelDepth := queries.level_depth (F.label target) (F.depth common + 1) (nextFits neq)
    have childDepth := buildProperLossForest_depth_real rankArc flat bKey
    change F.depth b = F.depth (F.parent b) + 1 at childDepth
    rw [← parentEq] at childDepth
    have same := tree.eq_of_ancestors_same_depth levelAnc bRight (levelDepth.trans childDepth.symm)
    rw [same]
    exact bKey

end PaperB.StaticLookup
