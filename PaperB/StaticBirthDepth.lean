module

public import PaperB.StaticForestPair
public import PaperB.StaticEndpointDrops
public import PaperB.StaticDropRange

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! The birth-depth threshold for finding dropped endpoints. A parent-order
writer need only set the current depth for a fresh occurrence and copy the
parent's stored value for a retained occurrence. -/

namespace PaperB.StaticLookup

open LabelledQuotient

/-- The local contracts for the parent-order birth-depth writer. -/
structure BirthDepths {N : Nat} (parent : Fin N → Fin N) (depth : Fin N → Nat)
    (present : Fin N → Prop) (birth : Fin N → Nat) : Prop where
  fresh : ∀ u, present u → ¬ present (parent u) → birth u = depth u
  inherit : ∀ u, present u → present (parent u) → birth u = birth (parent u)

private theorem birth_le_depth {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth birth : Fin N → Nat} {present : Fin N → Prop}
    (tree : ValidDepthTree root parent depth) (rootAbsent : ¬ present root)
    (rows : BirthDepths parent depth present birth)
    (node : Fin N) (atNode : present node) : birth node ≤ depth node := by
  classical
  by_cases atParent : present (parent node)
  · have notRoot : node ≠ root := fun eq => rootAbsent (eq ▸ atNode)
    have parentLt : depth (parent node) < depth node := by
      rw [tree.depth_step node notRoot]
      exact Nat.lt_succ_self _
    rw [rows.inherit node atNode atParent]
    exact Nat.le_trans (birth_le_depth tree rootAbsent rows (parent node) atParent)
      (Nat.le_of_lt parentLt)
  · rw [rows.fresh node atNode atParent]
    exact Nat.le_refl _
termination_by depth node

/-- A birth depth qualifies exactly when the queried ancestor carries the
endpoint. The convexity premise concerns only occurrences on one path. -/
theorem birth_le_iff_present {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth birth : Fin N → Nat} {present : Fin N → Prop}
    (tree : ValidDepthTree root parent depth) (rootAbsent : ¬ present root)
    (rows : BirthDepths parent depth present birth)
    (convex : ∀ {a b c}, IsForestAncestor parent a b →
      IsForestAncestor parent b c → present a → present c → present b)
    {a node : Fin N} (anc : IsForestAncestor parent a node) (atNode : present node) :
    birth node ≤ depth a ↔ present a := by
  classical
  induction anc with
  | refl =>
    exact ⟨fun _ => atNode, fun _ => birth_le_depth tree rootAbsent rows _ atNode⟩
  | step node prev ih =>
    by_cases atParent : present (parent node)
    · rw [rows.inherit node atNode atParent]
      exact ih atParent
    · rw [rows.fresh node atNode atParent]
      have notRoot : node ≠ root := fun eq => rootAbsent (eq ▸ atNode)
      have parentDepth := tree.depth_le_of_isForestAncestor prev
      have deeper : depth a < depth node := by
        rw [tree.depth_step node notRoot]
        omega
      exact ⟨fun le => False.elim (Nat.not_lt_of_ge le deeper), fun atA =>
        False.elim (atParent (convex prev (.step node .refl) atA atNode))⟩

/-- Occurrence in one of the two endpoint slots of a real forest node. -/
def Carries {H : LabelledQuotient} (F : ProperLossForest H) (s : Fin H.vertexCount)
    (node : Fin (F.realNodeCount + 1)) : Prop :=
  ∃ key, F.nodeKey? node = some key ∧ key.Mem s

private theorem drops_absent_below
    {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat)
    {s : Fin H.vertexCount}
    {child node : Fin ((buildProperLossForest H rank).realNodeCount + 1)}
    (before : Carries (buildProperLossForest H rank) s ((buildProperLossForest H rank).parent child))
    (missing : ¬ Carries (buildProperLossForest H rank) s child)
    (anc : IsForestAncestor (buildProperLossForest H rank).parent child node) :
    ¬ Carries (buildProperLossForest H rank) s node := by
  let F := buildProperLossForest H rank
  obtain ⟨B, beforeKey, inBefore⟩ := before
  intro after
  obtain ⟨C, afterKey, inAfter⟩ := after
  cases childKey : F.nodeKey? child with
  | none =>
    have root : child = F.rootNode := buildProperLossForest_nodeKey?_inj H rank
      (childKey.trans (buildProperLossForest_nodeKey?_root H rank).symm)
    change F.nodeKey? (F.parent child) = some B at beforeKey
    rw [root, buildProperLossForest_parent_root H rank, buildProperLossForest_nodeKey?_root H rank] at beforeKey
    cases beforeKey
  | some P =>
    exact endpoint_absent_after_drop rankArc flat beforeKey childKey inBefore
      (fun inside => missing ⟨P, childKey, inside⟩) anc afterKey inAfter

/-- Occurrences of an endpoint form one contiguous segment on a path. -/
theorem carries_convex {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat) {s : Fin H.vertexCount}
    {a b c : Fin ((buildProperLossForest H rank).realNodeCount + 1)}
    (ab : IsForestAncestor (buildProperLossForest H rank).parent a b)
    (bc : IsForestAncestor (buildProperLossForest H rank).parent b c)
    (atA : Carries (buildProperLossForest H rank) s a)
    (atC : Carries (buildProperLossForest H rank) s c) :
    Carries (buildProperLossForest H rank) s b := by
  classical
  induction ab with
  | refl => exact atA
  | step child prev ih =>
    have edge : IsForestAncestor (buildProperLossForest H rank).parent
        ((buildProperLossForest H rank).parent child) child := .step child .refl
    have before := ih (edge.trans bc)
    by_cases carries : Carries (buildProperLossForest H rank) s child
    · exact carries
    · exact False.elim (drops_absent_below rankArc flat before carries bc atC)

/-- The local birth columns recover membership in the queried ancestor
from the record on the parent side of a drop edge. -/
theorem drop_birth_qualifies {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat) {s : Fin H.vertexCount}
    {a child : Fin ((buildProperLossForest H rank).realNodeCount + 1)}
    {birth : Fin ((buildProperLossForest H rank).realNodeCount + 1) → Nat}
    (rows : BirthDepths (buildProperLossForest H rank).parent (buildProperLossForest H rank).depth
      (Carries (buildProperLossForest H rank) s) birth)
    (anc : IsForestAncestor (buildProperLossForest H rank).parent a
      ((buildProperLossForest H rank).parent child))
    (before : Carries (buildProperLossForest H rank) s
      ((buildProperLossForest H rank).parent child)) :
    birth ((buildProperLossForest H rank).parent child) ≤ (buildProperLossForest H rank).depth a ↔
      Carries (buildProperLossForest H rank) s a :=
  birth_le_iff_present (buildProperLossForest_validDepthTree rankArc flat)
    (by rintro ⟨key, eq, _⟩; rw [buildProperLossForest_nodeKey?_root H rank] at eq; cases eq)
    rows (carries_convex rankArc flat) anc before

/-- A record for an endpoint of the starting pair. Each edge is identified
by its child, so the two records of the same edge share one identifier. -/
def DropsFrom {H : LabelledQuotient} (F : ProperLossForest H)
    (A : CutPair H) (child : Fin (F.realNodeCount + 1)) : Prop :=
  ∃ s, A.Mem s ∧ Carries F s (F.parent child) ∧ ¬ Carries F s child

/-- There cannot be three qualifying edges in descending order. This
discharges the two-edge premise of the three-minimum procedure once edge
indices have been translated to the corresponding child nodes. -/
theorem no_three_qualifying_drops {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat)
    {A : CutPair H} {i j k : Fin ((buildProperLossForest H rank).realNodeCount + 1)}
    (ij : IsForestAncestor (buildProperLossForest H rank).parent i
      ((buildProperLossForest H rank).parent j))
    (jk : IsForestAncestor (buildProperLossForest H rank).parent j
      ((buildProperLossForest H rank).parent k))
    (first : DropsFrom (buildProperLossForest H rank) A i)
    (second : DropsFrom (buildProperLossForest H rank) A j)
    (third : DropsFrom (buildProperLossForest H rank) A k) : False := by
  let F := buildProperLossForest H rank
  obtain ⟨s, inA, beforeI, afterI⟩ := first
  obtain ⟨t, inB, beforeJ, afterJ⟩ := second
  obtain ⟨u, inC, beforeK, _⟩ := third
  have ik : IsForestAncestor F.parent i (F.parent k) :=
    (ij.trans (.step j .refl)).trans jk
  have st : s ≠ t := fun eq =>
    drops_absent_below rankArc flat beforeI afterI ij (eq.symm ▸ beforeJ)
  have su : s ≠ u := fun eq =>
    drops_absent_below rankArc flat beforeI afterI ik (eq.symm ▸ beforeK)
  have tu : t ≠ u := fun eq =>
    drops_absent_below rankArc flat beforeJ afterJ jk (eq.symm ▸ beforeK)
  rcases inA with a | a <;> rcases inB with b | b <;> rcases inC with c | c
  all_goals first
    | exact st (a.trans b.symm)
    | exact su (a.trans c.symm)
    | exact tu (b.trans c.symm)

private theorem carries_iff_slot {H : LabelledQuotient} {F : ProperLossForest H}
    {node : Fin (F.realNodeCount + 1)} {A : CutPair H} {s : Fin H.vertexCount}
    (key : F.nodeKey? node = some A) : Carries F s node ↔ A.Mem s := by
  constructor
  · rintro ⟨B, eq, mem⟩
    exact Option.some.inj (eq.symm.trans key) ▸ mem
  · exact fun mem => ⟨A, key, mem⟩

instance carriesDecidable {H : LabelledQuotient} (F : ProperLossForest H)
    (s : Fin H.vertexCount) (node : Fin (F.realNodeCount + 1)) : Decidable (Carries F s node) := by
  cases key : F.nodeKey? node with
  | none =>
    exact isFalse fun ⟨_, eq, _⟩ => by rw [key] at eq; cases eq
  | some A =>
    exact decidable_of_iff (A.Mem s) (carries_iff_slot key).symm

private def slotWeight {H : LabelledQuotient} (F : ProperLossForest H)
    (birth : Fin H.vertexCount → Fin (F.realNodeCount + 1) → Nat)
    (top : Nat) (child : Fin (F.realNodeCount + 1)) (s : Fin H.vertexCount) : Nat :=
  if Carries F s child then top else birth s (F.parent child)

/-- Weight of a forest edge for the drop RMQ. A sentinel strictly above
the queried depths stands for the absence of a record. -/
def dropWeight {H : LabelledQuotient} (F : ProperLossForest H)
    (birth : Fin H.vertexCount → Fin (F.realNodeCount + 1) → Nat)
    (top : Nat) (child : Fin (F.realNodeCount + 1)) : Nat :=
  match F.nodeKey? (F.parent child) with
  | none => top
  | some B => min (slotWeight F birth top child B.fst) (slotWeight F birth top child B.snd)

private theorem min_le_threshold {x y h : Nat} :
    min x y ≤ h ↔ x ≤ h ∨ y ≤ h := by
  by_cases le : x ≤ y
  · rw [Nat.min_eq_left le]
    exact ⟨Or.inl, fun disj => disj.elim id (Nat.le_trans le)⟩
  · have rev : y ≤ x := by omega
    rw [Nat.min_eq_right rev]
    exact ⟨Or.inr, fun disj => disj.elim (Nat.le_trans rev) id⟩

/-- A weight at or below the depth threshold selects precisely a drop
from the starting pair. Both endpoint records can share that edge. -/
theorem dropWeight_qualifies {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat)
    {A : CutPair H} {a child : Fin ((buildProperLossForest H rank).realNodeCount + 1)}
    {birth : Fin H.vertexCount → Fin ((buildProperLossForest H rank).realNodeCount + 1) → Nat} {top : Nat}
    (cols : ∀ s, BirthDepths (buildProperLossForest H rank).parent (buildProperLossForest H rank).depth (Carries (buildProperLossForest H rank) s) (birth s))
    (atA : (buildProperLossForest H rank).nodeKey? a = some A) (sentinel : (buildProperLossForest H rank).depth a < top)
    (anc : IsForestAncestor (buildProperLossForest H rank).parent a ((buildProperLossForest H rank).parent child)) :
    dropWeight (buildProperLossForest H rank) birth top child ≤ (buildProperLossForest H rank).depth a ↔ DropsFrom (buildProperLossForest H rank) A child := by
  let F := buildProperLossForest H rank
  unfold dropWeight
  cases parentKey : F.nodeKey? (F.parent child) with
  | none =>
    refine ⟨fun le => False.elim (Nat.not_le_of_gt sentinel le), ?_⟩
    rintro ⟨_, _, ⟨B, eq, _⟩, _⟩
    rw [parentKey] at eq
    cases eq
  | some B =>
    have slot (s : Fin H.vertexCount) (inParent : B.Mem s) :
        slotWeight F birth top child s ≤ F.depth a ↔ A.Mem s ∧ ¬ Carries F s child := by
      by_cases stays : Carries F s child
      · unfold slotWeight
        rw [ite_eq_left stays]
        exact ⟨fun le => False.elim (Nat.not_le_of_gt sentinel le),
          fun h => False.elim (h.2 stays)⟩
      · unfold slotWeight
        rw [ite_eq_right stays, drop_birth_qualifies rankArc flat (cols s) anc ⟨B, parentKey, inParent⟩,
          carries_iff_slot atA]
        exact ⟨fun present => ⟨present, stays⟩, And.left⟩
    rw [min_le_threshold, slot B.fst (Or.inl rfl), slot B.snd (Or.inr rfl)]
    constructor
    · rintro (⟨mem, missing⟩ | ⟨mem, missing⟩)
      · exact ⟨B.fst, mem, ⟨B, parentKey, Or.inl rfl⟩, missing⟩
      · exact ⟨B.snd, mem, ⟨B, parentKey, Or.inr rfl⟩, missing⟩
    · rintro ⟨s, mem, before, missing⟩
      rcases (carries_iff_slot parentKey).mp before with eq | eq
      · exact Or.inl (eq ▸ ⟨mem, missing⟩)
      · exact Or.inr (eq ▸ ⟨mem, missing⟩)

private theorem before_parent_on_path {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) {a b last : Fin N}
    (aPath : IsForestAncestor parent a last) (bPath : IsForestAncestor parent b last)
    (less : depth a < depth b) : IsForestAncestor parent a (parent b) := by
  have ab := ancestor_of_common_depth_le tree aPath bPath (Nat.le_of_lt less)
  cases ab with
  | refl => exact False.elim (Nat.lt_irrefl _ less)
  | step _ prev => exact prev

/-- The forest drop reader returns exactly the child depths of qualifying
edges and at most two depths. Its only tree lookup inputs are the static
level-ancestor and edge-minimum contracts. -/
theorem dropEdges_on_forest_path {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat) :
    let F := buildProperLossForest H rank
    ∀ {A : CutPair H} {a last : Fin (F.realNodeCount + 1)}
      {birth : Fin H.vertexCount → Fin (F.realNodeCount + 1) → Nat} {top : Nat},
      (∀ s, BirthDepths F.parent F.depth (Carries F s) (birth s)) →
      F.nodeKey? a = some A → F.depth a < top →
      IsForestAncestor F.parent a last →
      ∀ (lookup : TreeLookups F.parent F.depth),
      let weight := fun h => dropWeight F birth top (lookup.level last h)
      ∀ (minima : EdgeMinimum weight (F.depth last)),
      let hits := dropEdges minima (F.depth a) (F.depth last) (F.depth a)
      hits.length ≤ 2 ∧
        ∀ h : Nat, h ∈ hits ↔
          F.depth a < h ∧ h ≤ F.depth last ∧ DropsFrom F A (lookup.level last h) := by
  intro F A a last birth top cols aKey sentinel aPath lookup weight minima hits
  have tree := buildProperLossForest_validDepthTree rankArc flat
  have qualifies (d : Nat) (lo : F.depth a < d) (hi : d ≤ F.depth last) :
      weight d ≤ F.depth a ↔ DropsFrom F A (lookup.level last d) := by
    have nodePath := lookup.level_ancestor last d hi
    have nodeDepth := lookup.level_depth last d hi
    have anc := before_parent_on_path tree aPath nodePath
      (show F.depth a < F.depth (lookup.level last d) from nodeDepth.symm ▸ lo)
    exact dropWeight_qualifies rankArc flat cols aKey sentinel anc
  have noTriple (i j k : Nat) (lo : F.depth a < i) (ij : i < j) (jk : j < k) (hi : k ≤ F.depth last)
      (wi : weight i ≤ F.depth a) (wj : weight j ≤ F.depth a) (wk : weight k ≤ F.depth a) : False := by
    have iHi : i ≤ F.depth last := by omega
    have jHi : j ≤ F.depth last := by omega
    have iPath := lookup.level_ancestor last i iHi
    have jPath := lookup.level_ancestor last j jHi
    have kPath := lookup.level_ancestor last k hi
    have iDepth := lookup.level_depth last i iHi
    have jDepth := lookup.level_depth last j jHi
    have kDepth := lookup.level_depth last k hi
    exact no_three_qualifying_drops rankArc flat
      (before_parent_on_path tree iPath jPath (by rw [iDepth, jDepth]; exact ij))
      (before_parent_on_path tree jPath kPath (by rw [jDepth, kDepth]; exact jk))
      ((qualifies i lo iHi).mp wi)
      ((qualifies j (by omega) jHi).mp wj)
      ((qualifies k (by omega) hi).mp wk)
  refine ⟨dropEdges_length_le_two minima (Nat.le_refl _) noTriple, ?_⟩
  intro h
  rw [show hits = dropEdges minima (F.depth a) (F.depth last) (F.depth a) from rfl,
    mem_dropEdges_iff minima (Nat.le_refl _) noTriple]
  exact ⟨fun ⟨lo, hi, le⟩ => ⟨lo, hi, (qualifies h lo hi).mp le⟩,
    fun ⟨lo, hi, drop⟩ => ⟨lo, hi, (qualifies h lo hi).mpr drop⟩⟩

end PaperB.StaticLookup
