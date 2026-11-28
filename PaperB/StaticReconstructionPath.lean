module

public import PaperB.StaticReconstruction
public import PaperB.StaticDropRange

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Reconstruction

open LabelledQuotient

variable {n m : Nat} {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
variable {O : Order root} {links : Fin m → Fin m} {r' : Fin m} {d' : Fin m → Nat}

local notation "Anc" => IsForestAncestor parent

/-- For an ancestor range, the separating edges are the edges between
the endpoints, excluding the edge entering the starting ancestor. -/
theorem separates_of_ancestor {a b e : Fin n} (ab : Anc a b) :
    Separates parent e a b ↔ Anc e b ∧ ¬ Anc e a := by
  classical
  constructor
  · intro sep
    by_cases ea : Anc e a
    · exact False.elim (sep ⟨fun _ => ea.trans ab, fun _ => ea⟩)
    · by_cases eb : Anc e b
      · exact ⟨eb, ea⟩
      · exact False.elim (sep ⟨fun h => (ea h).elim, fun h => (eb h).elim⟩)
  · rintro ⟨eb, notA⟩ same
    exact notA (same.mpr eb)

/-- The word retained at an internal node is the ID of the edge that
created the merge. The external LCA index returns that node in one
lookup on the two leaf IDs. -/
structure Labels (R : Replay parent O links) where
  read : Fin m → Fin n
  atJoin : ∀ i, read (R.join i) = O.edge i

namespace Labels

variable {R : Replay parent O links}
variable (B : Labels R) (Q : TreeLookups links d')

def edge (a b : Fin n) : Fin n :=
  B.read (Q.lca (R.leaf a) (R.leaf b))

theorem min_spec (T : ValidDepthTree root parent depth) (T' : ValidDepthTree r' links d')
    (weight : Fin n → Nat)
    (decreasing : ∀ {e f}, e ≠ root → f ≠ root → O.rank e ≤ O.rank f → weight f ≤ weight e)
    {a b : Fin n} (neq : a ≠ b) :
    let c := B.edge Q a b
    c ≠ root ∧ Separates parent c a b ∧
      ∀ e, e ≠ root → Separates parent e a b → weight c ≤ weight e := by
  obtain ⟨i, eq, sep, min⟩ := R.lca_min_edge T T' Q weight decreasing neq
  unfold edge
  rw [eq, B.atJoin]
  exact ⟨O.nonroot i, sep, min⟩

theorem max_spec (T : ValidDepthTree root parent depth) (T' : ValidDepthTree r' links d')
    (weight : Fin n → Nat)
    (increasing : ∀ {e f}, e ≠ root → f ≠ root → O.rank e ≤ O.rank f → weight e ≤ weight f)
    {a b : Fin n} (neq : a ≠ b) :
    let c := B.edge Q a b
    c ≠ root ∧ Separates parent c a b ∧
      ∀ e, e ≠ root → Separates parent e a b → weight e ≤ weight c := by
  obtain ⟨i, eq, sep, max⟩ := R.lca_max_edge T T' Q weight increasing neq
  unfold edge
  rw [eq, B.atJoin]
  exact ⟨O.nonroot i, sep, max⟩

end Labels

variable (T : ValidDepthTree root parent depth) (base : TreeLookups parent depth)

/-- Interpret a numeric depth as an edge on the path to `c`. -/
def depthWeights (weight : Fin n → Nat) (c : Fin n) (j : Nat) : Nat :=
  weight (base.level c j)

include T in
private theorem range_edge (c : Fin n) {lo hi : Nat} (nonempty : lo < hi)
    (fit : hi ≤ depth c) {e : Fin n} :
    Separates parent e (base.level c lo) (base.level c hi) ↔
      Anc e c ∧ lo < depth e ∧ depth e ≤ hi := by
  have loFit : lo ≤ depth c := Nat.le_trans (Nat.le_of_lt nonempty) fit
  have loAnc := base.level_ancestor c lo loFit
  have hiAnc := base.level_ancestor c hi fit
  have loDepth := base.level_depth c lo loFit
  have hiDepth := base.level_depth c hi fit
  have reach : Anc (base.level c lo) (base.level c hi) :=
    ancestor_of_common_depth_le T loAnc hiAnc (by omega)
  rw [separates_of_ancestor reach]
  constructor
  · rintro ⟨ae, notLo⟩
    have good := ae.trans hiAnc
    refine ⟨good, ?_, ?_⟩
    · by_cases before : depth e ≤ lo
      · exact False.elim (notLo (ancestor_of_common_depth_le T good loAnc (by omega)))
      · omega
    · have h := T.depth_le_of_isForestAncestor ae
      omega
  · rintro ⟨ae, gt, le⟩
    refine ⟨ancestor_of_common_depth_le T ae hiAnc (by omega), ?_⟩
    intro ea
    have before := T.depth_le_of_isForestAncestor ea
    omega

include T in
/-- The pair-forest drop reader now has its numeric-range interface.
A nonempty range performs two level-ancestor lookups, one
reconstruction-tree LCA and one read of the original edge label. -/
def depthMinimum (T' : ValidDepthTree r' links d') (R : Replay parent O links)
    (Q : TreeLookups links d') (B : Labels R) (weight : Fin n → Nat)
    (decreasing : ∀ {e f}, e ≠ root → f ≠ root → O.rank e ≤ O.rank f → weight f ≤ weight e)
    (c : Fin n) : EdgeMinimum (depthWeights base weight c) (depth c) where
  minAt lo hi :=
    if lo < hi then some (depth (B.edge Q (base.level c lo) (base.level c hi)))
    else none
  sound := by
    intro lo hi ans hFit hFound
    by_cases nonempty : lo < hi
    · have eq : depth (B.edge Q (base.level c lo) (base.level c hi)) = ans := by
        apply Option.some.inj
        simpa only [ite_eq_left nonempty] using hFound
      have loFit := Nat.le_trans (Nat.le_of_lt nonempty) hFit
      have neq : base.level c lo ≠ base.level c hi := by
        intro same
        have l := base.level_depth c lo loFit
        have h := base.level_depth c hi hFit
        rw [same] at l
        omega
      let e := B.edge Q (base.level c lo) (base.level c hi)
      have min := B.min_spec Q T T' weight decreasing neq
      dsimp only at min
      have atEdge := (range_edge T base c nonempty hFit).mp min.2.1
      rw [← eq]
      refine ⟨atEdge.2.1, atEdge.2.2, ?_⟩
      have edgeAt : base.level c (depth e) = e := by
        have fit : depth e ≤ depth c := Nat.le_trans atEdge.2.2 hFit
        exact T.eq_of_ancestors_same_depth (base.level_ancestor c (depth e) fit)
          atEdge.1 (base.level_depth c (depth e) fit)
      intro j lower upper
      let other := base.level c j
      have otherFit : j ≤ depth c := Nat.le_trans upper hFit
      have otherDepth := base.level_depth c j otherFit
      have real : other ≠ root := by
        intro isRoot
        change depth other = j at otherDepth
        rw [isRoot, T.depth_root] at otherDepth
        omega
      have separates := (range_edge T base c nonempty hFit).mpr
        ⟨base.level_ancestor c j otherFit, by rw [otherDepth]; exact lower,
          by rw [otherDepth]; exact upper⟩
      change weight (base.level c (depth e)) ≤ weight other
      rw [edgeAt]
      exact min.2.2 other real separates
    · simp [ite_eq_right nonempty] at hFound
  complete := by
    intro lo hi nonempty _
    exact ⟨_, ite_eq_left nonempty⟩

end PaperB.StaticLookup.Reconstruction
