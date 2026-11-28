module

public import PaperB.StaticUnitRangeMinimum
public import PaperB.StaticForestPair

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
LCA from the argminimum of the depth interval between two first visits.
The reader consumes the columns of a depth-first Euler tour.
-/

namespace PaperB.StaticLookup

open LabelledQuotient

/-- One step through a real parent edge of the rooted tree. -/
def TreeWalkStep {N : Nat} (root : Fin N) (parent : Fin N → Fin N)
    (x y : Fin N) : Prop :=
  (x = parent y ∧ y ≠ root) ∨ (y = parent x ∧ x ≠ root)

private theorem TreeWalkStep.swap {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {x y : Fin N} (step : TreeWalkStep root parent x y) :
    TreeWalkStep root parent y x := step.elim Or.inr Or.inl

/-- Each subtree occupies a single interval in the tour. The argument
only needs the interval property for positions holding descendants. -/
structure EulerColumns {N : Nat} (root : Fin N) (parent : Fin N → Fin N) (length : Nat) where
  vertex : Fin length → Fin N
  first : Fin N → Fin length
  first_at : ∀ x, vertex (first x) = x
  adjacent : ∀ i (_ : i + 1 < length),
    TreeWalkStep root parent (vertex ⟨i, by omega⟩) (vertex ⟨i + 1, by omega⟩)
  subtreeInterval : ∀ (a : Fin N) (i j k : Fin length),
    i.val ≤ k.val → k.val ≤ j.val →
    IsForestAncestor parent a (vertex i) → IsForestAncestor parent a (vertex j) →
    IsForestAncestor parent a (vertex k)

private theorem ancestor_step_of_depth {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) {a x y : Fin N}
    (anc : IsForestAncestor parent a x) (step : TreeWalkStep root parent x y)
    (above : depth a ≤ depth y) : IsForestAncestor parent a y := by
  rcases step with ⟨down, _⟩ | ⟨up, child⟩
  · exact .step y (down ▸ anc)
  · rw [up]
    cases anc with
    | refl =>
      rw [up] at above
      have exactDepth := tree.depth_step _ child
      omega
    | step _ prev => exact prev

/-- The depth column has unit steps, as required by the blocked reader. -/
theorem EulerColumns.unit_steps {N length : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tour : EulerColumns root parent length) (tree : ValidDepthTree root parent depth) :
    UnitSteps (fun i => depth (tour.vertex i)) := by
  intro i hi
  obtain ⟨eq, child⟩ | ⟨eq, child⟩ := tour.adjacent i hi
  · exact Or.inl ((tree.depth_step _ child).trans (congrArg (fun v => depth v + 1) eq.symm))
  · exact Or.inr ((tree.depth_step _ child).trans (congrArg (fun v => depth v + 1) eq.symm))

private theorem min_ancestor_on_range {N length : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tour : EulerColumns root parent length) (tree : ValidDepthTree root parent depth)
    {lo hi pos : Fin length} (hit : IsMinimum (fun i => depth (tour.vertex i)) lo.val (hi.val + 1) pos)
    (x : Fin length) (lower : lo.val ≤ x.val) (upper : x.val ≤ hi.val) :
    IsForestAncestor parent (tour.vertex pos) (tour.vertex x) := by
  obtain ⟨posLo, posHi, minimal⟩ := hit
  by_cases right : pos.val ≤ x.val
  · have walk : ∀ d (fit : pos.val + d ≤ x.val),
        IsForestAncestor parent (tour.vertex pos) (tour.vertex ⟨pos.val + d, by have := x.isLt; omega⟩) := by
      intro d
      induction d with
      | zero => intro _; exact .refl
      | succ d ih =>
        intro fit
        let next : Fin length := ⟨pos.val + (d + 1), by have := x.isLt; omega⟩
        have fits : pos.val + d + 1 < length := by have := x.isLt; omega
        have step := tour.adjacent (pos.val + d) fits
        have nextEq : (⟨pos.val + d + 1, fits⟩ : Fin length) = next := Fin.ext (by dsimp [next]; omega)
        rw [nextEq] at step
        exact ancestor_step_of_depth tree (ih (by omega)) step
          (minimal next (by dsimp [next]; omega) (by dsimp [next]; omega))
    have reaches := walk (x.val - pos.val) (by omega)
    have eq : (⟨pos.val + (x.val - pos.val), by have := x.isLt; omega⟩ : Fin length) = x :=
      Fin.ext (Nat.add_sub_of_le right)
    rw [eq] at reaches
    exact reaches
  · have walk : ∀ d (fit : d ≤ pos.val - x.val),
        IsForestAncestor parent (tour.vertex pos) (tour.vertex ⟨pos.val - d, by have := pos.isLt; omega⟩) := by
      intro d
      induction d with
      | zero => intro _; exact .refl
      | succ d ih =>
        intro fit
        let next : Fin length := ⟨pos.val - (d + 1), by have := pos.isLt; omega⟩
        have fits : next.val + 1 < length := by dsimp [next]; have := pos.isLt; omega
        have step := tour.adjacent next.val fits
        have prevEq : (⟨next.val + 1, fits⟩ : Fin length) =
            ⟨pos.val - d, by have := pos.isLt; omega⟩ := Fin.ext (by dsimp [next]; omega)
        rw [prevEq] at step
        exact ancestor_step_of_depth tree (ih (by omega)) step.swap
          (minimal next (by dsimp [next]; omega) (by dsimp [next]; omega))
    have reaches := walk (pos.val - x.val) (Nat.le_refl _)
    have eq : (⟨pos.val - (pos.val - x.val), by have := pos.isLt; omega⟩ : Fin length) = x :=
      Fin.ext (Nat.sub_sub_self (Nat.le_of_lt (Nat.lt_of_not_ge right)))
    rw [eq] at reaches
    exact reaches

/-- The minimum depth position between any two tour positions holds their
lowest common ancestor. This applies in particular to first visits. -/
theorem EulerColumns.minimum_lca {N length : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tour : EulerColumns root parent length) (tree : ValidDepthTree root parent depth)
    {lo hi pos : Fin length} (ordered : lo.val ≤ hi.val)
    (hit : IsMinimum (fun i => depth (tour.vertex i)) lo.val (hi.val + 1) pos) :
    IsForestAncestor parent (tour.vertex pos) (tour.vertex lo) ∧
      IsForestAncestor parent (tour.vertex pos) (tour.vertex hi) ∧
      ∀ a, IsForestAncestor parent a (tour.vertex lo) → IsForestAncestor parent a (tour.vertex hi) →
        IsForestAncestor parent a (tour.vertex pos) := by
  exact ⟨min_ancestor_on_range tour tree hit lo (Nat.le_refl _) ordered,
    min_ancestor_on_range tour tree hit hi ordered (Nat.le_refl _),
    fun a left right => tour.subtreeInterval a lo hi pos hit.1 (by have := hit.2.1; omega) left right⟩

/-- A reader for supplied Euler columns. It captures the prebuilt minima
and takes two tree vertices per query. -/
def EulerColumns.lcaRead {N length : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tour : EulerColumns root parent length)
    (table : BlockLookups (fun i => depth (tour.vertex i)) (P := uniformPartition length
      (blockWidth length) (blockWidth_pos length) (Fin.pos (tour.first root))))
    (x y : Fin N) : Fin N :=
  let i := tour.first x
  let j := tour.first y
  if forward : i.val ≤ j.val then tour.vertex (table.query i j forward)
  else tour.vertex (table.query j i (by omega))

theorem EulerColumns.lcaRead_exact {N length : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tour : EulerColumns root parent length) (tree : ValidDepthTree root parent depth)
    (table : BlockLookups (fun i => depth (tour.vertex i)) (P := uniformPartition length
      (blockWidth length) (blockWidth_pos length) (Fin.pos (tour.first root))))
    (x y : Fin N) :
    let a := tour.lcaRead table x y
    IsForestAncestor parent a x ∧ IsForestAncestor parent a y ∧
      ∀ z, IsForestAncestor parent z x → IsForestAncestor parent z y → IsForestAncestor parent z a := by
  unfold EulerColumns.lcaRead
  dsimp only
  split
  · rename_i forward
    have exactMin := tour.minimum_lca tree forward (table.query_exact _ _ forward)
    simpa only [tour.first_at] using exactMin
  · rename_i backward
    have rev : (tour.first y).val ≤ (tour.first x).val := by omega
    have ⟨left, right, lowest⟩ := tour.minimum_lca tree rev (table.query_exact _ _ rev)
    simp only [tour.first_at] at left right lowest
    exact ⟨right, left, fun z atX atY => lowest z atY atX⟩

/-- Build the shared shape and macro tables once from verified Euler columns. -/
def EulerColumns.buildMinima {N length : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tour : EulerColumns root parent length) (tree : ValidDepthTree root parent depth) :
    BlockLookups (fun i => depth (tour.vertex i)) (P := uniformPartition length
      (blockWidth length) (blockWidth_pos length) (Fin.pos (tour.first root))) :=
  buildUnitReader (fun i => depth (tour.vertex i)) (tour.unit_steps tree) (Fin.pos (tour.first root))

end PaperB.StaticLookup
