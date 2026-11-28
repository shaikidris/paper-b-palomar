module

public import PaperB.RamDropWeightInputs

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup

open LabelledQuotient
open Reconstruction (Separates)

variable {n : Nat} {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}

/-- The edge entering `e` lies on the path from an ancestor to a descendant. -/
def OnDownPath (parent : Fin n → Fin n) (a c e : Fin n) : Prop :=
  IsForestAncestor parent e c ∧ ¬ IsForestAncestor parent e a

theorem separates_iff_downPath {a c e : Fin n} (aPath : IsForestAncestor parent a c) :
    Separates parent e a c ↔ OnDownPath parent a c e := by
  classical
  unfold Separates OnDownPath
  by_cases sideA : IsForestAncestor parent e a
  · have sideC := sideA.trans aPath
    simp [sideA, sideC]
  · simp [sideA]

theorem OnDownPath.aboveParent (T : ValidDepthTree root parent depth)
    {a c e : Fin n} (aPath : IsForestAncestor parent a c) (hit : OnDownPath parent a c e) :
    IsForestAncestor parent a (parent e) := by
  have earlier := Nat.lt_of_not_ge fun ge =>
    hit.2 (ancestor_of_common_depth_le T hit.1 aPath ge)
  have aE := ancestor_of_common_depth_le T aPath hit.1 (Nat.le_of_lt earlier)
  cases aE with
  | refl => exact (Nat.lt_irrefl _ earlier).elim
  | step _ prev => exact prev

private theorem parent_side {e b : Fin n} (other : e ≠ b) :
    IsForestAncestor parent e b ↔ IsForestAncestor parent e (parent b) := by
  constructor
  · intro bPath
    cases bPath with
    | refl => exact (other rfl).elim
    | step _ prev => exact prev
  · exact fun h => .step b h

/-- Splitting at a reported edge skips precisely that edge. The two
remaining ranges use its parent and child IDs directly. -/
theorem downPath_split {a c b e : Fin n} (T : ValidDepthTree root parent depth)
    (aPath : IsForestAncestor parent a c) (bPath : OnDownPath parent a c b) :
    OnDownPath parent a c e ↔
      e = b ∨ OnDownPath parent a (parent b) e ∨ OnDownPath parent b c e := by
  constructor
  · intro ePath
    by_cases same : e = b
    · exact Or.inl same
    · by_cases upper : IsForestAncestor parent e b
      · exact Or.inr (Or.inl ⟨(parent_side same).mp upper, ePath.2⟩)
      · exact Or.inr (Or.inr ⟨ePath.1, upper⟩)
  · rintro (rfl | ⟨up, notA⟩ | ⟨down, notB⟩)
    · exact bPath
    · exact ⟨(IsForestAncestor.step b up).trans bPath.1, notA⟩
    · have ab := IsForestAncestor.step b (bPath.aboveParent T aPath)
      exact ⟨down, fun ea => notB (ea.trans ab)⟩

/-- A directional minimum returns `none` exactly for an empty path.
The order of a nonempty path is represented by its two endpoints. -/
structure DownMinimum (parent : Fin n → Fin n) (weight : Fin n → Nat) where
  find : Fin n → Fin n → Option (Fin n)
  sound : ∀ {a c e}, IsForestAncestor parent a c → find a c = some e →
    OnDownPath parent a c e ∧ ∀ j, OnDownPath parent a c j → weight e ≤ weight j
  complete : ∀ {a c}, IsForestAncestor parent a c → a ≠ c → ∃ e, find a c = some e

variable {weight : Fin n → Nat}

def thresholdDown (Q : DownMinimum parent weight) (a c : Fin n) (threshold : Nat) :
    Option (Fin n) :=
  (Q.find a c).filter fun e => weight e ≤ threshold

private theorem thresholdDown_sound (Q : DownMinimum parent weight) {a c e : Fin n}
    {threshold : Nat} (path : IsForestAncestor parent a c)
    (hit : thresholdDown Q a c threshold = some e) :
    OnDownPath parent a c e ∧ weight e ≤ threshold := by
  unfold thresholdDown at hit
  rw [Option.filter_eq_some_iff] at hit
  exact ⟨(Q.sound path hit.1).1, of_decide_eq_true hit.2⟩

private theorem thresholdDown_complete (Q : DownMinimum parent weight) {a c e : Fin n}
    {threshold : Nat} (path : IsForestAncestor parent a c) (hit : OnDownPath parent a c e)
    (passes : weight e ≤ threshold) : ∃ b, thresholdDown Q a c threshold = some b := by
  have distinct : a ≠ c := fun eq => hit.2 (eq ▸ hit.1)
  obtain ⟨b, low⟩ := Q.complete path distinct
  exact ⟨b, by simp [thresholdDown, low, Nat.le_trans ((Q.sound path low).2 e hit) passes]⟩

def dropChildren (Q : DownMinimum parent weight) (a c : Fin n) (threshold : Nat) : List (Fin n) :=
  match thresholdDown Q a c threshold with
  | none => []
  | some b => b :: ((thresholdDown Q a (parent b) threshold).toList ++ (thresholdDown Q b c threshold).toList)

/-- At most three minima find all qualifying child IDs, including a
drop on the first edge leaving `a`. The code uses one parent lookup. -/
theorem mem_dropChildren_iff (T : ValidDepthTree root parent depth) (Q : DownMinimum parent weight)
    {a c : Fin n} {threshold : Nat} (path : IsForestAncestor parent a c)
    (noTriple : ∀ x y z, OnDownPath parent a c x → OnDownPath parent a c y →
      OnDownPath parent a c z → weight x ≤ threshold → weight y ≤ threshold →
      weight z ≤ threshold → x ≠ y → x ≠ z → y ≠ z → False) (e : Fin n) :
    e ∈ dropChildren Q a c threshold ↔ OnDownPath parent a c e ∧ weight e ≤ threshold := by
  cases first : thresholdDown Q a c threshold with
  | none =>
    simp only [dropChildren, first, List.not_mem_nil, false_iff]
    intro ⟨ePath, ePass⟩
    obtain ⟨_, existsHit⟩ := thresholdDown_complete Q path ePath ePass
    rw [first] at existsHit
    cases existsHit
  | some b =>
    obtain ⟨bPath, bPass⟩ := thresholdDown_sound Q path first
    have up := bPath.aboveParent T path
    have before_ne {j : Fin n} (hj : OnDownPath parent a (parent b) j) : j ≠ b := by
      rintro rfl
      have neq : j ≠ root := fun h => bPath.2 (h ▸ T.isForestAncestor_root _)
      have le := T.depth_le_of_isForestAncestor hj.1
      have desc := T.depth_step j neq
      omega
    have after_ne {j : Fin n} (hj : OnDownPath parent b c j) : j ≠ b :=
      fun h => hj.2 (h ▸ IsForestAncestor.refl)
    have before_on {j : Fin n} (hj : OnDownPath parent a (parent b) j) : OnDownPath parent a c j :=
      (downPath_split T path bPath).mpr (Or.inr (Or.inl hj))
    have after_on {j : Fin n} (hj : OnDownPath parent b c j) : OnDownPath parent a c j :=
      (downPath_split T path bPath).mpr (Or.inr (Or.inr hj))
    simp only [dropChildren, first, List.mem_cons, List.mem_append, Option.mem_toList]
    constructor
    · rintro (rfl | left | right)
      · exact ⟨bPath, bPass⟩
      · obtain ⟨h, p⟩ := thresholdDown_sound Q up left
        exact ⟨before_on h, p⟩
      · obtain ⟨h, p⟩ := thresholdDown_sound Q bPath.1 right
        exact ⟨after_on h, p⟩
    · rintro ⟨ePath, ePass⟩
      rcases (downPath_split T path bPath).mp ePath with eq | h | h
      · exact Or.inl eq
      · obtain ⟨j, chosen⟩ := thresholdDown_complete Q up h ePass
        obtain ⟨jPath, jPass⟩ := thresholdDown_sound Q up chosen
        have eq : e = j := by
          apply Classical.byContradiction
          intro ne
          exact noTriple e j b ePath (before_on jPath) bPath ePass jPass bPass
            ne (before_ne h) (before_ne jPath)
        exact Or.inr (Or.inl (eq.symm ▸ chosen))
      · obtain ⟨j, chosen⟩ := thresholdDown_complete Q bPath.1 h ePass
        obtain ⟨jPath, jPass⟩ := thresholdDown_sound Q bPath.1 chosen
        have eq : e = j := by
          apply Classical.byContradiction
          intro ne
          exact noTriple e j b ePath (after_on jPath) bPath ePass jPass bPass
            ne (after_ne h) (after_ne jPath)
        exact Or.inr (Or.inr (eq.symm ▸ chosen))

theorem dropChildren_length_le_two (T : ValidDepthTree root parent depth) (Q : DownMinimum parent weight)
    {a c : Fin n} {threshold : Nat} (path : IsForestAncestor parent a c)
    (noTriple : ∀ x y z, OnDownPath parent a c x → OnDownPath parent a c y →
      OnDownPath parent a c z → weight x ≤ threshold → weight y ≤ threshold →
      weight z ≤ threshold → x ≠ y → x ≠ z → y ≠ z → False) :
    (dropChildren Q a c threshold).length ≤ 2 := by
  unfold dropChildren
  split
  · simp
  · rename_i b first
    obtain ⟨bPath, bPass⟩ := thresholdDown_sound Q path first
    cases left : thresholdDown Q a (parent b) threshold with
    | none => cases right : thresholdDown Q b c threshold <;> simp
    | some l =>
      cases right : thresholdDown Q b c threshold with
      | none => simp
      | some r =>
        obtain ⟨lp, lw⟩ := thresholdDown_sound Q (bPath.aboveParent T path) left
        obtain ⟨rp, rw⟩ := thresholdDown_sound Q bPath.1 right
        have lr : l ≠ r := fun same => rp.2 (same ▸ IsForestAncestor.step b lp.1)
        have br : b ≠ r := fun same => rp.2 (same ▸ IsForestAncestor.refl)
        have lb : l ≠ b := by
          intro same
          subst l
          have real : b ≠ root := fun h => bPath.2 (h ▸ T.isForestAncestor_root _)
          have step := T.depth_step b real
          have below := T.depth_le_of_isForestAncestor lp.1
          omega
        have split := downPath_split (e := l) T path bPath
        exact False.elim (noTriple l b r (split.mpr (Or.inr (Or.inl lp))) bPath
          ((downPath_split T path bPath).mpr (Or.inr (Or.inr rp))) lw bPass rw lb lr br)

end PaperB.StaticLookup
