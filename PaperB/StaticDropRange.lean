module

public import Lean

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
The birth-depth threshold query on an ancestor path. The range indices
are child depths, so the lower bound is strict and the upper bound is
inclusive. The lookup invokes at most three range minima.
-/

namespace PaperB.StaticLookup

/-- The minimum reports an index, so a successful query can split the range
at the corresponding edge. A missing minimum certifies an empty range. -/
structure EdgeMinimum (weights : Nat → Nat) (limit : Nat) where
  minAt : Nat → Nat → Option Nat
  sound : ∀ {lo hi i}, hi ≤ limit → minAt lo hi = some i →
    lo < i ∧ i ≤ hi ∧ ∀ j, lo < j → j ≤ hi → weights i ≤ weights j
  complete : ∀ {lo hi}, lo < hi → hi ≤ limit → ∃ i, minAt lo hi = some i

/-- One minimum suffices for an existence test at a fixed threshold. -/
def thresholdHit {weights : Nat → Nat} {limit : Nat}
    (Q : EdgeMinimum weights limit) (lo hi threshold : Nat) : Option Nat :=
  match Q.minAt lo hi with
  | none => none
  | some i => if weights i ≤ threshold then some i else none

private theorem thresholdHit_sound {weights : Nat → Nat} {limit lo hi threshold i : Nat}
    {Q : EdgeMinimum weights limit} (fit : hi ≤ limit)
    (result : thresholdHit Q lo hi threshold = some i) :
    lo < i ∧ i ≤ hi ∧ weights i ≤ threshold := by
  unfold thresholdHit at result
  split at result
  · cases result
  · rename_i a found
    split at result
    · rename_i passes
      have eq := Option.some.inj result
      subst a
      obtain ⟨lower, upper, _⟩ := Q.sound fit found
      exact ⟨lower, upper, passes⟩
    · cases result

private theorem thresholdHit_complete {weights : Nat → Nat} {limit lo hi threshold j : Nat}
    (Q : EdgeMinimum weights limit) (fit : hi ≤ limit) (lower : lo < j)
    (upper : j ≤ hi) (passes : weights j ≤ threshold) :
    ∃ i, thresholdHit Q lo hi threshold = some i := by
  obtain ⟨i, found⟩ := Q.complete (Nat.lt_of_lt_of_le lower upper) fit
  have hmin := (Q.sound fit found).2.2 j lower upper
  exact ⟨i, by simp [thresholdHit, found, Nat.le_trans hmin passes]⟩

/-- Find the qualifying child depths in a path. A hit at the first child
depth is included because the initial call covers `(lo, hi]`. -/
def dropEdges {weights : Nat → Nat} {limit : Nat}
    (Q : EdgeMinimum weights limit) (lo hi threshold : Nat) : List Nat :=
  match thresholdHit Q lo hi threshold with
  | none => []
  | some i =>
    i :: ((thresholdHit Q lo (i - 1) threshold).toList ++
      (thresholdHit Q i hi threshold).toList)

private theorem le_pair_eq_or_contradiction
    {P : Nat → Prop} {lo hi i a j : Nat}
    (noTriple : ∀ u v w, lo < u → u < v → v < w → w ≤ hi →
      P u → P v → P w → False)
    (lowerA : lo < a) (lowerJ : lo < j) (aboveA : a < i) (aboveJ : j < i)
    (upperI : i ≤ hi) (passA : P a) (passJ : P j) (passI : P i) : j = a := by
  rcases Nat.lt_trichotomy j a with earlier | eq | later
  · exact False.elim (noTriple j a i lowerJ earlier aboveA upperI passJ passA passI)
  · exact eq
  · exact False.elim (noTriple a j i lowerA later aboveJ upperI passA passJ passI)

private theorem ge_pair_eq_or_contradiction
    {P : Nat → Prop} {lo hi i a j : Nat}
    (noTriple : ∀ u v w, lo < u → u < v → v < w → w ≤ hi →
      P u → P v → P w → False)
    (lowerI : lo < i) (aboveA : i < a) (aboveJ : i < j)
    (upperA : a ≤ hi) (upperJ : j ≤ hi) (passA : P a) (passJ : P j) (passI : P i) : j = a := by
  rcases Nat.lt_trichotomy j a with earlier | eq | later
  · exact False.elim (noTriple i j a lowerI aboveJ earlier upperA passI passJ passA)
  · exact eq
  · exact False.elim (noTriple i a j lowerI aboveA later upperJ passI passA passJ)

/-- Three minimum queries report every hit if at most two distinct edges
meet the threshold. One returned edge may carry both endpoint records. -/
theorem mem_dropEdges_iff {weights : Nat → Nat} {limit lo hi threshold j : Nat}
    (Q : EdgeMinimum weights limit) (fit : hi ≤ limit)
    (noTriple : ∀ a b c, lo < a → a < b → b < c → c ≤ hi →
      weights a ≤ threshold → weights b ≤ threshold → weights c ≤ threshold → False) :
    j ∈ dropEdges Q lo hi threshold ↔ lo < j ∧ j ≤ hi ∧ weights j ≤ threshold := by
  constructor
  · intro mem
    unfold dropEdges at mem
    cases first : thresholdHit Q lo hi threshold with
    | none => simp [first] at mem
    | some i =>
      obtain ⟨iLo, iHi, iPass⟩ := thresholdHit_sound fit first
      simp only [first, List.mem_cons, List.mem_append, Option.mem_toList] at mem
      rcases mem with rfl | left | right
      · exact ⟨iLo, iHi, iPass⟩
      · obtain ⟨jLo, jHi, jPass⟩ :=
          thresholdHit_sound (show i - 1 ≤ limit by omega) left
        exact ⟨jLo, by omega, jPass⟩
      · obtain ⟨jLo, jHi, jPass⟩ := thresholdHit_sound fit right
        exact ⟨by omega, jHi, jPass⟩
  · rintro ⟨jLo, jHi, jPass⟩
    obtain ⟨i, first⟩ := thresholdHit_complete Q fit jLo jHi jPass
    obtain ⟨iLo, iHi, iPass⟩ := thresholdHit_sound fit first
    simp only [dropEdges, first, List.mem_cons, List.mem_append, Option.mem_toList]
    rcases Nat.lt_trichotomy j i with earlier | eq | later
    · have leftFit : i - 1 ≤ limit := by omega
      obtain ⟨a, left⟩ := thresholdHit_complete Q leftFit jLo (by omega) jPass
      obtain ⟨aLo, aHi, aPass⟩ := thresholdHit_sound leftFit left
      have same := le_pair_eq_or_contradiction noTriple aLo jLo
        (by omega) earlier iHi aPass jPass iPass
      exact Or.inr (Or.inl (same ▸ left))
    · exact Or.inl eq
    · obtain ⟨a, right⟩ := thresholdHit_complete Q fit later jHi jPass
      obtain ⟨aLo, aHi, aPass⟩ := thresholdHit_sound fit right
      have same := ge_pair_eq_or_contradiction noTriple iLo aLo later aHi jHi aPass jPass iPass
      exact Or.inr (Or.inr (same ▸ right))

/-- Only two records need to survive the query even when both residual
ranges were tested. -/
theorem dropEdges_length_le_two {weights : Nat → Nat} {limit lo hi threshold : Nat}
    (Q : EdgeMinimum weights limit) (fit : hi ≤ limit)
    (noTriple : ∀ a b c, lo < a → a < b → b < c → c ≤ hi →
      weights a ≤ threshold → weights b ≤ threshold → weights c ≤ threshold → False) :
    (dropEdges Q lo hi threshold).length ≤ 2 := by
  unfold dropEdges
  split
  · simp
  · rename_i i first
    obtain ⟨_, iHi, iPass⟩ := thresholdHit_sound fit first
    cases left : thresholdHit Q lo (i - 1) threshold with
    | none => cases right : thresholdHit Q i hi threshold <;> simp
    | some a =>
      cases right : thresholdHit Q i hi threshold with
      | none => simp
      | some b =>
        obtain ⟨aLo, aHi, aPass⟩ :=
          thresholdHit_sound (show i - 1 ≤ limit by omega) left
        obtain ⟨bLo, bHi, bPass⟩ := thresholdHit_sound fit right
        exact False.elim (noTriple a i b aLo (by omega) bLo bHi aPass iPass bPass)

end PaperB.StaticLookup
