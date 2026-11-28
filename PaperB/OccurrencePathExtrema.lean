module

public import PaperB.RamOccurrenceWeights
public import PaperB.StaticDropChildren

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 2048

namespace PaperB.StaticLookup.Occurrence

open LabelledQuotient
open ExitMap
open ExitMap.Retention (RankBound)

namespace Path

variable {n : Nat} {F : Forest n}

theorem ancestor {x z : Site n} {I : Interval}
    (path : Path F x z I) : IsForestAncestor (Weights.parent F) x.id z.id := by
  induction path with
  | empty => exact .refl
  | @extend y z w v nonroot edge _ ih =>
    apply IsForestAncestor.step
    unfold Weights.parent
    rw [Site.ofId_id, edge]
    exact ih

theorem rankBound {top : Nat} (bounds : ∀ z, RankBound top (F.entering z).2)
    {x z : Site n} {I : Interval} (path : Path F x z I) : RankBound top I := by
  induction path with
  | empty => trivial
  | @extend y z w v nonroot edge _ ih =>
    have next := bounds z
    rw [edge] at next
    cases w <;> cases v <;> simp [RankBound, Interval.join] at * <;> omega

private theorem entering_weights {x y : Site n} {w : Interval}
    (edge : F.entering y = (x, w)) (upper : Bool) (top : Nat) :
    Weights.weight upper top F y.id = Weights.encode upper top w := by
  unfold Weights.weight
  rw [Site.ofId_id, edge]

private theorem endpoint_edge {x y z : Site n} {w v : Interval}
    (real : z ≠ .root) (edge : F.entering z = (y,w))
    (prior : Path F x y v) : OnDownPath (Weights.parent F) x.id z.id z.id := by
  have earlier := F.entering_earlier real
  rw [edge] at earlier
  have strict : x.id.val < z.id.val := Nat.lt_of_le_of_lt prior.id_le earlier
  have tree := Weights.validTree F
  exact ⟨.refl, fun back => by
    have same := tree.eq_of_isForestAncestor_le_depth
      (Path.extend real edge prior).ancestor (tree.depth_le_of_isForestAncestor back)
    exact Nat.ne_of_lt strict (congrArg Fin.val same)⟩

/-- The interval code is an extremum on the physical edge range. If the
range is nonempty, some edge attains that code even when every entering
interval is empty and all weights equal the neutral value. -/
theorem extrema (upper : Bool) (top : Nat) (bounds : ∀ z, RankBound top (F.entering z).2)
    {x z : Site n} {I : Interval} (path : Path F x z I) :
    (∀ e, OnDownPath (Weights.parent F) x.id z.id e →
      if upper then Weights.weight upper top F e ≤ Weights.encode upper top I
      else Weights.encode upper top I ≤ Weights.weight upper top F e) ∧
    (x ≠ z → ∃ e, OnDownPath (Weights.parent F) x.id z.id e ∧
      Weights.weight upper top F e = Weights.encode upper top I) := by
  induction path with
  | empty =>
    exact ⟨fun _ h => (h.2 h.1).elim, fun h => (h rfl).elim⟩
  | @extend y z w v real edge prior ih =>
    let tree := Weights.validTree F
    have down : OnDownPath (Weights.parent F) x.id z.id z.id := endpoint_edge real edge prior
    have parent : Weights.parent F z.id = y.id := by
      unfold Weights.parent
      rw [Site.ofId_id, edge]
    have casesOn (e : Fin (4*n+1)) :
        OnDownPath (Weights.parent F) x.id z.id e ↔
          e = z.id ∨ OnDownPath (Weights.parent F) x.id y.id e := by
      rw [downPath_split tree (Path.extend real edge prior).ancestor down, parent]
      constructor
      · rintro (eq | left | impossible)
        · exact Or.inl eq
        · exact Or.inr left
        · exact (impossible.2 impossible.1).elim
      · rintro (eq | left)
        · exact Or.inl eq
        · exact Or.inr (Or.inl left)
    have next := bounds z
    rw [edge] at next
    have joined := Weights.encode_join upper top (prior.rankBound bounds) next
    have wz := entering_weights edge upper top
    refine ⟨?_, ?_⟩
    · intro e belongs
      rcases (casesOn e).mp belongs with rfl | previous
      · rw [joined, wz]
        cases upper <;> simp <;> omega
      · have earlier := ih.1 e previous
        rw [joined]
        cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at earlier ⊢ <;> omega
    · intro _
      by_cases same : x = y
      · subst y
        have empty := weight_unique prior (.empty x)
        subst v
        exact ⟨z.id, down, by rw [Interval.empty_join]; exact wz⟩
      · obtain ⟨e, on, value⟩ := ih.2 same
        by_cases earlier : Weights.encode upper top v ≤ Weights.encode upper top w
        · cases upper
          · exact ⟨e, (casesOn e).mpr (Or.inr on), by rw [joined, value]; exact (Nat.min_eq_left earlier).symm⟩
          · exact ⟨z.id, down, by rw [joined, wz]; exact (Nat.max_eq_right earlier).symm⟩
        · have rev : Weights.encode upper top w ≤ Weights.encode upper top v := by omega
          cases upper
          · exact ⟨z.id, down, by rw [joined, wz]; exact (Nat.min_eq_right rev).symm⟩
          · exact ⟨e, (casesOn e).mpr (Or.inr on), by rw [joined, value]; exact (Nat.max_eq_left rev).symm⟩

end Path
end PaperB.StaticLookup.Occurrence
