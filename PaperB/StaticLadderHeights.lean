module

public import PaperB.StaticEulerLevel

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.LadderHeights

open LabelledQuotient

variable {N : Nat} {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}

/-- Preorder is sufficient. The sweep only needs each real parent to
    precede its children and reads the vertices in the reverse order. -/
structure Order (root : Fin N) (parent : Fin N → Fin N) where
  atRank : Fin N → Fin N
  rank : Fin N → Fin N
  at_rank : ∀ v, atRank (rank v) = v
  rank_at : ∀ j, rank (atRank j) = j
  parent_before : ∀ v, v ≠ root → (rank (parent v)).val < (rank v).val

/-- A deepest known descendant and the first edge toward it. -/
structure Row (N : Nat) where
  bottom : Fin N
  child : Option (Fin N)

abbrev Rows (N : Nat) := Vector (Row N) N

def initial (N : Nat) : Rows N :=
  Vector.ofFn fun v => ⟨v, none⟩

def offer (root : Fin N) (parent : Fin N → Fin N) (depth : Fin N → Nat)
    (rows : Rows N) (v : Fin N) : Rows N :=
  if v = root then rows else
    let p := parent v
    let bottom := rows[v.val].bottom
    if depth rows[p.val].bottom < depth bottom then
      rows.set p.val ⟨bottom, some v⟩
    else rows

/-- Exactly one offer per rank. The loop uses reverse rank lookups without
    building a reversed copy of the preorder. -/
def sweep (order : Order root parent) (depth : Fin N → Nat) :
    (left : Nat) → left ≤ N → Rows N → Rows N
  | 0, _, rows => rows
  | k + 1, fit, rows =>
      let v := order.atRank ⟨k, by omega⟩
      sweep order depth k (by omega) (offer root parent depth rows v)

def build (order : Order root parent) (depth : Fin N → Nat) : Rows N :=
  sweep order depth N (Nat.le_refl _) (initial N)

structure SweepOK (order : Order root parent) (depth : Fin N → Nat)
    (left : Nat) (rows : Rows N) : Prop where
  descends : ∀ a, IsForestAncestor parent a rows[a.val].bottom
  chosen : ∀ a : Fin N, match rows[a.val].child with
    | none => rows[a.val].bottom = a
    | some c => c ≠ root ∧ parent c = a ∧ left ≤ (order.rank c).val ∧
        rows[a.val].bottom = rows[c.val].bottom
  covers : ∀ a, a ≠ root → left ≤ (order.rank a).val →
    depth rows[a.val].bottom ≤ depth rows[(parent a).val].bottom

theorem initial_ok (order : Order root parent) (depth : Fin N → Nat) :
    SweepOK order depth N (initial N) where
  descends a := by simpa [initial] using
    (IsForestAncestor.refl (parent := parent) (a := a))
  chosen a := by simp [initial]
  covers a _ h := False.elim (Nat.not_lt_of_ge h (order.rank a).isLt)

private theorem row_at_set (rows : Rows N) (p : Fin N) (row : Row N) (a : Fin N) :
    (rows.set p.val row)[a.val] = if p = a then row else rows[a.val] := by
  rw [Vector.getElem_set]
  simp only [Fin.ext_iff]

private theorem offer_step (order : Order root parent) (depth : Fin N → Nat)
    {rows : Rows N} {k : Nat} {v : Fin N} (atV : (order.rank v).val = k)
    (old : SweepOK order depth (k + 1) rows) :
    SweepOK order depth k (offer root parent depth rows v) := by
  have unique (a : Fin N) (h : (order.rank a).val = k) : a = v := by
    have rankEq : order.rank a = order.rank v := Fin.ext (h.trans atV.symm)
    rw [← order.at_rank a, rankEq, order.at_rank]
  have oldChosen (a : Fin N) : match rows[a.val].child with
      | none => rows[a.val].bottom = a
      | some c => c ≠ root ∧ parent c = a ∧ k ≤ (order.rank c).val ∧
          rows[a.val].bottom = rows[c.val].bottom := by
    have h := old.chosen a
    cases selected : rows[a.val].child with
    | none => simpa only [selected] using h
    | some c =>
      rw [selected] at h
      exact ⟨h.1, h.2.1, by have := h.2.2.1; omega, h.2.2.2⟩
  by_cases atRoot : v = root
  · rw [offer, ite_eq_left atRoot]
    refine ⟨old.descends, oldChosen, ?_⟩
    intro a aNonroot done
    exact old.covers a aNonroot (by
      have ne : (order.rank a).val ≠ k := by
        intro how
        exact aNonroot ((unique a how).trans atRoot)
      omega)
  · rw [offer, ite_eq_right atRoot]
    let p := parent v
    change SweepOK order depth k
      (if depth rows[p.val].bottom < depth rows[v.val].bottom then
        rows.set p.val ⟨rows[v.val].bottom, some v⟩ else rows)
    have before : (order.rank p).val < k :=
      atV ▸ order.parent_before v atRoot
    by_cases better : depth rows[p.val].bottom < depth rows[v.val].bottom
    · rw [ite_eq_left better]
      let newRow : Row N := ⟨rows[v.val].bottom, some v⟩
      let newRows := rows.set p.val newRow
      change SweepOK order depth k newRows
      have here : newRows[p.val] = newRow := by simp [newRows]
      have away {a : Fin N} (h : a ≠ p) : newRows[a.val] = rows[a.val] := by
        simp [newRows, row_at_set, Ne.symm h]
      have notVP : v ≠ p := by
        intro eq
        have rEq := congrArg (fun t => (order.rank t).val) eq
        omega
      have nondecrease (a : Fin N) : depth rows[a.val].bottom ≤ depth newRows[a.val].bottom := by
        by_cases eq : a = p
        · subst a
          rw [here]
          exact Nat.le_of_lt better
        · rw [away eq]
          exact Nat.le_refl _
      constructor
      · intro a
        by_cases eq : a = p
        · subst a
          rw [here]
          exact (IsForestAncestor.step v .refl).trans (old.descends v)
        · rw [away eq]
          exact old.descends a
      · intro a
        by_cases eq : a = p
        · subst a
          rw [here]
          change v ≠ root ∧ parent v = p ∧ k ≤ (order.rank v).val ∧
            rows[v.val].bottom = newRows[v.val].bottom
          exact ⟨atRoot, rfl, Nat.le_of_eq atV.symm, (congrArg Row.bottom (away notVP)).symm⟩
        · rw [away eq]
          have info := old.chosen a
          cases h : rows[a.val].child with
          | none => simpa only [h] using info
          | some c =>
            rw [h] at info
            have cNe : c ≠ p := by
              intro eqc
              rw [eqc] at info
              have ran := info.2.2.1
              omega
            refine ⟨info.1, info.2.1, ?_, ?_⟩
            · have ran := info.2.2.1
              omega
            · rw [away cNe]
              exact info.2.2.2
      · intro a aNonroot done
        have aNe : a ≠ p := by
          intro eq
          rw [eq] at done
          omega
        rw [away aNe]
        by_cases eq : a = v
        · subst a
          change depth rows[v.val].bottom ≤ depth newRows[p.val].bottom
          rw [here]
          exact Nat.le_refl _
        · have ne : (order.rank a).val ≠ k := fun h => eq (unique a h)
          exact Nat.le_trans (old.covers a aNonroot (by omega)) (nondecrease _)
    · rw [ite_eq_right better]
      refine ⟨old.descends, oldChosen, ?_⟩
      intro a aNonroot done
      by_cases eq : a = v
      · subst a
        exact Nat.le_of_not_gt better
      · have ne : (order.rank a).val ≠ k := fun h => eq (unique a h)
        exact old.covers a aNonroot (by omega)

private theorem sweep_ok (order : Order root parent) (depth : Fin N → Nat) (left : Nat)
    (fit : left ≤ N) (rows : Rows N) (ok : SweepOK order depth left rows) :
    SweepOK order depth 0 (sweep order depth left fit rows) := by
  induction left generalizing rows with
  | zero => simpa only [sweep] using ok
  | succ k ih =>
    let j : Fin N := ⟨k, by omega⟩
    have rankEq : (order.rank (order.atRank j)).val = k :=
      congrArg Fin.val (order.rank_at j)
    rw [sweep]
    exact ih (by omega) _ (offer_step order depth rankEq ok)

theorem build_ok (order : Order root parent) (depth : Fin N → Nat) :
    SweepOK order depth 0 (build order depth) :=
  sweep_ok order depth N (Nat.le_refl _) (initial N) (initial_ok order depth)

theorem bottom_depth_monotone (tree : ValidDepthTree root parent depth)
    (order : Order root parent) {a w : Fin N} (hw : IsForestAncestor parent a w) :
    depth (build order depth)[w.val].bottom ≤ depth (build order depth)[a.val].bottom := by
  have ok := build_ok order depth
  induction hw with
  | refl => exact Nat.le_refl _
  | step v _ ih =>
    by_cases isRoot : v = root
    · subst v
      rwa [tree.parent_root] at ih
    · exact Nat.le_trans (ok.covers v isRoot (Nat.zero_le _)) ih

/-- The row's terminal is a deepest descendant, with no enumeration of
    the descendant set. A parent's chosen child leads to the same terminal. -/
theorem deepest (tree : ValidDepthTree root parent depth) (order : Order root parent)
    {a w : Fin N} (hw : IsForestAncestor parent a w) :
    depth w ≤ depth (build order depth)[a.val].bottom :=
  Nat.le_trans (tree.depth_le_of_isForestAncestor ((build_ok order depth).descends w))
    (bottom_depth_monotone tree order hw)

def height (order : Order root parent) (depth : Fin N → Nat) (v : Fin N) : Nat :=
  depth (build order depth)[v.val].bottom - depth v

theorem height_bounds (tree : ValidDepthTree root parent depth)
    (order : Order root parent) {a w : Fin N} (hw : IsForestAncestor parent a w) :
    depth w - depth a ≤ height order depth a :=
  Nat.sub_le_sub_right (deepest tree order hw) _

/-- The chosen edges form longest downward paths. Each chosen child
    reduces the remaining height by exactly one. -/
theorem chosen_height (tree : ValidDepthTree root parent depth) (order : Order root parent)
    (a : Fin N) :
    match (build order depth)[a.val].child with
    | none => height order depth a = 0
    | some c => c ≠ root ∧ parent c = a ∧ height order depth a = height order depth c + 1 := by
  have ok := build_ok order depth
  have h := ok.chosen a
  cases hChoice : (build order depth)[a.val].child with
  | none =>
    rw [hChoice] at h
    simp [height, h]
  | some c =>
    rw [hChoice] at h
    refine ⟨h.1, h.2.1, ?_⟩
    have down := tree.depth_step c h.1
    have reaches := tree.depth_le_of_isForestAncestor (ok.descends c)
    have eq := h.2.2.2
    unfold height
    rw [eq, ← h.2.1]
    omega

end PaperB.StaticLookup.LadderHeights
