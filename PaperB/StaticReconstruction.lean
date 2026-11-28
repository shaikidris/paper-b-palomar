module

public import PaperB.StaticForestPair

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Reconstruction

open LabelledQuotient

/-- A tree edge is identified by its nonroot child. A processing order
gives each of these edges one distinct position. -/
structure Order {n : Nat} (root : Fin n) where
  rank : Fin n → Nat
  edge : Fin (n - 1) → Fin n
  nonroot : ∀ k, edge k ≠ root
  atRank : ∀ k, rank (edge k) = k.val
  ranksFit : ∀ e, e ≠ root → rank e < n - 1
  unique : ∀ {e f}, e ≠ root → f ≠ root → rank e = rank f → e = f

variable {n : Nat} {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}

local notation "Anc" => IsForestAncestor parent

/-- Removing the edge entering `e` separates the subtree of `e`
from its complement. -/
def Separates (parent : Fin n → Fin n) (e x y : Fin n) : Prop :=
  ¬ (IsForestAncestor parent e x ↔ IsForestAncestor parent e y)

/-- Two vertices agree on every edge cut whose edge is still unprocessed. -/
def Same (parent : Fin n → Fin n) (O : Order root) (k : Nat) (x y : Fin n) : Prop :=
  ∀ e, e ≠ root → k ≤ O.rank e →
    (IsForestAncestor parent e x ↔ IsForestAncestor parent e y)

namespace Same

theorem refl (O : Order root) (k : Nat) (x : Fin n) : Same parent O k x x :=
  fun _ _ _ => Iff.rfl

theorem symm {O : Order root} {k : Nat} {x y : Fin n} (h : Same parent O k x y) :
    Same parent O k y x :=
  fun e real later => (h e real later).symm

theorem trans {O : Order root} {k : Nat} {x y z : Fin n}
    (h₁ : Same parent O k x y) (h₂ : Same parent O k y z) : Same parent O k x z :=
  fun e real later => (h₁ e real later).trans (h₂ e real later)

theorem mono {O : Order root} {k l : Nat} {x y : Fin n}
    (steps : k ≤ l) (h : Same parent O k x y) : Same parent O l x y :=
  fun e real later => h e real (Nat.le_trans steps later)

theorem initial_iff (T : ValidDepthTree root parent depth) (O : Order root)
    (x y : Fin n) : Same parent O 0 x y ↔ x = y := by
  constructor
  · intro h
    by_cases xRoot : x = root
    · by_cases yRoot : y = root
      · exact xRoot.trans yRoot.symm
      · have ayx := (h y yRoot (Nat.zero_le _)).mpr .refl
        have yDepth := T.depth_le_of_isForestAncestor ayx
        rw [xRoot, T.depth_root] at yDepth
        exact xRoot.trans (T.eq_root_of_depth_zero (by omega)).symm
    · have axy := (h x xRoot (Nat.zero_le _)).mp .refl
      by_cases yRoot : y = root
      · have xDepth := T.depth_le_of_isForestAncestor axy
        rw [yRoot, T.depth_root] at xDepth
        exact (T.eq_root_of_depth_zero (by omega)).trans yRoot.symm
      · have ayx := (h y yRoot (Nat.zero_le _)).mpr .refl
        exact T.eq_of_isForestAncestor_le_depth axy (T.depth_le_of_isForestAncestor ayx)
  · rintro rfl
    exact refl O 0 x

theorem all (O : Order root) (x y : Fin n) : Same parent O (n - 1) x y :=
  fun e real ge => False.elim (Nat.not_lt_of_ge ge (O.ranksFit e real))

end Same

private theorem ancestor_neighbor {q e : Fin n} (neq : q ≠ e) :
    Anc q e ↔ Anc q (parent e) := by
  constructor
  · intro h
    cases h with
    | refl => exact False.elim (neq rfl)
    | step _ h => exact h
  · exact fun h => .step e h

private theorem not_ancestor_own_parent (T : ValidDepthTree root parent depth)
    {e : Fin n} (real : e ≠ root) : ¬ Anc e (parent e) := by
  intro h
  have ordered := T.depth_le_of_isForestAncestor h
  rw [T.depth_step e real] at ordered
  omega

private theorem agree_with_boundary (T : ValidDepthTree root parent depth)
    {e x y q : Fin n} (inside : Anc e x) (outside : ¬ Anc e y)
    (agrees : Anc q x ↔ Anc q y) : Anc q x ↔ Anc q e := by
  constructor
  · intro qx
    by_cases deeper : depth q ≤ depth e
    · exact ancestor_of_common_depth_le T qx inside deeper
    · have eq := ancestor_of_common_depth_le T inside qx (by omega)
      exact False.elim (outside (eq.trans (agrees.mp qx)))
  · exact fun qe => qe.trans inside

/-- When `e` is the next unprocessed edge, its two ends represent
different classes. Deleting only this edge's test merges exactly those
classes, including vertices reached earlier from either end. -/
theorem same_step (T : ValidDepthTree root parent depth) (O : Order root)
    (i : Fin (n - 1)) (x y : Fin n) :
    let e := O.edge i
    Same parent O (i.val + 1) x y ↔
      Same parent O i.val x y ∨
      (Same parent O i.val x e ∧ Same parent O i.val y (parent e)) ∨
      (Same parent O i.val x (parent e) ∧ Same parent O i.val y e) := by
  intro e
  have eReal : e ≠ root := O.nonroot i
  have eRank : O.rank e = i.val := O.atRank i
  have later {q : Fin n} (real : q ≠ root) (ne : q ≠ e)
      (ge : i.val ≤ O.rank q) : i.val + 1 ≤ O.rank q := by
    by_cases eq : O.rank q = i.val
    · exact False.elim (ne (O.unique real eReal (eq.trans eRank.symm)))
    · omega
  have sideP := not_ancestor_own_parent T eReal
  have u : Same parent O (i.val + 1) e (parent e) := by
    intro q qReal qRank
    have ne : q ≠ e := by intro h; rw [h, eRank] at qRank; omega
    exact ancestor_neighbor ne
  have across (a b : Fin n) (agrees : Same parent O (i.val + 1) a b)
      (inside : Anc e a) (outside : ¬ Anc e b) :
      Same parent O i.val a e ∧ Same parent O i.val b (parent e) := by
    constructor
    · intro q qReal qRank
      by_cases same : q = e
      · subst q
        exact ⟨fun _ => .refl, fun _ => inside⟩
      · exact agree_with_boundary T inside outside (agrees q qReal (later qReal same qRank))
    · intro q qReal qRank
      by_cases same : q = e
      · subst q
        exact ⟨fun h => (outside h).elim, fun h => (sideP h).elim⟩
      · have eqSide := agrees q qReal (later qReal same qRank)
        exact eqSide.symm.trans
          ((agree_with_boundary T inside outside eqSide).trans (ancestor_neighbor same))
  constructor
  · intro h
    by_cases ax : Anc e x <;> by_cases ay : Anc e y
    · left
      intro q real rank
      by_cases eq : q = e
      · subst q; exact ⟨fun _ => ay, fun _ => ax⟩
      · exact h q real (later real eq rank)
    · exact Or.inr (Or.inl (across x y h ax ay))
    · exact Or.inr (Or.inr ⟨(across y x h.symm ay ax).2, (across y x h.symm ay ax).1⟩)
    · left
      intro q real rank
      by_cases eq : q = e
      · subst q; exact ⟨fun hx => (ax hx).elim, fun hy => (ay hy).elim⟩
      · exact h q real (later real eq rank)
  · rintro (h | ⟨a, b⟩ | ⟨a, b⟩)
    · exact h.mono (by omega)
    · exact (a.mono (by omega)).trans (u.trans (b.symm.mono (by omega)))
    · exact (a.mono (by omega)).trans (u.symm.trans (b.symm.mono (by omega)))

/-- Distinct vertices first join exactly when the last edge separating
them is processed. The witness includes its original child ID. -/
theorem first_join (T : ValidDepthTree root parent depth) (O : Order root)
    {x y : Fin n} (neq : x ≠ y) :
    ∃ i : Fin (n - 1), ¬ Same parent O i.val x y ∧
      Same parent O (i.val + 1) x y ∧ Separates parent (O.edge i) x y ∧
      ∀ e, e ≠ root → Separates parent e x y → O.rank e ≤ i.val := by
  classical
  have start : ¬ Same parent O 0 x y := fun h => neq ((Same.initial_iff T O x y).mp h)
  have find : ∀ b : Nat, b ≤ n - 1 → Same parent O b x y →
      ∃ i < b, ¬ Same parent O i x y ∧ Same parent O (i+1) x y := by
    intro b
    induction b with
    | zero => intro _ h; exact False.elim (start h)
    | succ b ih =>
      intro fit h
      by_cases prev : Same parent O b x y
      · obtain ⟨i, before, no, yes⟩ := ih (by omega) prev
        exact ⟨i, by omega, no, yes⟩
      · exact ⟨b, by omega, prev, h⟩
  obtain ⟨k, lt, no, yes⟩ := find (n - 1) (Nat.le_refl _) (Same.all O x y)
  let i : Fin (n - 1) := ⟨k, lt⟩
  refine ⟨i, no, yes, ?_, ?_⟩
  · intro agree
    apply no
    intro e real hRank
    by_cases le : i.val + 1 ≤ O.rank e
    · exact yes e real le
    · change k ≤ O.rank e at hRank
      change ¬ (k + 1 ≤ O.rank e) at le
      have h := O.atRank i
      change O.rank (O.edge i) = k at h
      have eq : e = O.edge i := O.unique real (O.nonroot i) (by omega)
      rw [eq]
      exact agree
  · intro e real sep
    by_cases later : i.val + 1 ≤ O.rank e
    · exact False.elim (sep (yes e real later))
    · omega

/-- Readback of the union sweep. `top` is the reconstruction root
carried by a component's representative. Only that root is replaced
during a union. The two parent writes remain in the final tree. -/
structure Replay {n m : Nat} {root : Fin n} (parent : Fin n → Fin n)
    (O : Order root) (links : Fin m → Fin m) where
  leaf : Fin n → Fin m
  join : Fin (n - 1) → Fin m
  top : Nat → Fin n → Fin m
  leaf_injective : Function.Injective leaf
  initial : ∀ x, top 0 x = leaf x
  fresh : ∀ i x, top i.val x ≠ join i
  update : ∀ i x,
    top (i.val + 1) x =
      if top i.val x = top i.val (O.edge i) ∨ top i.val x = top i.val (parent (O.edge i))
      then join i else top i.val x
  link_left : ∀ i, links (top i.val (O.edge i)) = join i
  link_right : ∀ i, links (top i.val (parent (O.edge i))) = join i

theorem merged_eq {m : Nat} {l r new x y : Fin m}
    (xOld : x ≠ new) (yOld : y ≠ new) :
    (if x = l ∨ x = r then new else x) = (if y = l ∨ y = r then new else y) ↔
      x = y ∨ (x = l ∧ y = r) ∨ (x = r ∧ y = l) := by
  by_cases hx : x = l ∨ x = r <;> by_cases hy : y = l ∨ y = r
  · rw [ite_eq_left hx, ite_eq_left hy]
    constructor
    · intro _
      rcases hx with h | h <;> rcases hy with g | g
      · exact Or.inl (h.trans g.symm)
      · exact Or.inr (Or.inl ⟨h, g⟩)
      · exact Or.inr (Or.inr ⟨h, g⟩)
      · exact Or.inl (h.trans g.symm)
    · intro _; rfl
  · rw [ite_eq_left hx, ite_eq_right hy]
    refine ⟨fun e => False.elim (yOld e.symm), ?_⟩
    rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
    · exact False.elim (hy (h ▸ hx))
    · exact False.elim (hy (Or.inr h))
    · exact False.elim (hy (Or.inl h))
  · rw [ite_eq_right hx, ite_eq_left hy]
    refine ⟨fun e => False.elim (xOld e), ?_⟩
    rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · exact False.elim (hx (h.symm ▸ hy))
    · exact False.elim (hx (Or.inl h))
    · exact False.elim (hx (Or.inr h))
  · rw [ite_eq_right hx, ite_eq_right hy]
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact False.elim (hx (Or.inl h))
    · exact False.elim (hx (Or.inr h))

namespace Replay

variable {m : Nat} {O : Order root} {links : Fin m → Fin m}
variable (R : Replay parent O links)

theorem same_top_iff (T : ValidDepthTree root parent depth) (k : Nat) (fit : k ≤ n - 1)
    (x y : Fin n) : R.top k x = R.top k y ↔ Same parent O k x y := by
  induction k generalizing x y with
  | zero =>
    rw [R.initial, R.initial, Same.initial_iff T]
    exact R.leaf_injective.eq_iff
  | succ k ih =>
    let i : Fin (n - 1) := ⟨k, by omega⟩
    have bound : k ≤ n - 1 := by omega
    change R.top (i.val + 1) x = R.top (i.val + 1) y ↔ _
    rw [R.update, R.update, merged_eq (R.fresh i x) (R.fresh i y)]
    have step := same_step T O i x y
    dsimp only at step
    rw [step]
    exact or_congr (ih bound _ _) (or_congr (and_congr (ih bound _ _) (ih bound _ _))
      (and_congr (ih bound _ _) (ih bound _ _)))

theorem top_ancestor (k : Nat) (fit : k ≤ n - 1) (x : Fin n) :
    IsForestAncestor links (R.top k x) (R.leaf x) := by
  induction k with
  | zero => rw [R.initial]; exact .refl
  | succ k ih =>
    let i : Fin (n - 1) := ⟨k, by omega⟩
    have earlier := ih (by omega)
    change IsForestAncestor links (R.top (i.val + 1) x) (R.leaf x)
    rw [R.update]
    split
    · rename_i h
      have edge : links (R.top i.val x) = R.join i := by
        rcases h with same | same
        · rw [same, R.link_left]
        · rw [same, R.link_right]
      have anc : IsForestAncestor links (R.join i) (R.top i.val x) :=
        .step _ (by rw [edge]; exact .refl)
      exact anc.trans earlier
    · exact earlier

variable {r' : Fin m} {d' : Fin m → Nat}

private theorem lca_of_children (T' : ValidDepthTree r' links d')
    {a b u v w z : Fin m}
    (left : IsForestAncestor links z a) (right : IsForestAncestor links z b)
    (lowest : ∀ c, IsForestAncestor links c a → IsForestAncestor links c b →
      IsForestAncestor links c z)
    (aPath : IsForestAncestor links u a) (bPath : IsForestAncestor links v b)
    (upU : links u = w) (upV : links v = w) (neq : u ≠ v)
    (freshU : u ≠ w) (freshV : v ≠ w) : z = w := by
  have wrU : IsForestAncestor links w u := .step _ (by rw [upU]; exact .refl)
  have wrV : IsForestAncestor links w v := .step _ (by rw [upV]; exact .refl)
  have uReal : u ≠ r' := by
    intro eq
    have p := upU
    rw [eq, T'.parent_root] at p
    exact freshU (eq.trans p)
  have vReal : v ≠ r' := by
    intro eq
    have p := upV
    rw [eq, T'.parent_root] at p
    exact freshV (eq.trans p)
  have dU : d' u = d' w + 1 := (T'.depth_step u uReal).trans (by rw [upU])
  have dV : d' v = d' w + 1 := (T'.depth_step v vReal).trans (by rw [upV])
  have common := lowest w (wrU.trans aPath) (wrV.trans bPath)
  have depthLE := T'.depth_le_of_isForestAncestor common
  by_cases eq : z = w
  · exact eq
  · have strict : d' w < d' (z) := by
      by_cases same : d' (z) ≤ d' w
      · exact False.elim (eq (T'.eq_of_isForestAncestor_le_depth common same).symm)
      · omega
    have left := ancestor_of_common_depth_le T' aPath left (by omega)
    have right := ancestor_of_common_depth_le T' bPath right (by omega)
    exact False.elim (neq (T'.eq_of_ancestors_same_depth left right (dU.trans dV.symm)))

/-- The LCA points to the merge step that first connected the two
leaves. Its label is the last separating edge in the processing order. -/
theorem lca_last_edge_at (T : ValidDepthTree root parent depth)
    (T' : ValidDepthTree r' links d') {x y : Fin n} (neq : x ≠ y)
    {z : Fin m} (left : IsForestAncestor links z (R.leaf x))
    (right : IsForestAncestor links z (R.leaf y))
    (lowest : ∀ c, IsForestAncestor links c (R.leaf x) →
      IsForestAncestor links c (R.leaf y) → IsForestAncestor links c z) :
    ∃ i : Fin (n - 1), z = R.join i ∧
      Separates parent (O.edge i) x y ∧
      ∀ e, e ≠ root → Separates parent e x y → O.rank e ≤ i.val := by
  obtain ⟨i, no, yes, sep, last⟩ := first_join T O neq
  have bound : i.val ≤ n - 1 := Nat.le_of_lt i.isLt
  have distinct : R.top i.val x ≠ R.top i.val y :=
    fun eq => no ((R.same_top_iff T _ bound _ _).mp eq)
  have parents : links (R.top i.val x) = R.join i ∧ links (R.top i.val y) = R.join i := by
    rcases (same_step T O i x y).mp yes with h | ⟨a, b⟩ | ⟨a, b⟩
    · exact False.elim (no h)
    · rw [(R.same_top_iff T _ bound _ _).mpr a, (R.same_top_iff T _ bound _ _).mpr b]
      exact ⟨R.link_left i, R.link_right i⟩
    · rw [(R.same_top_iff T _ bound _ _).mpr a, (R.same_top_iff T _ bound _ _).mpr b]
      exact ⟨R.link_right i, R.link_left i⟩
  exact ⟨i, lca_of_children T' left right lowest (R.top_ancestor _ bound x) (R.top_ancestor _ bound y)
    parents.1 parents.2 distinct (R.fresh i x) (R.fresh i y), sep, last⟩

theorem lca_last_edge (T : ValidDepthTree root parent depth)
    (T' : ValidDepthTree r' links d') (Q : TreeLookups links d')
    {x y : Fin n} (neq : x ≠ y) :
    ∃ i : Fin (n - 1), Q.lca (R.leaf x) (R.leaf y) = R.join i ∧
      Separates parent (O.edge i) x y ∧
      ∀ e, e ≠ root → Separates parent e x y → O.rank e ≤ i.val :=
  R.lca_last_edge_at T T' neq (Q.lca_left _ _) (Q.lca_right _ _)
    (fun _ => Q.lca_lowest)

/-- A decreasing schedule makes the LCA's edge a minimum. For a
maximum, call this theorem with the order-dual weight. Equal weights
may appear in any order, including the deterministic edge-ID order. -/
theorem lca_min_edge (T : ValidDepthTree root parent depth)
    (T' : ValidDepthTree r' links d') (Q : TreeLookups links d')
    (weight : Fin n → Nat)
    (decreasing : ∀ {e f}, e ≠ root → f ≠ root → O.rank e ≤ O.rank f → weight f ≤ weight e)
    {x y : Fin n} (neq : x ≠ y) :
    ∃ i : Fin (n - 1), Q.lca (R.leaf x) (R.leaf y) = R.join i ∧
      Separates parent (O.edge i) x y ∧
      ∀ e, e ≠ root → Separates parent e x y → weight (O.edge i) ≤ weight e := by
  obtain ⟨i, answer, sep, last⟩ := R.lca_last_edge T T' Q neq
  refine ⟨i, answer, sep, fun e real separates => decreasing real (O.nonroot i) ?_⟩
  rw [O.atRank i]
  exact last e real separates

theorem lca_max_edge (T : ValidDepthTree root parent depth)
    (T' : ValidDepthTree r' links d') (Q : TreeLookups links d')
    (weight : Fin n → Nat)
    (increasing : ∀ {e f}, e ≠ root → f ≠ root → O.rank e ≤ O.rank f → weight e ≤ weight f)
    {x y : Fin n} (neq : x ≠ y) :
    ∃ i : Fin (n - 1), Q.lca (R.leaf x) (R.leaf y) = R.join i ∧
      Separates parent (O.edge i) x y ∧
      ∀ e, e ≠ root → Separates parent e x y → weight e ≤ weight (O.edge i) := by
  obtain ⟨i, answer, sep, last⟩ := R.lca_last_edge T T' Q neq
  refine ⟨i, answer, sep, fun e real separates => increasing real (O.nonroot i) ?_⟩
  rw [O.atRank i]
  exact last e real separates

end Replay

end PaperB.StaticLookup.Reconstruction
