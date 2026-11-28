module

public import PaperB.StaticReconstructionPath
public import PaperB.WeightedUnionStep

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Reconstruction.UnionForest

open LabelledQuotient

variable {n : Nat} {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}

abbrev nodeCount (n : Nat) : Nat := 2 * n - 1

/-- Leaves occupy the upper suffix. Merge IDs decrease, so the final
parent array is in parent-first order. -/
def leafId (x : Fin n) : Fin (nodeCount n) :=
  ⟨n - 1 + x.val, by unfold nodeCount; omega⟩

def joinId (i : Fin (n - 1)) : Fin (nodeCount n) :=
  ⟨n - 1 - (i.val + 1), by unfold nodeCount; omega⟩

theorem leaf_injective : Function.Injective (leafId (n := n)) := by
  intro a b h
  have values := congrArg Fin.val h
  apply Fin.ext
  change n - 1 + a.val = n - 1 + b.val at values
  omega

private theorem join_injective : Function.Injective (joinId (n := n)) := by
  intro a b eq
  have values := congrArg Fin.val eq
  change n - 1 - (a.val + 1) = n - 1 - (b.val + 1) at values
  apply Fin.ext
  omega

/-- The sorted edge loop accumulates the number of parent reads made
by both finds in each union. -/
def sweep (parent : Fin n → Fin n) (O : Order root) : Nat → MergeState n (nodeCount n) × Nat
  | 0 => (MergeState.initial leafId root, 0)
  | k + 1 =>
    let prev := sweep parent O k
    if inside : k < n - 1 then
      let i : Fin (n - 1) := ⟨k, inside⟩
      let e := O.edge i
      let next := prev.1.merge e (parent e) e (joinId i)
      (next.1, prev.2 + next.2)
    else prev

@[simp] theorem sweep_step (O : Order root) (i : Fin (n - 1)) :
    sweep parent O (i.val + 1) =
      let prev := sweep parent O i.val
      let e := O.edge i
      let next := prev.1.merge e (parent e) e (joinId i)
      (next.1, prev.2 + next.2) := by
  rw [sweep]
  simp only [dite_eq_left i.isLt]

private theorem initial_component (x : Fin n) :
    (MergeState.initial (m := nodeCount n) leafId root).component x = x := by
  have walk : Walk (Forest.singleton n) x x 1 := .stop (by simp [Forest.singleton, Forest.parent])
  exact (((Forest.singleton n).find_walk (Forest.singleton_valid _) x).unique walk).1

/-- Unallocated cells are still self pointers. Among allocated
nodes the self pointers are exactly the current component roots. -/
structure Stage (O : Order root) (k : Nat) (s : MergeState n (nodeCount n)) : Prop where
  forest : s.forest.Valid
  components : ∀ x y, s.component x = s.component y ↔ Same parent O k x y
  roots : ∀ x y, s.top x = s.top y ↔ s.component x = s.component y
  allocated : ∀ x, n - 1 - k ≤ (s.top x).val
  openRoot : ∀ x, s.link (s.top x) = s.top x
  unused : ∀ u, u.val < n - 1 - k → s.link u = u
  liveRoot : ∀ u, n - 1 - k ≤ u.val → s.link u = u → ∃ x, s.top x = u
  earlier : ∀ u, s.link u = u ∨ (s.link u).val < u.val

private theorem initial_stage (T : ValidDepthTree root parent depth) (O : Order root) :
    Stage (parent := parent) O 0 (MergeState.initial leafId root) := by
  constructor
  · exact Forest.singleton_valid _
  · intro x y
    rw [initial_component, initial_component, Same.initial_iff T O]
  · intro x y
    rw [initial_component, initial_component, MergeState.initial_top, MergeState.initial_top]
    exact leaf_injective.eq_iff
  · intro x
    rw [MergeState.initial_top]
    change n - 1 - 0 ≤ n - 1 + x.val
    omega
  · intro _
    simp [MergeState.initial, MergeState.link]
  · intro _ _
    simp [MergeState.initial, MergeState.link]
  · intro u fit _
    have fitU : u.val < 2 * n - 1 := u.isLt
    let v : Fin n := ⟨u.val - (n - 1), by omega⟩
    refine ⟨v, ?_⟩
    rw [MergeState.initial_top]
    apply Fin.ext
    change n - 1 + (u.val - (n - 1)) = u.val
    omega
  · intro x
    exact Or.inl (by simp [MergeState.initial, MergeState.link])

theorem distinct_ends (T : ValidDepthTree root parent depth)
    {O : Order root} {s : MergeState n (nodeCount n)}
    (i : Fin (n - 1)) (old : Stage (parent := parent) O i.val s) :
    s.component (O.edge i) ≠ s.component (parent (O.edge i)) := by
  intro eq
  have cut := (old.components _ _).mp eq
  have anc := (cut (O.edge i) (O.nonroot i) (Nat.le_of_eq (O.atRank i).symm)).mp
    (IsForestAncestor.refl : IsForestAncestor parent (O.edge i) (O.edge i))
  have before := T.depth_le_of_isForestAncestor anc
  rw [T.depth_step (O.edge i) (O.nonroot i)] at before
  omega

private theorem fresh (i : Fin (n - 1)) {O : Order root} {s : MergeState n (nodeCount n)}
    (old : Stage (parent := parent) O i.val s) (x : Fin n) :
    (joinId i).val < (s.top x).val := by
  have floor := old.allocated x
  change n - 1 - (i.val + 1) < (s.top x).val
  omega

private theorem merge_stage (T : ValidDepthTree root parent depth) (O : Order root)
    (i : Fin (n - 1)) {s : MergeState n (nodeCount n)}
    (old : Stage (parent := parent) O i.val s) :
    let e := O.edge i
    let next := s.merge e (parent e) e (joinId i)
    Stage (parent := parent) O (i.val+1) next.1 ∧
      next.2 ≤ 2 * (n.log2 + 1) := by
  intro e next
  have ne := distinct_ends T i old
  obtain ⟨valid, work, tops, links, _⟩ := s.merge_spec old.forest e (parent e) e (joinId i) ne
  change next.1.forest.Valid at valid
  change next.2 ≤ _ at work
  change ∀ v, next.1.top v = _ at tops
  change ∀ v, next.1.link v = _ at links
  have hFresh (v : Fin n) : (joinId i).val < (s.top v).val := fresh i old v
  have diff (v : Fin n) : s.top v ≠ joinId i := by
    intro eq
    have val := congrArg Fin.val eq
    have lt := hFresh v
    omega
  have comp (x y : Fin n) := s.merge_components old.forest e (parent e) e (joinId i) ne x y
  have topComp (x y : Fin n) : next.1.top x = next.1.top y ↔ next.1.component x = next.1.component y := by
    rw [tops, tops]
    have h := comp x y
    dsimp only at h
    change next.1.component x = next.1.component y ↔ _ at h
    rw [h]
    simp only [← old.roots]
    exact merged_eq (diff x) (diff y)
  have newTop : next.1.top e = joinId i := by simp [tops]
  refine ⟨⟨valid, ?_, topComp, ?_, ?_, ?_, ?_, ?_⟩, work⟩
  · intro x y
    have h := comp x y
    dsimp only at h
    change next.1.component x = next.1.component y ↔ _ at h
    rw [h, old.components, old.components, old.components, old.components, old.components]
    exact (same_step T O i x y).symm
  · intro x
    rw [tops]
    split
    · exact Nat.le_refl _
    · have floor := old.allocated x
      omega
  · intro x
    rw [tops]
    by_cases moved : s.component x = s.component e ∨ s.component x = s.component (parent e)
    · rw [ite_eq_left moved, links, ite_eq_right]
      · apply old.unused
        change n - 1 - (i.val + 1) < n - 1 - i.val
        omega
      · exact fun h => h.elim (fun eq => diff e eq.symm) (fun eq => diff (parent e) eq.symm)
    · rw [ite_eq_right moved, links, ite_eq_right (fun h =>
        moved (h.imp ((old.roots _ _).mp) ((old.roots _ _).mp)))]
      exact old.openRoot x
  · intro v unused
    rw [links, ite_eq_right]
    · exact old.unused v (by omega)
    · intro h
      rcases h with eq | eq
      · rw [eq] at unused
        have floor := old.allocated e
        omega
      · rw [eq] at unused
        have floor := old.allocated (parent e)
        omega
  · intro v used openV
    by_cases new : v = joinId i
    · exact ⟨e, newTop.trans new.symm⟩
    · have usedBefore : n - 1 - i.val ≤ v.val := by
        have valNe : v.val ≠ n - 1 - (i.val + 1) := fun h => new (Fin.ext h)
        omega
      have distinct : v ≠ s.top e ∧ v ≠ s.top (parent e) := by
        rw [links] at openV
        constructor <;> intro eq
        · rw [ite_eq_left (Or.inl eq)] at openV
          exact new openV.symm
        · rw [ite_eq_left (Or.inr eq)] at openV
          exact new openV.symm
      have prevOpen : s.link v = v := by
        rw [links, ite_eq_right (fun h => h.elim distinct.1 distinct.2)] at openV
        exact openV
      obtain ⟨x, top⟩ := old.liveRoot v usedBefore prevOpen
      refine ⟨x, ?_⟩
      rw [tops, ite_eq_right]
      · exact top
      · intro h
        rcases h with h | h
        · exact distinct.1 (top.symm.trans ((old.roots _ _).mpr h))
        · exact distinct.2 (top.symm.trans ((old.roots _ _).mpr h))
  · intro v
    rw [links]
    split
    · rename_i h
      exact Or.inr (h.elim (fun eq => eq ▸ hFresh e) (fun eq => eq ▸ hFresh (parent e)))
    · exact old.earlier v

/-- The executable sweep stays within the read budget on every prefix. -/
theorem sweep_valid (T : ValidDepthTree root parent depth) (O : Order root)
    (k : Nat) (fit : k ≤ n - 1) :
    Stage (parent := parent) O k (sweep parent O k).1 ∧
      (sweep parent O k).2 ≤ 2 * (n.log2 + 1) * k := by
  induction k with
  | zero => exact ⟨initial_stage T O, by simp [sweep]⟩
  | succ k ih =>
    let i : Fin (n - 1) := ⟨k, by omega⟩
    obtain ⟨old, oldCost⟩ := ih (by omega)
    obtain ⟨new, cost⟩ := merge_stage T O i old
    change Stage O (i.val + 1) (sweep parent O (i.val + 1)).1 ∧ _
    rw [sweep_step]
    refine ⟨new, ?_⟩
    change (sweep parent O k).2 + _ ≤ _
    rw [Nat.mul_succ]
    exact Nat.add_le_add oldCost cost

private theorem sweep_update (T : ValidDepthTree root parent depth) (O : Order root)
    (i : Fin (n - 1)) :
    let a := (sweep parent O i.val).1
    let b := (sweep parent O (i.val + 1)).1
    let e := O.edge i
    (∀ x, b.top x =
      if a.component x = a.component e ∨ a.component x = a.component (parent e)
      then joinId i else a.top x) ∧
    (∀ v, b.link v = if v = a.top e ∨ v = a.top (parent e) then joinId i else a.link v) ∧
    (∀ v, b.label v = if v = joinId i then e else a.label v) := by
  have ready := (sweep_valid T O i.val (Nat.le_of_lt i.isLt)).1
  have result := (sweep parent O i.val).1.merge_spec ready.forest (O.edge i)
    (parent (O.edge i)) (O.edge i) (joinId i) (distinct_ends T i ready)
  dsimp only
  rw [sweep_step]
  exact result.2.2

/-- The sorted sweep's final arrays. -/
def final (parent : Fin n → Fin n) (O : Order root) : MergeState n (nodeCount n) :=
  (sweep parent O (n - 1)).1

private theorem preserve_link (T : ValidDepthTree root parent depth) (O : Order root)
    (k extra : Nat) (fit : k + extra ≤ n - 1) (v : Fin (nodeCount n))
    (linked : (sweep parent O k).1.link v ≠ v) :
    (sweep parent O (k + extra)).1.link v = (sweep parent O k).1.link v := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    let i : Fin (n - 1) := ⟨k + extra, by omega⟩
    let a := (sweep parent O i.val).1
    have invariant := (sweep_valid T O i.val (Nat.le_of_lt i.isLt)).1
    have kept : a.link v = (sweep parent O k).1.link v := ih (by omega)
    have notTop (x : Fin n) : v ≠ a.top x := by
      intro eq
      have stable := invariant.openRoot x
      rw [← eq, kept] at stable
      exact linked stable
    change (sweep parent O (i.val+1)).1.link v = _
    rw [(sweep_update T O i).2.1 v,
      ite_eq_right (fun h => h.elim (notTop _) (notTop _)), kept]

private theorem label_at_step (T : ValidDepthTree root parent depth) (O : Order root)
    (i : Fin (n - 1)) (extra : Nat) (fit : i.val + 1 + extra ≤ n - 1) :
    (sweep parent O (i.val + 1 + extra)).1.label (joinId i) = O.edge i := by
  induction extra with
  | zero =>
    change (sweep parent O (i.val + 1)).1.label (joinId i) = O.edge i
    rw [(sweep_update T O i).2.2, ite_eq_left rfl]
  | succ extra ih =>
    let j : Fin (n - 1) := ⟨i.val + 1 + extra, by omega⟩
    have distinct : joinId i ≠ joinId j := by
      intro eq
      have ij : i = j := join_injective eq
      have v := congrArg Fin.val ij
      change i.val = i.val + 1 + extra at v
      omega
    change (sweep parent O (j.val + 1)).1.label (joinId i) = O.edge i
    rw [(sweep_update T O j).2.2, ite_eq_right distinct]
    exact ih (by omega)

private theorem final_link_step (T : ValidDepthTree root parent depth) (O : Order root)
    (i : Fin (n - 1)) (v : Fin (nodeCount n))
    (atTop : v = (sweep parent O i.val).1.top (O.edge i) ∨
      v = (sweep parent O i.val).1.top (parent (O.edge i))) :
    (final parent O).link v = joinId i := by
  have changed : (sweep parent O (i.val + 1)).1.link v = joinId i := by
    rw [(sweep_update T O i).2.1, ite_eq_left atTop]
  have inv := (sweep_valid T O i.val (Nat.le_of_lt i.isLt)).1
  have differs : joinId i ≠ v := by
    intro same
    have eq := congrArg Fin.val same
    have before : (joinId i).val < v.val :=
      atTop.elim (fun h => h ▸ fresh i inv (O.edge i)) (fun h => h ▸ fresh i inv (parent (O.edge i)))
    omega
  have kept := preserve_link T O (i.val + 1) (n - 1 - (i.val + 1))
    (by omega) v (by rw [changed]; exact differs)
  have endEq : i.val + 1 + (n - 1 - (i.val + 1)) = n - 1 := by omega
  rwa [endEq, changed] at kept

/-- The executable sweep discharges the reconstruction lookup's
entire merge-history premise. -/
def replay (T : ValidDepthTree root parent depth) (O : Order root) :
    Replay parent O (final parent O).link where
  leaf := leafId
  join := joinId
  top k x := (sweep parent O k).1.top x
  leaf_injective := leaf_injective
  initial := MergeState.initial_top leafId root
  fresh i x := by
    intro eq
    have v := congrArg Fin.val eq
    have smaller := fresh i (sweep_valid T O i.val (Nat.le_of_lt i.isLt)).1 x
    omega
  update i x := by
    have h := (sweep_update T O i).1 x
    have ready := (sweep_valid T O i.val (Nat.le_of_lt i.isLt)).1
    simp only [← ready.roots] at h
    exact h
  link_left i := final_link_step T O i _ (Or.inl rfl)
  link_right i := final_link_step T O i _ (Or.inr rfl)

/-- Each original edge ID remains stored at the node it created. -/
def labels (T : ValidDepthTree root parent depth) (O : Order root) :
    Labels (replay T O) where
  read := (final parent O).label
  atJoin i := by
    change (sweep parent O (n - 1)).1.label (joinId i) = O.edge i
    have h := label_at_step T O i (n - 1 - (i.val + 1)) (by omega)
    have endEq : i.val + 1 + (n - 1 - (i.val + 1)) = n - 1 := by omega
    rwa [endEq] at h

def rootId (r : Fin n) : Fin (nodeCount n) :=
  ⟨0, by have := r.isLt; unfold nodeCount; omega⟩

private theorem final_at_root (T : ValidDepthTree root parent depth) (O : Order root)
    (x : Fin n) : (final parent O).top x = rootId root := by
  by_cases one : n - 1 = 0
  · have fit : ((final parent O).top x).val < 2 * n - 1 := ((final parent O).top x).isLt
    apply Fin.ext
    change ((final parent O).top x).val = 0
    omega
  · let i : Fin (n-1) := ⟨n - 1 - 1, by omega⟩
    let e := O.edge i
    have endEq : i.val + 1 = n - 1 := by change n - 1 - 1 + 1 = _; omega
    have new := (sweep_update T O i).1 e
    have topE : (final parent O).top e = joinId i := by
      rw [ite_eq_left (Or.inl rfl), endEq] at new
      exact new
    have done := (sweep_valid T O (n-1) (Nat.le_refl _)).1
    have equal := (done.roots x e).mpr ((done.components x e).mpr (Same.all O x e))
    change (final parent O).top x = (final parent O).top e at equal
    rw [equal, topE]
    apply Fin.ext
    change n - 1 - (i.val + 1) = 0
    omega

theorem final_root (T : ValidDepthTree root parent depth) (O : Order root) :
    (final parent O).link (rootId root) = rootId root := by
  rw [← final_at_root T O root]
  exact (sweep_valid T O _ (Nat.le_refl _)).1.openRoot root

theorem final_parent_earlier (T : ValidDepthTree root parent depth) (O : Order root)
    (v : Fin (nodeCount n)) (real : v ≠ rootId root) :
    ((final parent O).link v).val < v.val := by
  have done := (sweep_valid T O _ (Nat.le_refl _)).1
  rcases done.earlier v with fixed | earlier
  · obtain ⟨w, h⟩ := done.liveRoot v (by omega) fixed
    change (final parent O).top w = v at h
    exact False.elim (real (h.symm.trans (final_at_root T O w)))
  · exact earlier

/-- The parent-first numbering also furnishes the ordinary depth
function required by the static LCA construction. -/
def finalDepth (T : ValidDepthTree root parent depth) (O : Order root)
    (v : Fin (nodeCount n)) : Nat :=
  if real : v = rootId root then 0
  else finalDepth T O ((final parent O).link v) + 1
termination_by v.val
decreasing_by exact final_parent_earlier T O v real

theorem final_tree (T : ValidDepthTree root parent depth) (O : Order root) :
    ValidDepthTree (rootId root) (final parent O).link (finalDepth T O) := by
  refine ⟨final_root T O, ?_, ?_⟩
  · rw [finalDepth, dite_eq_left rfl]
  · intro v real
    conv => lhs; rw [finalDepth, dite_eq_right real]

end PaperB.StaticLookup.Reconstruction.UnionForest
