module

public import PaperB.ForestHead
public import PaperB.OnlineForestCutoff

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.ForestCutoffRefinement

open ForestHead
open LabelledQuotient
open OnlineForestCutoff

def selectors {H : LabelledQuotient} (F : JumpForest)
    (label : Vertex H → Nat) (key : Nat → CutPair H) : Selectors H :=
  ⟨label, F.depthOf, F.ancestorAtDepth, F.decideAncestor, key⟩

private theorem exists_cut (p : Nat → Prop) (size : Nat) (base : p 0)
    (mono : ∀ a b, a ≤ b → b ≤ size → p b → p a) :
    ∃ cut, cut ≤ size ∧ ∀ d, d ≤ size → (p d ↔ d ≤ cut) := by
  classical
  induction size with
  | zero =>
    refine ⟨0, Nat.le_refl _, fun d h => ?_⟩
    have eq : d = 0 := by omega
    subst d
    simp [base]
  | succ size ih =>
    by_cases top : p (size + 1)
    · exact ⟨size + 1, Nat.le_refl _, fun d h => ⟨fun _ => h, fun _ => mono d _ h
        (Nat.le_refl _) top⟩⟩
    · obtain ⟨cut, cutFits, classifies⟩ := ih fun a b ab hb pass =>
        mono a b ab (by omega) pass
      refine ⟨cut, by omega, fun d hd => ?_⟩
      by_cases h : d ≤ size
      · exact classifies d h
      · have : d = size + 1 := by omega
        subst d
        exact ⟨fun pass => False.elim (top pass), fun bound => by omega⟩

private theorem depth_on_path {F : JumpForest} (valid : ValidJumpForest F)
    {a c : Nat} (fit : c < F.size) (anc : IsAncestor F a c) : F.depthOf a ≤ F.depthOf c := by
  obtain ⟨k, hk⟩ := anc
  rw [← hk, valid.depth_iterParent fit]
  exact Nat.sub_le _ _

private theorem coverage_at_depth {H : LabelledQuotient} {F : JumpForest}
    {label : Vertex H → Nat} {key : Nat → CutPair H} {view : Nat → List (CutPair H)}
    {rank : Vertex H → Nat} {m y u : Vertex H} {xs : List (Vertex H)}
    (valid : ValidJumpForest F) (ready : Ready (selectors F label key) view rank y m xs)
    (hm : label m < F.size) (hu : label u < F.size) (mem : u ∈ xs)
    (k : Nat) (hk : k < (sweepChain H rank m).length) :
    (IsAncestor F (F.ancestorAtDepth (label m) (k + 1)) (label u) ∨
        decide ((key (F.ancestorAtDepth (label m) (k + 1))).Mem u) = true) ↔
      H.Lost (sweepChain H rank m)[k] u := by
  have depthEq := ready.depth_eq
  change F.depthOf (label m) = (sweepChain H rank m).length at depthEq
  let a := F.ancestorAtDepth (label m) (k + 1)
  have af := (valid.ancestorAtDepth_spec hm (show k + 1 ≤ F.depthOf (label m) by omega)).1
  have keyEq : key a = (sweepChain H rank m)[k] := ready.key_at k hk
  have iffLoss := ready.raw_loss k hk u mem
  change ((sweepChain H rank m)[k].Mem u ∨ F.decideAncestor a (label u) = true) ↔
    H.Lost (sweepChain H rank m)[k] u at iffLoss
  change (IsAncestor F a (label u) ∨ decide ((key a).Mem u) = true) ↔
    H.Lost (sweepChain H rank m)[k] u
  rw [valid.decideAncestor_eq_true_iff af hu] at iffLoss
  rw [keyEq, decide_eq_true_eq, or_comm]
  exact iffLoss

/-- Nested pair losses give a prefix of covered depths for each listed
predecessor. This supplies the monotonicity for the local cutoff search. -/
theorem predecessor_prefix {H : LabelledQuotient} {F : JumpForest}
    {label : Vertex H → Nat} {key : Nat → CutPair H} {view : Nat → List (CutPair H)}
    {rank : Vertex H → Nat} {m y u : Vertex H} {xs : List (Vertex H)}
    (valid : ValidJumpForest F) (ready : Ready (selectors F label key) view rank y m xs)
    (hm : label m < F.size) (hu : label u < F.size) (mem : u ∈ xs) :
    ∃ cut, cut ≤ F.depthOf (label m) ∧
      ∀ a, IsAncestor F a (label m) →
        ((IsAncestor F a (label u) ∨ decide ((key a).Mem u) = true) ↔ F.depthOf a ≤ cut) := by
  let p := fun d =>
    let a := F.ancestorAtDepth (label m) d
    IsAncestor F a (label u) ∨ decide ((key a).Mem u) = true
  have base : p 0 := by
    change IsAncestor F (F.ancestorAtDepth (label m) 0) (label u) ∨ _
    rw [valid.ancestorAtDepth_zero hm]
    exact Or.inl (valid.zero_isAncestor hu)
  have depthEq := ready.depth_eq
  change F.depthOf (label m) = (sweepChain H rank m).length at depthEq
  have mono : ∀ a b, a ≤ b → b ≤ F.depthOf (label m) → p b → p a := by
    intro a b order bFit pass
    cases a with
    | zero => exact base
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        by_cases equal : a = b
        · subst b
          exact pass
        · have before : a < b := by omega
          have ha : a < (sweepChain H rank m).length := by omega
          have hb : b < (sweepChain H rank m).length := by omega
          have nested := (List.pairwise_iff_getElem.mp ready.nested) a b ha hb before
          exact (coverage_at_depth valid ready hm hu mem a ha).mpr
            (lost_of_nested_endpoints nested ((coverage_at_depth valid ready hm hu mem b hb).mp pass))
  obtain ⟨cut, fits, classifies⟩ := exists_cut p _ base mono
  refine ⟨cut, fits, fun a path => ?_⟩
  have bound := depth_on_path valid hm path
  have eq := (valid.ancestorAtDepth_unique hm bound).mp ⟨path, rfl⟩
  have h := classifies (F.depthOf a) bound
  change (IsAncestor F (F.ancestorAtDepth (label m) (F.depthOf a)) (label u) ∨
      decide ((key (F.ancestorAtDepth (label m) (F.depthOf a))).Mem u) = true) ↔
    F.depthOf a ≤ cut at h
  rw [← eq] at h
  exact h

def rowCut {H : LabelledQuotient} (F : JumpForest) (label : Vertex H → Nat)
    (key : Nat → CutPair H) (row : List (Vertex H)) (m : Vertex H) : Nat :=
  row.foldl (fun acc u =>
    min acc (predecessorCut F (label m) (label u) (fun a => decide ((key a).Mem u))).1)
    (F.depthOf (label m))

/-- Attribute both LCA alignment seeks and both cutoff climbs to each
listed predecessor. This is a move count, before the RAM instruction cost. -/
def rowMoves {H : LabelledQuotient} (F : JumpForest) (label : Vertex H → Nat)
    (key : Nat → CutPair H) (xs : List (Vertex H)) (m : Vertex H) : Nat :=
  (xs.map fun u =>
    let c := label m
    let z := label u
    let level := JumpForestCommonAncestor.sharedDepth F c z
    (F.traceMoves c level).length + (F.traceMoves z level).length +
      (predecessorCut F c z (fun a => decide ((key a).Mem u))).2).sum

private theorem sum_of_rows_le {α : Type} (cost : α → Nat) (xs : List α) (toll : Nat)
    (bounded : ∀ u, u ∈ xs → cost u ≤ toll) :
    (xs.map cost).sum ≤ xs.length * toll := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := bounded x (by simp)
    have rest := ih fun u mem => bounded u (List.mem_cons.mpr (Or.inr mem))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem rowMoves_le {H : LabelledQuotient} {F : JumpForest}
    {label : Vertex H → Nat} {key : Nat → CutPair H} {view : Nat → List (CutPair H)}
    {rank : Vertex H → Nat} {m y : Vertex H} {xs : List (Vertex H)}
    (valid : ValidJumpForest F)
    (ready : Ready (selectors F label key) view rank y m xs)
    (hm : label m < F.size) (labels : ∀ u, u ∈ xs → label u < F.size)
    {n L : Nat} (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ L) :
    rowMoves F label key xs m ≤ xs.length * (12 * L + 2) := by
  unfold rowMoves
  apply sum_of_rows_le
  intro u mem
  have fit := labels u mem
  obtain ⟨_, bound, classifies⟩ := predecessor_prefix valid ready hm fit mem
  exact (predecessorCut_spec valid hm fit bound _ classifies nodes power).2

/-- Replacing repeated midpoint scans by the per-predecessor minimum
preserves exactly the head cutoff used by the verified forest sweep. -/
theorem rowCut_eq_active {H : LabelledQuotient} {F : JumpForest}
    {label : Vertex H → Nat} {key : Nat → CutPair H} {view : Nat → List (CutPair H)}
    {rank : Vertex H → Nat} {m y : Vertex H} {xs : List (Vertex H)}
    (valid : ValidJumpForest F) (test : TestSpec y xs)
    (ready : Ready (selectors F label key) view rank y m xs)
    (hm : label m < F.size) (labels : ∀ u, u ∈ xs → label u < F.size)
    (pair : Option (CutPair H)) {n L : Nat} (nodes : F.numInserted ≤ n)
    (power : n + 2 ≤ 2 ^ L) :
    rowCut F label key xs m = (active (selectors F label key) xs m pair).search.cut := by
  let cutOf := fun u : Vertex H =>
    (predecessorCut F (label m) (label u) (fun a => decide ((key a).Mem u))).1
  let newCut := rowCut F label key xs m
  let oldCut := (active (selectors F label key) xs m pair).search.cut
  have depthEq := ready.depth_eq
  change F.depthOf (label m) = (sweepChain H rank m).length at depthEq
  have newBound : newCut ≤ (sweepChain H rank m).length := by
    rw [← depthEq]
    exact ((row_min_spec cutOf xs _ newCut).mp (Nat.le_refl _)).1
  obtain ⟨oldBound, oldClass⟩ := active_cut test ready pair
  have newClass (k : Nat) (hk : k < (sweepChain H rank m).length) :
      (∀ u, H.HasQuotientArc u y → H.Lost (sweepChain H rank m)[k] u) ↔
        k + 1 ≤ newCut := by
    have fits : k + 1 ≤ F.depthOf (label m) := by omega
    obtain ⟨_, path, depth⟩ := valid.ancestorAtDepth_spec hm fits
    have individual (u : Vertex H) (mem : u ∈ xs) :
        H.Lost (sweepChain H rank m)[k] u ↔ k + 1 ≤ cutOf u := by
      have hz := labels u mem
      obtain ⟨cut, bound, classifies⟩ := predecessor_prefix valid ready hm hz mem
      have actual := (predecessorCut_spec valid hm hz bound _ classifies nodes power).1
      change _ ↔ k + 1 ≤ (predecessorCut F (label m) (label u) _).1
      rw [actual, ← depth]
      exact (coverage_at_depth valid ready hm hz mem k hk).symm.trans (classifies _ path)
    change _ ↔ k + 1 ≤ xs.foldl (fun acc u => min acc (cutOf u)) (F.depthOf (label m))
    rw [row_min_spec]
    exact ⟨fun h => ⟨fits, fun u hu => (individual u hu).mp (h u ((test.cover u).mp hu))⟩,
      fun h u hu => (individual u ((test.cover u).mpr hu)).mpr (h.2 u ((test.cover u).mpr hu))⟩
  change newCut = oldCut
  apply Nat.le_antisymm
  · cases h : newCut with
    | zero => exact Nat.zero_le _
    | succ k =>
      have inChain : k < (sweepChain H rank m).length := by omega
      have pass := (newClass k inChain).mpr (by omega)
      exact h.symm ▸ (oldClass k inChain).mp pass
  · cases h : oldCut with
    | zero => exact Nat.zero_le _
    | succ k =>
      have inChain : k < (sweepChain H rank m).length := by
        change oldCut ≤ (sweepChain H rank m).length at oldBound
        omega
      have pass := (oldClass k inChain).mpr (show k + 1 ≤ oldCut by omega)
      exact h.symm ▸ (newClass k inChain).mp pass

end PaperB.ForestCutoffRefinement
