module

public import PaperB.StaticEulerLCA
public import PaperB.ForestLayoutRefine

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

/-! Read an Euler tour from the ordered DFS command sequence already used
by the forest constructor. An entry emits its vertex. A return emits its
parent. The final root return is omitted. -/

namespace PaperB.StaticLookup

open LabelledQuotient
open ForestLayout (Command bucketChildLists dfsTrace)

def treeEvents {N : Nat} (root : Fin N) (parent : Fin N → Fin N)
    (depth : Fin N → Nat) (v : Fin N) : List (Command N) :=
  dfsTrace (bucketChildLists root parent) (dfsSubtree root parent depth) v

/-- The verified preorder uses the same ordered child buckets as the DFS worker. -/
theorem treeNodes_eq_orderedChildren {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) :
    ∀ v, dfsSubtree root parent depth v =
      v :: ((bucketChildLists root parent).get v).flatMap (dfsSubtree root parent depth) := by
  intro v
  rw [ForestLayout.bucketChildLists_get, dfsSubtree_unfold tree v]
  apply congrArg (List.cons v)
  generalize bucketChildren root parent v = children
  induction children with
  | nil => rfl
  | cons c cs ih =>
    exact congrArg (fun rest => dfsSubtree root parent depth c ++ rest) ih

theorem treeEvents_unfold {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) (v : Fin N) :
    treeEvents root parent depth v =
      .enter v :: ((bucketChildren root parent v).flatMap (treeEvents root parent depth) ++ [.exit v]) := by
  unfold treeEvents
  rw [ForestLayout.dfsTrace_unfold _ _ (treeNodes_eq_orderedChildren tree), ForestLayout.bucketChildLists_get]

theorem treeEvents_exact {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) (v : Fin N) :
    (treeEvents root parent depth v).length = 2 * (dfsSubtree root parent depth v).length ∧
      (∀ c, c ∈ treeEvents root parent depth v ↔ IsForestAncestor parent v c.vertex) ∧
      (treeEvents root parent depth v).Pairwise (· ≠ ·) := by
  obtain ⟨size, member, unique⟩ := ForestLayout.dfsTrace_properties _ _
    (treeNodes_eq_orderedChildren tree) v (nodup_dfsSubtree tree v)
  exact ⟨size, fun c => (member c).trans (mem_dfsSubtree_iff tree v c.vertex), unique⟩

/-- Exact command sequence consumed by the existing prepared-CSR traversal. -/
theorem treeEvents_commandLog {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) :
    ForestLayout.commandLog (bucketChildLists root parent) (2 * N) (ForestLayout.initial root) =
      treeEvents root parent depth root :=
  (ForestLayout.layout_bucket_correct _ root parent depth tree
    (ForestLayout.bucketChildLists_get root parent)).1

/-- An exit visits the parent again. -/
def eventVisit {N : Nat} (parent : Fin N → Fin N) : Command N → Fin N
  | .enter v => v
  | .exit v => parent v

def eulerVisits {N : Nat} (root : Fin N) (parent : Fin N → Fin N)
    (depth : Fin N → Nat) : List (Fin N) :=
  (treeEvents root parent depth root).dropLast.map (eventVisit parent)

theorem eulerVisits_length {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) :
    (eulerVisits root parent depth).length = 2 * N - 1 := by
  unfold eulerVisits
  rw [List.length_map, List.length_dropLast, (treeEvents_exact tree root).1]
  exact congrArg (fun len => 2 * len - 1) (length_dfsPreorder tree)

private inductive WalkTo {N : Nat} (root : Fin N) (parent : Fin N → Fin N) :
    (start : Fin N) → List (Fin N) → (last : Fin N) → Prop
  | nil (u) : WalkTo root parent u [] u
  | cons {u v last xs} : TreeWalkStep root parent u v → WalkTo root parent v xs last →
      WalkTo root parent u (v :: xs) last

private theorem WalkTo.append {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {u v w : Fin N} {xs ys : List (Fin N)}
    (first : WalkTo root parent u xs v) (second : WalkTo root parent v ys w) :
    WalkTo root parent u (xs ++ ys) w := by
  induction first with
  | nil => exact second
  | cons edge _ ih => exact .cons edge (ih second)

private theorem WalkTo.localEdges {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {u v : Fin N} {xs : List (Fin N)} (walk : WalkTo root parent u xs v) :
    ∀ i (fit : i + 1 < (u :: xs).length),
      TreeWalkStep root parent ((u :: xs)[i]'(by omega)) ((u :: xs)[i + 1]'fit) := by
  induction walk with
  | nil =>
    intro i fit
    change i + 1 < 1 at fit
    omega
  | cons edge _ ih =>
    intro i fit
    cases i with
    | zero => exact edge
    | succ i => exact ih i (by simpa only [List.length_cons, Nat.succ_eq_add_one,
      Nat.add_assoc, Nat.add_lt_add_iff_right] using fit)

private theorem WalkTo.flatMap_closed {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {u : Fin N} {children : List (Fin N)} (word : Fin N → List (Fin N))
    (closed : ∀ c ∈ children, WalkTo root parent u (word c) u) :
    WalkTo root parent u (children.flatMap word) u := by
  induction children with
  | nil => exact .nil _
  | cons c cs ih =>
    exact (closed c (by simp)).append (ih (fun d hd => closed d (by simp [hd])))

private def visitBody {N : Nat} (root : Fin N) (parent : Fin N → Fin N)
    (depth : Fin N → Nat) (u : Fin N) : List (Fin N) :=
  ((bucketChildren root parent u).flatMap (treeEvents root parent depth)).map (eventVisit parent)

private theorem body_closes {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (u : Fin N) :
    WalkTo root parent u (visitBody root parent depth u) u := by
  unfold visitBody
  rw [List.map_flatMap]
  apply WalkTo.flatMap_closed
  intro c member
  obtain ⟨nonroot, parentEq⟩ := (mem_bucketChildren_iff root parent u c).mp member
  have down : TreeWalkStep root parent u c := Or.inl ⟨parentEq.symm, nonroot⟩
  have up : TreeWalkStep root parent c u := Or.inr ⟨parentEq.symm, nonroot⟩
  rw [treeEvents_unfold tree c, List.map_cons, List.map_append, List.map_cons, List.map_nil]
  change WalkTo root parent u (c :: (visitBody root parent depth c ++ [parent c])) u
  rw [parentEq]
  exact .cons down ((body_closes tree c).append (.cons up (.nil u)))
termination_by maxDepth depth + 1 - depth u
decreasing_by
  have step := tree.depth_step c nonroot
  rw [parentEq] at step
  have fit := depth_le_maxDepth depth c
  omega

theorem eulerVisits_step {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (i : Nat) (fit : i + 1 < (eulerVisits root parent depth).length) :
    TreeWalkStep root parent ((eulerVisits root parent depth)[i]'(by omega))
      ((eulerVisits root parent depth)[i + 1]'fit) := by
  have word : eulerVisits root parent depth = root :: visitBody root parent depth root := by
    unfold eulerVisits visitBody
    rw [treeEvents_unfold tree root, ← List.cons_append, List.dropLast_concat, List.map_cons]
    rfl
  have localFit : i + 1 < (root :: visitBody root parent depth root).length := word ▸ fit
  have result := (body_closes tree root).localEdges i localFit
  -- All positions are natural offsets. Transport both cells through the word equality.
  simp only [word] at *
  exact result

/-- A tour cell is the entry or return interpretation of the command at
the same offset. The final root return is the only ignored command. -/
theorem eulerVisits_le_events {N : Nat} (root : Fin N)
    (parent : Fin N → Fin N) (depth : Fin N → Nat) :
    (eulerVisits root parent depth).length ≤ (treeEvents root parent depth root).length := by
  simp [eulerVisits]

theorem eulerVisits_get {N : Nat} (root : Fin N)
    (parent : Fin N → Fin N) (depth : Fin N → Nat)
    (i : Nat) (fit : i < (eulerVisits root parent depth).length) :
    (eulerVisits root parent depth)[i]'fit =
      eventVisit parent ((treeEvents root parent depth root)[i]'(
        Nat.lt_of_lt_of_le fit (eulerVisits_le_events root parent depth))) := by
  simp only [eulerVisits, List.getElem_map, List.getElem_dropLast]

private theorem middle_at {α : Type} {xs before middle after : List α}
    (split : xs = before ++ middle ++ after) (j : Nat) (fit : j < middle.length) :
    xs[j + before.length]'(by rw [split, List.length_append, List.length_append]; omega) = middle[j] := by
  have h₁ : j + before.length < (before ++ middle).length := by rw [List.length_append]; omega
  exact (List.getElem_of_eq split (by rw [split, List.length_append]; omega)).trans
    ((List.getElem_append_left h₁).trans (List.getElem_append_right' before fit).symm)

private theorem offset_in_middle {α : Type} {xs before middle after : List α}
    (unique : xs.Nodup) (split : xs = before ++ middle ++ after)
    (i : Fin xs.length) (member : xs[i.val] ∈ middle) :
    before.length ≤ i.val ∧ i.val < before.length + middle.length := by
  obtain ⟨j, fit, same⟩ := List.getElem_of_mem member
  have offset := middle_at split j fit
  have eq := unique.eq_of_getElem_eq i.isLt _ (same.symm.trans offset.symm)
  omega

private theorem contains_ancestor_of_visit {N : Nat} {parent : Fin N → Fin N}
    {a : Fin N} {c : Command N} (anc : IsForestAncestor parent a (eventVisit parent c)) :
    IsForestAncestor parent a c.vertex := by
  cases c with
  | enter v => exact anc
  | exit v => exact .step v anc

private theorem ancestor_of_event_inside {N : Nat} {parent : Fin N → Fin N}
    {a : Fin N} {c : Command N} (anc : IsForestAncestor parent a c.vertex)
    (noExit : c ≠ .exit a) : IsForestAncestor parent a (eventVisit parent c) := by
  cases c with
  | enter v => exact anc
  | exit v =>
    cases anc with
    | refl => exact False.elim (noExit rfl)
    | step _ prev => exact prev

/-- The descendants of a vertex occupy one interval of the Euler tour.
The enclosing exit can be outside the subtree and is the last command
of its segment. -/
theorem eulerVisits_subtreeInterval {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (a : Fin N) (i j k : Fin (eulerVisits root parent depth).length)
    (ik : i.val ≤ k.val) (kj : k.val ≤ j.val)
    (atI : IsForestAncestor parent a (eulerVisits root parent depth)[i.val])
    (atJ : IsForestAncestor parent a (eulerVisits root parent depth)[j.val]) :
    IsForestAncestor parent a (eulerVisits root parent depth)[k.val] := by
  let rootWord := treeEvents root parent depth root
  let inWord (x : Fin (eulerVisits root parent depth).length) : Fin rootWord.length :=
    ⟨x.val, Nat.lt_of_lt_of_le x.isLt (eulerVisits_le_events root parent depth)⟩
  rw [eulerVisits_get] at atI atJ ⊢
  change IsForestAncestor parent a (eventVisit parent rootWord[(inWord k).val])
  obtain ⟨before, after, split⟩ := ForestLayout.dfsTrace_split_of_mem
    _ _ (treeNodes_eq_orderedChildren tree) a root (mem_dfsPreorder tree a)
  change rootWord = before ++ treeEvents root parent depth a ++ after at split
  let mid := treeEvents root parent depth a
  have atChild (m : Fin rootWord.length) (h : IsForestAncestor parent a (eventVisit parent rootWord[m.val])) :
      rootWord[m.val] ∈ mid :=
    (treeEvents_exact tree a).2.1 _ |>.mpr (contains_ancestor_of_visit h)
  have unique : rootWord.Nodup := (treeEvents_exact tree root).2.2
  have inI := offset_in_middle unique split (inWord i) (atChild (inWord i) atI)
  have inJ := offset_in_middle unique split (inWord j) (atChild (inWord j) atJ)
  change before.length ≤ i.val ∧ i.val < before.length + mid.length at inI
  change before.length ≤ j.val ∧ j.val < before.length + mid.length at inJ
  have kLo : before.length ≤ k.val := by omega
  have kHi : k.val < before.length + mid.length := by omega
  let off := k.val - before.length
  have offFit : off < mid.length := by dsimp [off]; omega
  have atOff : rootWord[k.val]'(inWord k).isLt = mid[off]'offFit := by
    have exactOffset := middle_at split off offFit
    have eq : off + before.length = k.val := by dsimp [off]; omega
    have same : (⟨off + before.length, by rw [eq]; exact (inWord k).isLt⟩ :
        Fin rootWord.length) = inWord k := Fin.ext eq
    exact (congrArg (fun m : Fin rootWord.length => rootWord[m.val]) same).symm.trans exactOffset
  by_cases same : k.val = j.val
  · have eq : k = j := Fin.ext same
    exact eq.symm ▸ atJ
  · have strict : k.val < j.val := by omega
    let body := Command.enter a :: (bucketChildren root parent a).flatMap (treeEvents root parent depth)
    have last : mid = body ++ [.exit a] := by
      dsimp [mid, body]
      rw [treeEvents_unfold tree a]
    have kEarly : off < body.length := by
      have len : mid.length = body.length + 1 := by rw [last]; simp
      dsimp [off]
      omega
    have notExit : rootWord[k.val]'(inWord k).isLt ≠ .exit a := by
      intro exit
      have atEnd : mid[body.length]'(by rw [last]; simp) = .exit a :=
        List.getElem_of_append last rfl
      have midUnique : mid.Nodup := (treeEvents_exact tree a).2.2
      have eq := midUnique.eq_of_getElem_eq offFit _ (atOff.symm.trans (exit.trans atEnd.symm))
      omega
    have member : rootWord[k.val]'(inWord k).isLt ∈ mid :=
      List.mem_of_getElem atOff.symm
    exact ancestor_of_event_inside ((treeEvents_exact tree a).2.1 _ |>.mp member) notExit

end PaperB.StaticLookup
