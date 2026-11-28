module

public import PaperB.StaticLadderHeights

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.ExtendedLadder

open LabelledQuotient LadderHeights

variable {N : Nat} {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}

/-- Root and every vertex not selected by its parent start a new path. -/
def IsHead (root : Fin N) (parent : Fin N → Fin N) (rows : Rows N) (v : Fin N) : Prop :=
  v = root ∨ rows[(parent v).val].child ≠ some v

instance (rows : Rows N) (v : Fin N) : Decidable (IsHead root parent rows v) := by
  unfold IsHead
  infer_instance

/-- The selected path from a head. A selected edge has at most one
    predecessor since its predecessor is the original parent. -/
inductive OnPath (root : Fin N) (parent : Fin N → Fin N) (rows : Rows N)
    (head : Fin N) : Fin N → Prop
  | refl : OnPath root parent rows head head
  | step (v : Fin N) : v ≠ root → rows[(parent v).val].child = some v →
      OnPath root parent rows head (parent v) → OnPath root parent rows head v

variable {rows : Rows N}

theorem path_ancestor {a v : Fin N} (p : OnPath root parent rows a v) :
    IsForestAncestor parent a v := by
  induction p with
  | refl => exact .refl
  | step v _ _ _ ih => exact .step v ih

theorem path_trans {a b v : Fin N} (p : OnPath root parent rows a b)
    (q : OnPath root parent rows b v) : OnPath root parent rows a v := by
  induction q with
  | refl => exact p
  | step v nr next _ ih => exact .step v nr next ih

theorem unique_head {a b v : Fin N} (p : OnPath root parent rows a v)
    (ha : IsHead root parent rows a) (hb : IsHead root parent rows b)
    (q : OnPath root parent rows b v) : a = b := by
  induction p with
  | refl =>
    cases q with
    | refl => rfl
    | step _ notRoot chosen _ => exact False.elim (ha.elim notRoot (fun h => h chosen))
  | step v notRoot chosen _ ih =>
    cases q with
    | refl => exact False.elim (hb.elim notRoot (fun h => h chosen))
    | step _ _ _ prev => exact ih prev

theorem has_head (tree : ValidDepthTree root parent depth) (v : Fin N) :
    ∃ a, IsHead root parent rows a ∧ OnPath root parent rows a v := by
  by_cases head : IsHead root parent rows v
  · exact ⟨v, head, .refl⟩
  · have notRoot : v ≠ root := fun eq => head (Or.inl eq)
    have chosen : rows[(parent v).val].child = some v := by
      by_cases same : rows[(parent v).val].child = some v
      · exact same
      · exact False.elim (head (Or.inr same))
    obtain ⟨a, ha, prev⟩ := has_head tree (parent v)
    exact ⟨a, ha, .step v notRoot chosen prev⟩
termination_by depth v
decreasing_by
  have step := tree.depth_step v notRoot
  omega

theorem shared_bottom (order : Order root parent) {a v : Fin N}
    (p : OnPath root parent (build order depth) a v) :
    (build order depth)[a.val].bottom = (build order depth)[v.val].bottom := by
  induction p with
  | refl => rfl
  | step v _ chosen _ ih =>
    have info := (build_ok order depth).chosen (parent v)
    rw [chosen] at info
    exact ih.trans info.2.2.2

/-- Follow the selected child with a length bound. The builder invokes
    this once per head, with its exact unextended length. -/
def pathVertices (rows : Rows N) : Nat → Fin N → List (Fin N)
  | 0, _ => []
  | k + 1, v => v :: match rows[v.val].child with
    | none => []
    | some c => pathVertices rows k c

theorem path_vertices_exact (tree : ValidDepthTree root parent depth) (order : Order root parent)
    (k : Nat) (a : Fin N) (len : k = height order depth a + 1) :
    let vertices := pathVertices (build order depth) k a
    vertices.length = k ∧
      vertices.Pairwise (fun x y => depth x < depth y) ∧
      (∀ v ∈ vertices, OnPath root parent (build order depth) a v) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    let rows := build order depth
    have shape := chosen_height tree order a
    cases choice : rows[a.val].child with
    | none =>
      change (build order depth)[a.val].child = none at choice
      rw [choice] at shape
      have zero : k = 0 := by omega
      subst k
      simp only [pathVertices, choice, List.length_cons, List.length_nil, List.pairwise_singleton,
        List.mem_singleton, true_and]
      intro v eq
      subst v
      exact .refl
    | some c =>
      change (build order depth)[a.val].child = some c at choice
      rw [choice] at shape
      obtain ⟨notRoot, pEq, heightEq⟩ := shape
      obtain ⟨lengthC, orderC, pathC⟩ := ih c (by omega)
      simp only [pathVertices, choice, List.length_cons, lengthC, true_and]
      have starts : OnPath root parent rows a c := by
        apply OnPath.step c notRoot
        · simpa only [pEq] using choice
        · rw [pEq]
          exact .refl
      constructor
      · refine List.pairwise_cons.mpr ⟨?_, orderC⟩
        intro v inTail
        have le := tree.depth_le_of_isForestAncestor (path_ancestor (pathC v inTail))
        have step := tree.depth_step c notRoot
        rw [pEq] at step
        omega
      · intro v hv
        rcases List.mem_cons.mp hv with eq | inTail
        · subst v
          exact .refl
        · exact path_trans starts (pathC v inTail)

def heads (root : Fin N) (parent : Fin N → Fin N) (rows : Rows N) : List (Fin N) :=
  (List.finRange N).filter fun a => decide (IsHead root parent rows a)

private theorem unextended_pairwise (tree : ValidDepthTree root parent depth)
    (order : Order root parent) :
    ((heads root parent (build order depth)).flatMap
      fun a => pathVertices (build order depth) (height order depth a + 1) a).Pairwise (· ≠ ·) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    exact (path_vertices_exact tree order _ a rfl).2.1.imp (fun h eq => by
      rw [eq] at h
      exact Nat.lt_irrefl _ h)
  · unfold heads
    rw [List.pairwise_filter]
    have sorted : (List.finRange N).Pairwise (· ≠ ·) := List.nodup_finRange N
    refine sorted.imp ?_
    intro a b neq aHead bHead x hx y hy eq
    subst y
    have px := (path_vertices_exact tree order _ a rfl).2.2 x hx
    have py := (path_vertices_exact tree order _ b rfl).2.2 x hy
    exact neq (unique_head px (of_decide_eq_true aHead) (of_decide_eq_true bHead) py)

theorem unextended_cells_le (tree : ValidDepthTree root parent depth)
    (order : Order root parent) :
    ((heads root parent (build order depth)).map (fun a => height order depth a + 1)).sum ≤ N := by
  let vertices := (heads root parent (build order depth)).flatMap
    fun a => pathVertices (build order depth) (height order depth a + 1) a
  have len := nodup_length_le_of_subset (l₁ := vertices) (l₂ := List.finRange N)
    (unextended_pairwise tree order) (fun x _ => List.mem_finRange x)
  rw [List.length_finRange] at len
  have exactLength : vertices.length =
      ((heads root parent (build order depth)).map (fun a => height order depth a + 1)).sum := by
    unfold vertices
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro a _
    exact (path_vertices_exact tree order _ a rfl).1
  rw [← exactLength]
  exact len

/-- Lowest stored depth. Extend a maximal path upward by its unextended
    number of cells, stopping at depth zero. -/
def firstDepth (rows : Rows N) (depth : Fin N → Nat) (a : Fin N) : Nat :=
  depth a - (depth rows[a.val].bottom - depth a + 1)

def cells (rows : Rows N) (depth : Fin N → Nat) (a : Fin N) : Nat :=
  depth rows[a.val].bottom - firstDepth rows depth a + 1

/-- Emit each row once, walking from its bottom toward the root. Reading
    depth `h` then needs one subtracted offset into the emitted row. -/
def upRow (parent : Fin N → Fin N) : Nat → Fin N → List (Fin N)
  | 0, _ => []
  | n + 1, v => v :: upRow parent n (parent v)

def rowList (parent : Fin N → Fin N) (rows : Rows N) (depth : Fin N → Nat) (a : Fin N) :
    List (Fin N) :=
  upRow parent (cells rows depth a) rows[a.val].bottom

def rowArray (parent : Fin N → Fin N) (rows : Rows N) (depth : Fin N → Nat) (a : Fin N) :
    Array (Fin N) :=
  (rowList parent rows depth a).toArray

private theorem upRow_length (parent : Fin N → Fin N) (n : Nat) (v : Fin N) :
    (upRow parent n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [upRow, List.length_cons, ih]

theorem rowArray_size (parent : Fin N → Fin N) (rows : Rows N) (depth : Fin N → Nat) (a : Fin N) :
    (rowArray parent rows depth a).size = cells rows depth a := by
  simp only [rowArray, rowList, List.size_toArray, upRow_length]

private theorem upRow_exact (tree : ValidDepthTree root parent depth)
    (n : Nat) (v : Fin N) (i : Nat) (fit : i < (upRow parent n v).length)
    (below : i ≤ depth v) :
    IsForestAncestor parent (upRow parent n v)[i] v ∧
      depth (upRow parent n v)[i] + i = depth v := by
  induction n generalizing v i with
  | zero => simp [upRow] at fit
  | succ n ih =>
    cases i with
    | zero =>
      simp only [upRow, List.getElem_cons_zero, Nat.add_zero]
      exact ⟨.refl, trivial⟩
    | succ i =>
      have found : i < (upRow parent n (parent v)).length := by
        simp only [upRow, List.length_cons] at fit
        omega
      have nonroot : v ≠ root := by
        intro eq
        rw [eq, tree.depth_root] at below
        omega
      have step := tree.depth_step v nonroot
      obtain ⟨higher, atLevel⟩ := ih (parent v) i found (by omega)
      simp only [upRow, List.getElem_cons_succ]
      exact ⟨.step v higher, by omega⟩

theorem row_covers (tree : ValidDepthTree root parent depth) (order : Order root parent)
    {a v : Fin N} (path : OnPath root parent (build order depth) a v)
    {h : Nat} (above : h ≤ depth v) (range : depth v - h ≤ height order depth v) :
    let rows := build order depth
    let col := depth rows[a.val].bottom - h
    ∃ fit : col < (rowArray parent rows depth a).size,
      IsForestAncestor parent (rowArray parent rows depth a)[col] v ∧
      depth (rowArray parent rows depth a)[col] = h := by
  intro rows col
  have start := tree.depth_le_of_isForestAncestor (path_ancestor path)
  have same := shared_bottom order path
  have bot := (build_ok order depth).descends v
  have bound := tree.depth_le_of_isForestAncestor bot
  change rows[a.val].bottom = rows[v.val].bottom at same
  change IsForestAncestor parent v rows[v.val].bottom at bot
  change depth v ≤ depth rows[v.val].bottom at bound
  change depth v - h ≤ depth rows[v.val].bottom - depth v at range
  have bottomLevel : h ≤ depth rows[a.val].bottom := by
    rw [same]
    omega
  have atLeast : firstDepth rows depth a ≤ h := by
    unfold firstDepth
    rw [same]
    omega
  have fit : col < (rowArray parent rows depth a).size := by
    rw [rowArray_size]
    dsimp only [col, cells]
    omega
  have onList : col < (upRow parent (cells rows depth a) rows[a.val].bottom).length := by
    rw [upRow_length]
    rwa [rowArray_size] at fit
  obtain ⟨onBottom, level⟩ := upRow_exact tree _ rows[a.val].bottom col onList (Nat.sub_le _ _)
  have arrayGet : (rowArray parent rows depth a)[col] =
      (upRow parent (cells rows depth a) rows[a.val].bottom)[col] := by
    simp only [rowArray, rowList, List.getElem_toArray]
  have distance : col + h = depth rows[a.val].bottom := by
    dsimp only [col]
    omega
  have exactDepth : depth (upRow parent (cells rows depth a) rows[a.val].bottom)[col] = h := by
    omega
  rw [← same] at bot
  have ancestor := ancestor_of_common_depth_le tree onBottom bot (by omega)
  exact ⟨fit, arrayGet.symm ▸ ancestor, arrayGet.symm ▸ exactDepth⟩

theorem row_covers_witness (tree : ValidDepthTree root parent depth) (order : Order root parent)
    {a v w : Fin N} (path : OnPath root parent (build order depth) a v)
    (witness : IsForestAncestor parent v w) {h : Nat}
    (above : h ≤ depth v) (range : depth v - h ≤ depth w - depth v) :
    let rows := build order depth
    let col := depth rows[a.val].bottom - h
    ∃ fit : col < (rowArray parent rows depth a).size,
      IsForestAncestor parent (rowArray parent rows depth a)[col] v ∧
      depth (rowArray parent rows depth a)[col] = h :=
  row_covers tree order path above (Nat.le_trans range (height_bounds tree order witness))

theorem extended_cells_le (tree : ValidDepthTree root parent depth)
    (order : Order root parent) :
    let rows := build order depth
    ((heads root parent rows).map (fun a => (rowArray parent rows depth a).size)).sum ≤ 2 * N := by
  intro rows
  have bound (a : Fin N) : (rowArray parent rows depth a).size ≤ 2 * (height order depth a + 1) := by
    have anc := (build_ok order depth).descends a
    have le := tree.depth_le_of_isForestAncestor anc
    change depth a ≤ depth rows[a.val].bottom at le
    rw [rowArray_size]
    change depth rows[a.val].bottom - firstDepth rows depth a + 1 ≤
      2 * (depth rows[a.val].bottom - depth a + 1)
    unfold firstDepth
    omega
  have mass (vertices : List (Fin N)) :
      (vertices.map (fun a => (rowArray parent rows depth a).size)).sum ≤
        2 * (vertices.map (fun a => height order depth a + 1)).sum := by
    induction vertices with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have b := bound a
      omega
  exact Nat.le_trans (mass _) (Nat.mul_le_mul_left 2 (unextended_cells_le tree order))


private theorem reaches_bottom (tree : ValidDepthTree root parent depth) (order : Order root parent)
    (a : Fin N) : OnPath root parent (build order depth) a (build order depth)[a.val].bottom := by
  let rows := build order depth
  have chosen := (build_ok order depth).chosen a
  have heightStep := chosen_height tree order a
  cases eq : rows[a.val].child with
  | none =>
    change (build order depth)[a.val].child = none at eq
    rw [eq] at chosen
    rw [chosen]
    exact .refl
  | some c =>
    change (build order depth)[a.val].child = some c at eq
    rw [eq] at chosen heightStep
    rw [chosen.2.2.2]
    have start : OnPath root parent rows a c := by
      apply OnPath.step c chosen.1
      · simpa only [chosen.2.1] using eq
      · rw [chosen.2.1]
        exact .refl
    exact path_trans start (reaches_bottom tree order c)
termination_by height order depth a
decreasing_by
  rw [eq] at heightStep
  exact heightStep.2.2 ▸ Nat.lt_succ_self _

theorem head_bottom_unique (tree : ValidDepthTree root parent depth) (order : Order root parent)
    {a b : Fin N} (ha : IsHead root parent (build order depth) a)
    (hb : IsHead root parent (build order depth) b)
    (same : (build order depth)[a.val].bottom = (build order depth)[b.val].bottom) : a = b := by
  have pa := reaches_bottom tree order a
  have pb := reaches_bottom tree order b
  rw [← same] at pb
  exact unique_head pa ha hb pb

end PaperB.StaticLookup.ExtendedLadder
