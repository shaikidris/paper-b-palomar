module

public import PaperB.StaticExtendedLadders

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.ExtendedLadder

open LabelledQuotient LadderHeights

variable {N : Nat} {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}

abbrev Directory (N : Nat) := Vector (Array (Fin N)) N

def putRow (parent : Fin N → Fin N) (depth : Fin N → Nat) (rows : Rows N)
    (directory : Directory N) (a : Fin N) : Directory N :=
  directory.set rows[a.val].bottom.val (rowArray parent rows depth a)

def buildDirectory (root : Fin N) (parent : Fin N → Fin N) (depth : Fin N → Nat)
    (rows : Rows N) : Directory N :=
  (heads root parent rows).foldl (putRow parent depth rows) (Vector.replicate N #[])

/-- One bottom and one directory entry per vertex. Only the distinct
    maximal paths populate directory entries. The chosen-child column
    is used by construction and need not be retained. -/
structure Layout (N : Nat) where
  bottom : Vector (Fin N) N
  directory : Directory N

def layout (order : Order root parent) (depth : Fin N → Nat) : Layout N :=
  let rows := build order depth
  ⟨Vector.ofFn fun v => rows[v.val].bottom, buildDirectory root parent depth rows⟩

def Layout.read (T : Layout N) (depth : Fin N → Nat) (v : Fin N) (h : Nat) : Option (Fin N) :=
  let b := T.bottom.get v
  (T.directory.get b)[depth b - h]?

theorem directory_exact (tree : ValidDepthTree root parent depth) (order : Order root parent)
    {a : Fin N} (head : IsHead root parent (build order depth) a) :
    let rows := build order depth
    (buildDirectory root parent depth rows)[rows[a.val].bottom.val] = rowArray parent rows depth a := by
  intro rows
  let position := rows[a.val].bottom.val
  let put := putRow parent depth rows
  let value := rowArray parent rows depth a
  have stays (d : Directory N) (x : Fin N) (isHead : IsHead root parent rows x)
      (done : d[position] = value) : (put d x)[position] = value := by
    change (d.set rows[x.val].bottom.val (rowArray parent rows depth x))[position] = value
    rw [Vector.getElem_set]
    by_cases hit : rows[x.val].bottom.val = position
    · rw [ite_eq_left hit]
      have eq := head_bottom_unique tree order isHead head (Fin.ext hit)
      subst x
      rfl
    · rwa [ite_eq_right hit]
  have reads (d : Directory N) (l : List (Fin N))
      (valid : ∀ x ∈ l, IsHead root parent rows x)
      (ready : a ∈ l ∨ d[position] = value) : (l.foldl put d)[position] = value := by
    induction l generalizing d with
    | nil =>
      simp only [List.not_mem_nil, false_or] at ready
      exact ready
    | cons x tail ih =>
      have tailValid (v : Fin N) (inTail : v ∈ tail) : IsHead root parent rows v :=
        valid v (List.mem_cons.mpr (Or.inr inTail))
      apply ih (put d x) tailValid
      rcases ready with seen | done
      · rcases List.mem_cons.mp seen with eq | later
        · subst x
          exact Or.inr (Vector.getElem_set_self _)
        · exact Or.inl later
      · exact Or.inr (stays d x (valid x List.mem_cons_self) done)
  refine reads _ (heads root parent rows) (fun x mem => ?_) (Or.inl ?_)
  · unfold heads at mem
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  · unfold heads
    exact List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true head⟩

theorem read_exact (tree : ValidDepthTree root parent depth) (order : Order root parent)
    {v w : Fin N} (witness : IsForestAncestor parent v w)
    {h : Nat} (above : h ≤ depth v) (range : depth v - h ≤ depth w - depth v) :
    ∃ x, (layout order depth).read depth v h = some x ∧
      IsForestAncestor parent x v ∧ depth x = h := by
  let rows := build order depth
  obtain ⟨a, head, onPath⟩ := has_head (rows := rows) tree v
  have shared := shared_bottom order onPath
  have directory := directory_exact tree order head
  obtain ⟨fit, ancestor, level⟩ := row_covers_witness tree order onPath witness above range
  let x := (rowArray parent rows depth a)[depth rows[a.val].bottom - h]
  refine ⟨x, ?_, ancestor, level⟩
  unfold Layout.read layout
  change ((buildDirectory root parent depth rows).get
    ((Vector.ofFn fun i => rows[i.val].bottom)[v.val]))[depth
      ((Vector.ofFn fun i => rows[i.val].bottom)[v.val]) - h]? = some x
  simp only [Vector.getElem_ofFn]
  change (buildDirectory root parent depth rows).get rows[a.val].bottom =
    rowArray parent rows depth a at directory
  rw [← shared, directory]
  exact Array.getElem?_eq_getElem fit

/-- Word cells in all arrays addressed by the directory. -/
def Directory.cells (d : Directory N) : Nat := (d.toList.map Array.size).sum

private theorem sum_set_le (l : List (Array (Fin N))) (i : Nat) (r : Array (Fin N)) :
    ((l.set i r).map Array.size).sum ≤ (l.map Array.size).sum + r.size := by
  induction l generalizing i with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ i =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      have smaller := ih i
      omega

private theorem directory_fill_cells (parent : Fin N → Fin N) (depth : Fin N → Nat)
    (rows : Rows N) (d : Directory N) (hs : List (Fin N)) :
    Directory.cells (hs.foldl (putRow parent depth rows) d) ≤
      Directory.cells d + (hs.map (fun a => (rowArray parent rows depth a).size)).sum := by
  induction hs generalizing d with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have tail := ih (putRow parent depth rows d a)
    have extra : Directory.cells (putRow parent depth rows d a) ≤
        Directory.cells d + (rowArray parent rows depth a).size := by
      unfold Directory.cells putRow
      rw [Vector.toList_set]
      exact sum_set_le _ _ _
    omega

/-- The actual emitted directory has at most two row cells per vertex.
    Counting both fixed-width descriptor columns gives at most four. -/
theorem layout_payload_cells (tree : ValidDepthTree root parent depth) (order : Order root parent) :
    N + N + Directory.cells (layout order depth).directory ≤ 4 * N := by
  let rows := build order depth
  have work := directory_fill_cells parent depth rows (Vector.replicate N #[])
    (heads root parent rows)
  have empty : Directory.cells (Vector.replicate N (#[] : Array (Fin N))) = 0 := by
    simp [Directory.cells]
  rw [empty, Nat.zero_add] at work
  have mass := extended_cells_le tree order
  change ((heads root parent rows).map (fun a => (rowArray parent rows depth a).size)).sum ≤
    2 * N at mass
  change N + N + Directory.cells
    ((heads root parent rows).foldl (putRow parent depth rows) (Vector.replicate N #[])) ≤ 4 * N
  omega

/-- Connect a sampled jump implementation to the constructed ladders. -/
def withSamples (tree : ValidDepthTree root parent depth) (order : Order root parent)
    {samples : Nat} (sample : Fin samples → Fin N) (jump : Fin samples → Nat → Fin N)
    (jumpSpec : ∀ i k, 2 ^ k ≤ depth (sample i) →
      IsForestAncestor parent (jump i k) (sample i) ∧ depth (jump i k) + 2 ^ k = depth (sample i)) :
    SampledLadders sample parent depth := by
  let T := layout order depth
  refine ⟨jump, jumpSpec, fun v h => (T.read depth v h).getD root, ?_⟩
  intro a w witness h above range
  obtain ⟨x, found, higher, level⟩ := read_exact tree order witness above range
  change T.read depth a h = some x at found
  rw [found]
  exact ⟨higher, level⟩

end PaperB.StaticLookup.ExtendedLadder
