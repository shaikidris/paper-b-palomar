module

public import PaperB.StaticLadderLayout

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.ExtendedLadder

open LabelledQuotient LadderHeights

variable {N : Nat} {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}

/-- The packed scan allocates rows in increasing order of their head ID.
    This prefix count serves as the invariant for its running pointer. -/
def packedOffset (root : Fin N) (parent : Fin N → Fin N) (rows : Rows N)
    (depth : Fin N → Nat) (cursor : Nat) : Nat :=
  ((heads root parent rows).map fun a => if a.val < cursor then cells rows depth a else 0).sum

theorem packedOffset_zero (rows : Rows N) :
    packedOffset root parent rows depth 0 = 0 := by
  unfold packedOffset
  have allZero (hs : List (Fin N)) :
      (hs.map (fun a : Fin N => if a.val < 0 then cells rows depth a else 0)).sum = 0 := by
    induction hs with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.not_lt_zero, ite_false, Nat.zero_add] at ih ⊢
      exact ih
  exact allZero _

private theorem prefix_add_one (weights : Fin N → Nat) (k : Fin N) (hs : List (Fin N))
    (noDup : hs.Nodup) :
    (hs.map (fun a => if a.val < k.val + 1 then weights a else 0)).sum =
      (hs.map (fun a => if a.val < k.val then weights a else 0)).sum +
        (if k ∈ hs then weights k else 0) := by
  induction hs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨notMem, nodupRest⟩ := List.nodup_cons.mp noDup
    have step := ih nodupRest
    simp only [List.map_cons, List.sum_cons]
    by_cases same : a = k
    · subst a
      have here : k.val < k.val + 1 := Nat.lt_succ_self _
      simp only [here, ite_true, Nat.lt_irrefl, ite_false, List.mem_cons_self, notMem, Nat.add_zero] at *
      omega
    · have dif : a.val ≠ k.val := fun eq => same (Fin.ext eq)
      have threshold : a.val < k.val + 1 ↔ a.val < k.val := by omega
      rw [step]
      simp only [List.mem_cons, threshold, Ne.symm same, false_or]
      omega

theorem packedOffset_succ (rows : Rows N) (k : Fin N) :
    packedOffset root parent rows depth (k.val + 1) =
      packedOffset root parent rows depth k.val +
        (if IsHead root parent rows k then cells rows depth k else 0) := by
  unfold packedOffset
  let hs := heads root parent rows
  have noDup : hs.Nodup := (List.nodup_finRange N).filter _
  have mem : k ∈ hs ↔ IsHead root parent rows k := by
    unfold hs heads
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  rw [prefix_add_one _ _ _ noDup]
  by_cases head : IsHead root parent rows k
  · rw [ite_eq_left head, ite_eq_left (mem.mpr head)]
  · rw [ite_eq_right head, ite_eq_right (fun has => head (mem.mp has))]

theorem packedOffset_monotone (rows : Rows N) {i j : Nat} (le : i ≤ j) :
    packedOffset root parent rows depth i ≤ packedOffset root parent rows depth j := by
  have each (hs : List (Fin N)) :
      (hs.map (fun a => if a.val < i then cells rows depth a else 0)).sum ≤
        (hs.map (fun a => if a.val < j then cells rows depth a else 0)).sum := by
    induction hs with
    | nil => exact Nat.le_refl _
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      apply Nat.add_le_add _ ih
      by_cases below : a.val < i
      · have later : a.val < j := Nat.lt_of_lt_of_le below le
        rw [ite_eq_left below, ite_eq_left later]
        exact Nat.le_refl _
      · rw [ite_eq_right below]
        exact Nat.zero_le _
  exact each _

theorem packedOffset_max (tree : ValidDepthTree root parent depth) (order : Order root parent)
    {cursor : Nat} (valid : cursor ≤ N) :
    packedOffset root parent (build order depth) depth cursor ≤ 2 * N := by
  let rows := build order depth
  have total := extended_cells_le tree order
  change ((heads root parent rows).map (fun a => (rowArray parent rows depth a).size)).sum ≤
    2 * N at total
  simp only [rowArray_size] at total
  have full : packedOffset root parent rows depth N =
      ((heads root parent rows).map (cells rows depth)).sum := by
    unfold packedOffset
    congr 1
    apply List.map_congr_left
    intro a _
    exact ite_eq_left a.isLt
  exact Nat.le_trans (packedOffset_monotone rows valid) (full ▸ total)

theorem head_end_before (rows : Rows N) {a : Fin N} (head : IsHead root parent rows a)
    {cursor : Nat} (before : a.val < cursor) :
    packedOffset root parent rows depth a.val + cells rows depth a ≤
      packedOffset root parent rows depth cursor := by
  have next := packedOffset_succ (root := root) (parent := parent) (depth := depth) rows a
  rw [ite_eq_left head] at next
  rw [← next]
  exact packedOffset_monotone rows before

/-- The stored parent-first ordering bounds all depth words by
    their ranks, so the bottom depth plus one fits in the vertex count. -/
theorem depth_le_rank (tree : ValidDepthTree root parent depth) (order : Order root parent)
    (v : Fin N) : depth v ≤ (order.rank v).val := by
  by_cases isRoot : v = root
  · rw [isRoot, tree.depth_root]
    exact Nat.zero_le _
  · have above := depth_le_rank tree order (parent v)
    have less := order.parent_before v isRoot
    rw [tree.depth_step v isRoot]
    omega
termination_by (order.rank v).val
decreasing_by exact order.parent_before v isRoot

/-- Computes the truncation with unsigned subtraction after testing
    whether the unextended length reaches past the root. -/
theorem cells_of_depths (rows : Rows N) (a : Fin N) :
    let bottomDepth := depth rows[a.val].bottom
    let up := bottomDepth - depth a + 1
    cells rows depth a =
      if depth a < up then bottomDepth + 1 else bottomDepth - (depth a - up) + 1 := by
  intro bottomDepth up
  unfold cells firstDepth
  change bottomDepth - (depth a - up) + 1 =
    if depth a < up then bottomDepth + 1 else bottomDepth - (depth a - up) + 1
  by_cases small : depth a < up
  · rw [ite_eq_left small, Nat.sub_eq_zero_of_le (Nat.le_of_lt small), Nat.sub_zero]
  · rw [ite_eq_right small]

end PaperB.StaticLookup.ExtendedLadder
