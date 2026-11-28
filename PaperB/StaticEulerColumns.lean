module

public import PaperB.StaticEulerTrace

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-!
Euler columns from the verified DFS command stream. The vertex column
reads one value per event, excluding the root return. The first-visit
column is scattered in one pass using the original vertex IDs.
-/

namespace PaperB.StaticLookup

open LabelledQuotient
open ForestLayout (Command bucketChildLists commandLog initial)

/-- Traverse the commands once and stamp entries with their event position. -/
def stampFirst {N : Nat} : List (Command N) → Nat → Array Nat → Array Nat
  | [], _, rows => rows
  | .enter v :: rest, pos, rows => stampFirst rest (pos + 1) (rows.set! v.val pos)
  | .exit _ :: rest, pos, rows => stampFirst rest (pos + 1) rows

theorem stampFirst_size {N : Nat} (events : List (Command N)) (offset : Nat) (rows : Array Nat) :
    (stampFirst events offset rows).size = rows.size := by
  induction events generalizing offset rows with
  | nil => rfl
  | cons c rest ih =>
    cases c <;> simp [stampFirst, ih]

private theorem stampFirst_frame {N : Nat} (events : List (Command N)) (offset : Nat)
    (rows : Array Nat) (v : Fin N) (missing : Command.enter v ∉ events) :
    (stampFirst events offset rows)[v.val]? = rows[v.val]? := by
  induction events generalizing offset rows with
  | nil => rfl
  | cons c rest ih =>
    have later : Command.enter v ∉ rest := fun m => missing (.tail c m)
    cases c with
    | enter u =>
      have distinct : u.val ≠ v.val := fun eq => missing (by simp [Fin.ext eq])
      simp only [stampFirst, ih _ _ later, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_ne distinct]
    | exit u =>
      exact ih _ _ later

private theorem stampFirst_hit {N : Nat} (events : List (Command N)) (unique : events.Nodup)
    (offset : Nat) (rows : Array Nat) (v : Fin N) (room : v.val < rows.size)
    (i : Nat) (fit : i < events.length) (atI : events[i]'fit = .enter v) :
    (stampFirst events offset rows)[v.val]? = some (offset + i) := by
  induction events generalizing offset rows i with
  | nil => simp at fit
  | cons c rest ih =>
    obtain ⟨headUnique, restUnique⟩ := List.nodup_cons.mp unique
    cases i with
    | zero =>
      change c = .enter v at atI
      subst c
      simp only [stampFirst, Nat.add_zero, Array.set!_eq_setIfInBounds]
      rw [stampFirst_frame _ _ _ _ headUnique]
      exact Array.getElem?_setIfInBounds_self_of_lt room
    | succ i =>
      have restFit : i < rest.length := by simp only [List.length_cons] at fit; omega
      have read : rest[i]'restFit = .enter v := atI
      have sum : offset + 1 + i = offset + (i + 1) := by omega
      cases c with
      | enter u =>
        have next := ih restUnique (offset + 1) (rows.set! u.val offset)
          (by simpa using room) i restFit read
        simpa only [stampFirst, Nat.succ_eq_add_one, sum] using next
      | exit u =>
        have next := ih restUnique (offset + 1) rows room i restFit read
        simpa only [stampFirst, Nat.succ_eq_add_one, sum] using next

private theorem entry_before_root_return {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (v : Fin N) (i : Nat) (fit : i < (treeEvents root parent depth root).length)
    (hit : (treeEvents root parent depth root)[i]'fit = .enter v) :
    i < (eulerVisits root parent depth).length := by
  let ev := treeEvents root parent depth root
  let earlier := Command.enter root ::
    (bucketChildren root parent root).flatMap (treeEvents root parent depth)
  have split : ev = earlier ++ [.exit root] := by
    dsimp [ev, earlier]
    exact treeEvents_unfold tree root
  have size : ev.length = earlier.length + 1 := by rw [split]; simp
  have trimmed : (eulerVisits root parent depth).length = earlier.length := by
    simp [eulerVisits, show treeEvents root parent depth root = earlier ++ [.exit root] from split]
  rw [trimmed]
  by_cases before : i < earlier.length
  · exact before
  · have same : earlier.length = i := by change i < ev.length at fit; omega
    have last : ev[i]'fit = .exit root := List.getElem_of_append split same
    rw [last] at hit
    cases hit

private theorem entry_position_from_stamps {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) (v : Fin N) :
    ∃ i : Fin (eulerVisits root parent depth).length,
      (stampFirst (treeEvents root parent depth root) 0 (Array.replicate N 0))[v.val]? = some i.val ∧
      (eulerVisits root parent depth)[i.val] = v := by
  let ev := treeEvents root parent depth root
  obtain ⟨_, member, unique⟩ := treeEvents_exact tree root
  have inside : Command.enter v ∈ ev := (member (.enter v)).mpr (tree.isForestAncestor_root v)
  obtain ⟨i, fit, hit⟩ := List.getElem_of_mem inside
  have inTour := entry_before_root_return tree v i fit hit
  have written := stampFirst_hit ev unique 0 (Array.replicate N 0) v (by simp) i fit hit
  refine ⟨⟨i, inTour⟩, by simpa only [Nat.zero_add] using written, ?_⟩
  rw [eulerVisits_get, hit]
  rfl

/-- The executable array constructor reuses the existing stack scan of the
ordered children. The only new retained cells are the Euler visit word
and one first position per vertex. -/
def buildEulerColumns {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) :
    EulerColumns root parent (2 * N - 1) :=
  let events := commandLog (bucketChildLists root parent) (2 * N) (initial root)
  let visits := (events.dropLast.map (eventVisit parent)).toArray
  let stamps := stampFirst events 0 (Array.replicate N 0)
  have visitsEq : visits.toList = eulerVisits root parent depth := by
    simp [visits, events, eulerVisits, treeEvents_commandLog tree]
  have visitsSize : visits.size = 2 * N - 1 := by
    have sizes := congrArg List.length visitsEq
    rw [Array.length_toList, eulerVisits_length tree] at sizes
    exact sizes
  have stampsSize : stamps.size = N := by dsimp [stamps]; rw [stampFirst_size, Array.size_replicate]
  let visit (i : Fin (2 * N - 1)) : Fin N := visits[i.val]'(visitsSize.symm ▸ i.isLt)
  have read (i : Fin (2 * N - 1)) :
      visit i = (eulerVisits root parent depth)[i.val]'((eulerVisits_length tree).symm ▸ i.isLt) := by
    have h := List.getElem_of_eq visitsEq (by rw [Array.length_toList, visitsSize]; exact i.isLt)
    exact h
  let index (v : Fin N) : Nat := stamps[v.val]'(stampsSize.symm ▸ v.isLt)
  have stamped (v : Fin N) :
      ∃ h : index v < (eulerVisits root parent depth).length,
        (eulerVisits root parent depth)[index v]'h = v := by
    obtain ⟨i, atStamp, atI⟩ := entry_position_from_stamps tree v
    have mem : stamps[v.val]? = some i.val := by
      simpa only [stamps, events, treeEvents_commandLog tree] using atStamp
    have inBounds : v.val < stamps.size := stampsSize.symm ▸ v.isLt
    rw [Array.getElem?_eq_getElem inBounds] at mem
    have eq : index v = i.val := Option.some.inj mem
    refine ⟨eq.symm ▸ i.isLt, ?_⟩
    have same : (⟨index v, eq.symm ▸ i.isLt⟩ : Fin (eulerVisits root parent depth).length) = i :=
      Fin.ext eq
    exact (congrArg (fun j : Fin (eulerVisits root parent depth).length =>
      (eulerVisits root parent depth)[j.val]) same).trans atI
  let first (v : Fin N) : Fin (2 * N - 1) :=
    ⟨index v, eulerVisits_length tree ▸ (stamped v).choose⟩
  { vertex := visit
    first := first
    first_at := fun v => (read (first v)).trans (stamped v).choose_spec
    adjacent := by
      intro i fit
      rw [read, read]
      exact eulerVisits_step tree i ((eulerVisits_length tree).symm ▸ fit)
    subtreeInterval := by
      intro a i j k ik kj atI atJ
      rw [read] at atI atJ ⊢
      exact eulerVisits_subtreeInterval tree a
        ⟨i.val, (eulerVisits_length tree).symm ▸ i.isLt⟩
        ⟨j.val, (eulerVisits_length tree).symm ▸ j.isLt⟩
        ⟨k.val, (eulerVisits_length tree).symm ▸ k.isLt⟩ ik kj atI atJ }

theorem buildEulerColumns_first_of_enter {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (v : Fin N) (i : Nat) (fit : i < (treeEvents root parent depth root).length)
    (hit : (treeEvents root parent depth root)[i]'fit = .enter v) :
    ((buildEulerColumns tree).first v).val = i := by
  let events := commandLog (bucketChildLists root parent) (2 * N) (initial root)
  let stamps := stampFirst events 0 (Array.replicate N 0)
  have read := stampFirst_hit _ (treeEvents_exact tree root).2.2 0
    (Array.replicate N 0) v (by simp) i fit hit
  have cell : stamps[v.val]? = some i := by
    simpa only [stamps, events, treeEvents_commandLog tree, Nat.zero_add] using read
  have room : v.val < stamps.size := by
    dsimp only [stamps]
    rw [stampFirst_size, Array.size_replicate]
    exact v.isLt
  rw [Array.getElem?_eq_getElem room] at cell
  exact Option.some.inj cell

theorem buildEulerColumns_vertex {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (i : Fin (2 * N - 1)) :
    (buildEulerColumns tree).vertex i =
      (eulerVisits root parent depth)[i.val]'((eulerVisits_length tree).symm ▸ i.isLt) := by
  let events := commandLog (bucketChildLists root parent) (2 * N) (initial root)
  let visits := (events.dropLast.map (eventVisit parent)).toArray
  have eq : visits.toList = eulerVisits root parent depth := by
    simp [visits, events, eulerVisits, treeEvents_commandLog tree]
  change visits[i.val]'_ = _
  exact List.getElem_of_eq eq (by rw [eq]; exact (eulerVisits_length tree).symm ▸ i.isLt)

/-- Fully constructed array LCA index for a finite rooted tree. -/
def buildTreeLCA {N : Nat} {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) : Fin N → Fin N → Fin N :=
  let columns := buildEulerColumns tree
  let minima := columns.buildMinima tree
  columns.lcaRead minima

theorem buildTreeLCA_exact {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) (x y : Fin N) :
    let answer := buildTreeLCA tree x y
    IsForestAncestor parent answer x ∧ IsForestAncestor parent answer y ∧
      ∀ a, IsForestAncestor parent a x → IsForestAncestor parent a y →
        IsForestAncestor parent a answer :=
  (buildEulerColumns tree).lcaRead_exact tree ((buildEulerColumns tree).buildMinima tree) x y

end PaperB.StaticLookup
