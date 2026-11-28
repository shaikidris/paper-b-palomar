module

public import PaperB.StaticReconstruction
public import PaperB.RamForestDictSort

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Reconstruction.WeightedOrder

open PaperB.PairLookup (Key)
open PaperB.RamForestProgram.DictSort (keyLe)

variable {n : Nat}

/-- The natural key orders by weight and then original edge ID.
For a minimum query, reverse the weight inside its word bound. -/
def key (reverse : Bool) (bound : Nat) (weight : Fin n → Nat) (v : Fin n) : Key :=
  (if reverse then bound - weight v else weight v, v.val)

def skip (root : Fin n) (i : Fin (n-1)) : Fin n :=
  ⟨if i.val < root.val then i.val else i.val+1, by
    have fit := i.isLt
    have pos := root.isLt
    split <;> omega⟩

theorem skip_real (root : Fin n) (i : Fin (n-1)) : skip root i ≠ root := by
  intro eq
  have val := congrArg Fin.val eq
  change (if i.val < root.val then i.val else i.val+1) = root.val at val
  split at val <;> omega

private theorem skip_injective (root : Fin n) {i j : Fin (n-1)}
    (same : skip root i = skip root j) : i = j := by
  apply Fin.ext
  have val := congrArg Fin.val same
  change (if i.val < root.val then i.val else i.val+1) =
    (if j.val < root.val then j.val else j.val+1) at val
  split at val <;> split at val <;> omega

private theorem skip_surjective (root v : Fin n) (real : v ≠ root) :
    ∃ j, skip root j = v := by
  have distinct : v.val ≠ root.val := fun h => real (Fin.ext h)
  have vFit := v.isLt
  have rFit := root.isLt
  by_cases smaller : v.val < root.val
  · exact ⟨⟨v.val, by omega⟩, Fin.ext (ite_eq_left smaller)⟩
  · have h : root.val < v.val := by omega
    let j : Fin (n-1) := ⟨v.val - 1, by omega⟩
    exact ⟨j, Fin.ext (by unfold skip; dsimp [j]; rw [ite_eq_right (by omega)]; omega)⟩

def keys (root : Fin n) (reverse : Bool) (bound : Nat) (weight : Fin n → Nat) : List Key :=
  List.ofFn fun i => key reverse bound weight (skip root i)

@[simp] theorem length_keys (root : Fin n) (reverse : Bool) (bound : Nat) (weight : Fin n → Nat) :
    (keys root reverse bound weight).length = n - 1 := by
  simp [keys]

private theorem key_injective (reverse : Bool) (bound : Nat) (weight : Fin n → Nat)
    {x y : Fin n} (eq : key reverse bound weight x = key reverse bound weight y) : x = y :=
  Fin.ext (congrArg Prod.snd eq)

structure Sorted (root : Fin n) (reverse : Bool) (bound : Nat) (weight : Fin n → Nat)
    (xs : List Key) : Prop where
  length : xs.length = n - 1
  mem : ∀ z, z ∈ xs ↔ z ∈ keys root reverse bound weight
  sorted : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → keyLe (xs[i]'hi) (xs[j]'hj)

variable {root : Fin n} {reverse : Bool} {bound : Nat} {weight : Fin n → Nat} {xs : List Key}

theorem Sorted.mem_key (h : Sorted root reverse bound weight xs) (v : Fin n) (real : v ≠ root) :
    key reverse bound weight v ∈ xs :=
  (h.mem _).mpr (by
    obtain ⟨i, hit⟩ := skip_surjective root v real
    exact List.mem_ofFn.mpr ⟨i, by rw [hit]⟩)

private theorem key_member (h : Sorted root reverse bound weight xs) {z : Key} (mem : z ∈ xs) :
    ∃ v : Fin n, v ≠ root ∧ key reverse bound weight v = z := by
  obtain ⟨i, eq⟩ := List.mem_ofFn.mp ((h.mem z).mp mem)
  exact ⟨skip root i, skip_real root i, eq⟩

private theorem fin_surj {k : Nat} (f : Fin k → Fin k)
    (inj : ∀ {a b : Fin k}, f a = f b → a = b) (j : Fin k) :
    ∃ i, f i = j := by
  refine Classical.byContradiction fun missing => ?_
  let image := (List.finRange k).map f
  have nd : image.Nodup :=
    List.Pairwise.map f (fun _ _ ne eq => ne (inj eq)) (List.nodup_finRange k)
  have absent : j ∉ image := by
    intro mem
    obtain ⟨i, _, eq⟩ := List.mem_map.mp mem
    exact missing ⟨i, eq⟩
  have cap := (List.nodup_cons.mpr ⟨absent, nd⟩).length_le_of_subset
    (l₂ := List.finRange k) (fun z _ => List.mem_finRange z)
  simp [image] at cap
  omega

private def atIndex (h : Sorted root reverse bound weight xs) (i : Fin (n-1)) : Key :=
  xs[i.val]'(by rw [h.length]; exact i.isLt)

private theorem atIndex_mem (h : Sorted root reverse bound weight xs) (i : Fin (n-1)) :
    atIndex h i ∈ xs := List.getElem_mem _

private theorem id_fit (h : Sorted root reverse bound weight xs) (i : Fin (n-1)) :
    (atIndex h i).2 < n := by
  obtain ⟨v, _, eq⟩ := key_member h (atIndex_mem h i)
  rw [← eq]
  exact v.isLt

/-- Read the original edge ID directly from the sorted row. Ranks
are proof witnesses and the RAM scan only reads the row order. -/
def Sorted.order (h : Sorted root reverse bound weight xs) : Order root := by
  let rank (v : Fin n) := xs.idxOf (key reverse bound weight v)
  have rankFit (v : Fin n) (real : v ≠ root) : rank v < xs.length :=
    List.idxOf_lt_length_iff.mpr (h.mem_key v real)
  have readRank {v : Fin n} (real : v ≠ root) (i : Fin (n-1)) (eq : rank v = i.val) :
      atIndex h i = key reverse bound weight v := by
    have read := List.getElem_idxOf (rankFit v real)
    simpa only [atIndex, ← eq] using read
  let edge (i : Fin (n-1)) : Fin n := ⟨(atIndex h i).2, id_fit h i⟩
  have rowEdge {v : Fin n} {i : Fin (n-1)} (eq : atIndex h i = key reverse bound weight v) :
      edge i = v := Fin.ext (congrArg Prod.snd eq)
  have nonroot (i : Fin (n-1)) : edge i ≠ root := by
    obtain ⟨v, real, eq⟩ := key_member h (atIndex_mem h i)
    rwa [rowEdge eq.symm]
  refine ⟨rank, edge, nonroot, ?_, fun v real => h.length ▸ rankFit v real, ?_⟩
  · intro i
    let position (j : Fin (n-1)) : Fin (n-1) :=
      ⟨rank (skip root j), h.length ▸ rankFit _ (skip_real root j)⟩
    have inj {a b : Fin (n-1)} (eq : position a = position b) : a = b := by
      apply skip_injective root
      apply key_injective reverse bound weight
      have ranks := congrArg Fin.val eq
      exact (readRank (skip_real root a) (position b) ranks).symm.trans
        (readRank (skip_real root b) (position b) rfl)
    obtain ⟨j, hit⟩ := fin_surj position inj i
    have atRow := readRank (skip_real root j) i (congrArg Fin.val hit)
    rw [rowEdge atRow]
    exact congrArg Fin.val hit
  · intro e f eReal fReal eq
    let i : Fin (n-1) := ⟨rank f, h.length ▸ rankFit f fReal⟩
    exact key_injective reverse bound weight
      ((readRank eReal i eq).symm.trans (readRank fReal i rfl))

theorem Sorted.edge_read (h : Sorted root reverse bound weight xs) (i : Fin (n-1)) :
    (h.order.edge i).val = (xs[i.val]'(by rw [h.length]; exact i.isLt)).2 := rfl

private theorem Sorted.row_key (h : Sorted root reverse bound weight xs) (i : Fin (n-1)) :
    atIndex h i = key reverse bound weight (h.order.edge i) := by
  obtain ⟨v, _, eq⟩ := key_member h (atIndex_mem h i)
  have vertex : h.order.edge i = v := Fin.ext ((h.edge_read i).trans (congrArg Prod.snd eq).symm)
  rw [vertex, eq]

private theorem Sorted.rank_sorted (h : Sorted root reverse bound weight xs)
    {e f : Fin n} (eReal : e ≠ root) (fReal : f ≠ root) (le : h.order.rank e ≤ h.order.rank f) :
    keyLe (key reverse bound weight e) (key reverse bound weight f) := by
  let i : Fin (n-1) := ⟨h.order.rank e, h.order.ranksFit e eReal⟩
  let j : Fin (n-1) := ⟨h.order.rank f, h.order.ranksFit f fReal⟩
  have ei : h.order.edge i = e := h.order.unique (h.order.nonroot i) eReal (h.order.atRank i)
  have fj : h.order.edge j = f := h.order.unique (h.order.nonroot j) fReal (h.order.atRank j)
  have sorted : keyLe (atIndex h i) (atIndex h j) := h.sorted _ _ _ _ le
  rwa [h.row_key i, h.row_key j, ei, fj] at sorted

theorem Sorted.increasing (h : Sorted root false bound weight xs)
    {e f : Fin n} (eReal : e ≠ root) (fReal : f ≠ root) (le : h.order.rank e ≤ h.order.rank f) :
    weight e ≤ weight f := by
  have ordered := h.rank_sorted eReal fReal le
  simp only [keyLe, key, Bool.false_eq_true, ite_false] at ordered
  omega

theorem Sorted.decreasing (h : Sorted root true bound weight xs) (fit : ∀ v, weight v ≤ bound)
    {e f : Fin n} (eReal : e ≠ root) (fReal : f ≠ root) (le : h.order.rank e ≤ h.order.rank f) :
    weight f ≤ weight e := by
  have ordered := h.rank_sorted eReal fReal le
  have eFit := fit e
  have fFit := fit f
  simp only [keyLe, key, ite_true] at ordered
  omega

theorem Sorted.by_edge_id_on_ties (h : Sorted root reverse bound weight xs)
    {e f : Fin n} (eReal : e ≠ root) (fReal : f ≠ root)
    (le : h.order.rank e ≤ h.order.rank f) (tied : weight e = weight f) : e.val ≤ f.val := by
  have ordered := h.rank_sorted eReal fReal le
  simp [keyLe, key, tied] at ordered
  exact ordered

end PaperB.StaticLookup.Reconstruction.WeightedOrder
