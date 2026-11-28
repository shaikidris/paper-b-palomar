module

public import PaperB.StaticSparseMinimum

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
Composition of partial-block minima and the sparse table over block minima.
The query addresses the block containing each endpoint directly.
-/

namespace PaperB.StaticLookup

/-- Packed block boundaries and position-to-block IDs. The proofs give
the relationship between these columns. -/
structure BlockPartition (n blocks : Nat) where
  start : Fin blocks → Nat
  stop : Fin blocks → Nat
  owner : Fin n → Fin blocks
  nonempty : ∀ b, start b < stop b
  fits : ∀ b, stop b ≤ n
  contains : ∀ x, start (owner x) ≤ x.val ∧ x.val < stop (owner x)
  before : ∀ a b, a.val < b.val → stop a ≤ start b
  adjacent : ∀ a b, a.val + 1 = b.val → stop a = start b

namespace BlockPartition

variable {n blocks : Nat}

/-- A position's block ID is monotone in its position. -/
theorem owner_mono (P : BlockPartition n blocks) {x y : Fin n} (ordered : x.val ≤ y.val) :
    (P.owner x).val ≤ (P.owner y).val := by
  have cx := P.contains x
  have cy := P.contains y
  by_cases le : (P.owner x).val ≤ (P.owner y).val
  · exact le
  · have sep := P.before (P.owner y) (P.owner x) (by omega)
    omega

/-- Recover the unique owner from the two block boundaries. -/
theorem owner_eq (P : BlockPartition n blocks) {x : Fin n} {b : Fin blocks}
    (lower : P.start b ≤ x.val) (upper : x.val < P.stop b) :
    P.owner x = b := by
  apply Fin.ext
  have ⟨xLo, xHi⟩ := P.contains x
  rcases Nat.lt_trichotomy (P.owner x).val b.val with earlier | eq | later
  · have sep := P.before (P.owner x) b earlier
    omega
  · exact eq
  · have sep := P.before b (P.owner x) later
    omega

/-- A minimum of the block minima is a minimum on the union of a
contiguous interval of blocks. -/
theorem lift_blocks (P : BlockPartition n blocks) (values : Fin n → Nat)
    (mins : Fin blocks → Fin n)
    (exactMin : ∀ b, IsMinimum values (P.start b) (P.stop b) (mins b))
    {a b selected : Fin blocks}
    (chosen : IsMinimum (fun block => values (mins block)) a.val (b.val + 1) selected) :
    IsMinimum values (P.start a) (P.stop b) (mins selected) := by
  have ⟨lo, hi, best⟩ := chosen
  have ⟨selectedLo, selectedHi, selectedBest⟩ := exactMin selected
  have afterLo : P.start a ≤ P.start selected := by
    by_cases equal : a = selected
    · exact equal ▸ Nat.le_refl _
    · have sep := P.before a selected (by
        have ne : a.val ≠ selected.val := fun h => equal (Fin.ext h)
        omega)
      have := P.nonempty a
      omega
  have beforeHi : P.stop selected ≤ P.stop b := by
    by_cases equal : selected = b
    · exact equal ▸ Nat.le_refl _
    · have sep := P.before selected b (by
        have ne : selected.val ≠ b.val := fun h => equal (Fin.ext h)
        omega)
      have := P.nonempty b
      omega
  refine ⟨Nat.le_trans afterLo selectedLo, Nat.lt_of_lt_of_le selectedHi beforeHi, ?_⟩
  intro x xLo xHi
  let block := P.owner x
  have ⟨blockLo, blockHi⟩ := P.contains x
  have ba : a.val ≤ block.val := by
    by_cases le : a.val ≤ block.val
    · exact le
    · have sep := P.before block a (by omega)
      change x.val < P.stop block at blockHi
      omega
  have bb : block.val < b.val + 1 := by
    by_cases le : block.val < b.val + 1
    · exact le
    · have sep := P.before b block (by omega)
      change P.start block ≤ x.val at blockLo
      omega
  exact Nat.le_trans (best block ba bb) ((exactMin block).2.2 x blockLo blockHi)

end BlockPartition

/-- One-block lookup and complete-block lookup in the coordinates of the
underlying depth array. Both operations return an original position. -/
structure BlockLookups {n blocks : Nat} (values : Fin n → Nat) (P : BlockPartition n blocks) where
  within : ∀ (b : Fin blocks) (lo hi : Nat), P.start b ≤ lo → lo < hi → hi ≤ P.stop b → Fin n
  within_exact : ∀ b lo hi lower nonempty upper,
    IsMinimum values lo hi (within b lo hi lower nonempty upper)
  complete : ∀ (first last : Fin blocks), first.val ≤ last.val → Fin n
  complete_exact : ∀ first last ordered,
    IsMinimum values (P.start first) (P.stop last) (complete first last ordered)

namespace BlockLookups

variable {n blocks : Nat} {values : Fin n → Nat} {P : BlockPartition n blocks}

/-- The endpoints are inclusive. Between the two partial blocks, the
complete-block query runs only if there is a nonempty middle range. -/
def query (R : BlockLookups values P) (lo hi : Fin n) (ordered : lo.val ≤ hi.val) : Fin n :=
  let a := P.owner lo
  let b := P.owner hi
  if same : a = b then
    R.within a lo.val (hi.val + 1) (P.contains lo).1 (by omega)
      (Nat.succ_le_of_lt (same.symm ▸ (P.contains hi).2))
  else
    have diff : a.val < b.val := Nat.lt_of_le_of_ne (P.owner_mono ordered)
      (fun eq => same (Fin.ext eq))
    let left := R.within a lo.val (P.stop a) (P.contains lo).1 (P.contains lo).2 (Nat.le_refl _)
    let right := R.within b (P.start b) (hi.val + 1) (Nat.le_refl _) (Nat.lt_succ_of_le (P.contains hi).1)
      (Nat.succ_le_of_lt (P.contains hi).2)
    if middle : a.val + 1 < b.val then
      let first : Fin blocks := ⟨a.val + 1, by omega⟩
      let last : Fin blocks := ⟨b.val - 1, by omega⟩
      smallerIndex values (smallerIndex values left (R.complete first last (by
        change a.val + 1 ≤ b.val - 1
        omega))) right
    else smallerIndex values left right

theorem query_exact (R : BlockLookups values P) (lo hi : Fin n) (ordered : lo.val ≤ hi.val) :
    IsMinimum values lo.val (hi.val + 1) (R.query lo hi ordered) := by
  let a := P.owner lo
  let b := P.owner hi
  unfold query
  dsimp only
  split
  · exact R.within_exact _ _ _ _ _ _
  · rename_i different
    have diff : a.val < b.val := Nat.lt_of_le_of_ne (P.owner_mono ordered)
      (fun eq => different (Fin.ext eq))
    have left : IsMinimum values lo.val (P.stop a) (R.within a lo.val (P.stop a)
        (P.contains lo).1 (P.contains lo).2 (Nat.le_refl _)) :=
      R.within_exact _ _ _ _ _ _
    have right : IsMinimum values (P.start b) (hi.val + 1) (R.within b (P.start b) (hi.val + 1)
        (Nat.le_refl _) (Nat.lt_succ_of_le (P.contains hi).1) (Nat.succ_le_of_lt (P.contains hi).2)) :=
      R.within_exact _ _ _ _ _ _
    split
    · rename_i middle
      change a.val + 1 < b.val at middle
      let first : Fin blocks := ⟨a.val + 1, by omega⟩
      let last : Fin blocks := ⟨b.val - 1, by omega⟩
      have center := R.complete_exact first last (by change a.val + 1 ≤ b.val - 1; omega)
      have leftJoin := P.adjacent a first rfl
      have rightJoin := P.adjacent last b (by change b.val - 1 + 1 = b.val; omega)
      have centerFits := Nat.le_trans (Nat.le_of_eq leftJoin)
        (Nat.le_trans center.1 (Nat.le_of_lt center.2.1))
      have merged := minimum_of_cover left center (Nat.le_of_eq leftJoin.symm)
        ⟨Nat.le_trans (Nat.le_of_lt (P.contains lo).2) (Nat.le_of_eq leftJoin), centerFits⟩
      have ends := Nat.le_trans (Nat.le_of_eq rightJoin)
        (Nat.le_of_lt (Nat.lt_succ_of_le (P.contains hi).1))
      exact minimum_of_cover merged right (Nat.le_of_eq rightJoin.symm)
        ⟨Nat.le_trans (Nat.le_of_lt (P.contains lo).2) (P.before a b diff), ends⟩
    · rename_i noMiddle
      change ¬ a.val + 1 < b.val at noMiddle
      have joined := P.adjacent a b (by omega)
      exact minimum_of_cover left right (Nat.le_of_eq joined.symm)
        ⟨Nat.le_trans (Nat.le_of_lt (P.contains lo).2) (Nat.le_of_eq joined), by
          rw [joined]
          exact Nat.le_of_lt (Nat.lt_succ_of_le (P.contains hi).1)⟩

end BlockLookups
end PaperB.StaticLookup
