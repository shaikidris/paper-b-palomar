module

public import PaperB.StaticLookupBudget

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
Executable rows for the sparse table over complete blocks of an Euler
depth array. A query uses two overlapping intervals of the same
power-of-two length. The shared log and power columns supply that length.
-/

namespace PaperB.StaticLookup

/-- The reported index is part of the answer, including in a tie. -/
def IsMinimum {n : Nat} (values : Fin n → Nat) (lo hi : Nat) (index : Fin n) : Prop :=
  lo ≤ index.val ∧ index.val < hi ∧
    ∀ j : Fin n, lo ≤ j.val → j.val < hi → values index ≤ values j

def smallerIndex {n : Nat} (values : Fin n → Nat) (x y : Fin n) : Fin n :=
  if values x ≤ values y then x else y

private theorem smallerIndex_of_side {n : Nat} (values : Fin n → Nat) (x y : Fin n) :
    smallerIndex values x y = x ∨ smallerIndex values x y = y := by
  unfold smallerIndex
  split <;> simp

private theorem smallerIndex_le_left {n : Nat} (values : Fin n → Nat) (x y : Fin n) :
    values (smallerIndex values x y) ≤ values x := by
  unfold smallerIndex
  split <;> omega

private theorem smallerIndex_le_right {n : Nat} (values : Fin n → Nat) (x y : Fin n) :
    values (smallerIndex values x y) ≤ values y := by
  unfold smallerIndex
  split <;> omega

/-- If two stored ranges cover a query, compare their two minima. -/
theorem minimum_of_cover {n : Nat} {values : Fin n → Nat}
    {lo midA midB hi : Nat} {left right : Fin n}
    (first : IsMinimum values lo midA left) (last : IsMinimum values midB hi right)
    (overlap : midB ≤ midA) (outer : lo ≤ midB ∧ midA ≤ hi) :
    IsMinimum values lo hi (smallerIndex values left right) := by
  obtain ⟨inLo, inFirst, firstMin⟩ := first
  obtain ⟨inLast, inHi, lastMin⟩ := last
  have inRange : lo ≤ (smallerIndex values left right).val ∧ (smallerIndex values left right).val < hi := by
    rcases smallerIndex_of_side values left right with eq | eq <;> rw [eq] <;> omega
  refine ⟨inRange.1, inRange.2, ?_⟩
  intro j jLo jHi
  by_cases near : j.val < midA
  · exact Nat.le_trans (smallerIndex_le_left _ _ _) (firstMin j jLo near)
  · exact Nat.le_trans (smallerIndex_le_right _ _ _) (lastMin j (by omega) jHi)

/-- Each width uses one contiguous row. Only starts whose interval fits
carry a minimum guarantee. -/
structure SparseMinimumRow {n : Nat} (values : Fin n → Nat) (width : Nat) where
  entries : Array (Fin n)
  size_eq : entries.size = n
  valid : ∀ j : Fin n, j.val + width ≤ n →
    IsMinimum values j.val (j.val + width) (entries[j.val]'(size_eq.symm ▸ j.isLt))

namespace SparseMinimumRow

variable {n : Nat} {values : Fin n → Nat} {width : Nat}

def atStart (row : SparseMinimumRow values width) (start : Fin n) : Fin n :=
  row.entries[start.val]'(row.size_eq.symm ▸ start.isLt)

/-- Width-one initialization is one write per element. -/
def singleton (values : Fin n → Nat) : SparseMinimumRow values 1 where
  entries := Array.ofFn id
  size_eq := Array.size_ofFn
  valid := by
    intro j _
    simp only [Array.getElem_ofFn, id_eq]
    refine ⟨Nat.le_refl _, Nat.lt_succ_self j.val, ?_⟩
    intro k a b
    have equal : k = j := Fin.ext (by omega)
    rw [equal]
    exact Nat.le_refl _

/-- Build a width-doubled row from just the preceding row. Each valid
entry compares the minimum at its start and the minimum one width later. -/
def double (row : SparseMinimumRow values width) (positive : 0 < width) :
    SparseMinimumRow values (width + width) where
  entries := Array.ofFn fun start : Fin n =>
    if h : start.val + width < n then
      smallerIndex values (row.atStart start) (row.atStart ⟨start.val + width, h⟩)
    else row.atStart start
  size_eq := Array.size_ofFn
  valid := by
    intro start fits
    rw [Array.getElem_ofFn]
    have rightFits : start.val + width < n := by omega
    simp only [rightFits, ↓reduceDIte, Fin.eta]
    have first := row.valid start (by omega)
    have last := row.valid ⟨start.val + width, rightFits⟩ (by dsimp; omega)
    change IsMinimum values (start.val + width) (start.val + width + width)
      (row.atStart ⟨start.val + width, rightFits⟩) at last
    rw [Nat.add_assoc] at last
    exact minimum_of_cover first last (Nat.le_refl _) ⟨by omega, by omega⟩

/-- Read the two table entries at the left and right boundaries. Index
computations require only additions and bounded subtraction. -/
def queryOverlap (row : SparseMinimumRow values width) (lo hi : Nat)
    (fit : hi ≤ n) (widthPos : 0 < width) (nonempty : lo + width ≤ hi) : Fin n :=
  smallerIndex values
    (row.atStart ⟨lo, by omega⟩)
    (row.atStart ⟨hi - width, by omega⟩)

/-- A row of the greatest power of two no larger than the range length is
sufficient for any nonempty interval. -/
theorem queryOverlap_exact (row : SparseMinimumRow values width) (lo hi : Nat)
    (fit : hi ≤ n) (widthPos : 0 < width) (nonempty : lo + width ≤ hi)
    (covers : hi ≤ lo + width + width) :
    IsMinimum values lo hi (queryOverlap row lo hi fit widthPos nonempty) := by
  have leftFit : lo < n := by omega
  have rightFit : hi - width < n := by omega
  have left := row.valid ⟨lo, leftFit⟩ (by dsimp; omega)
  change IsMinimum values lo (lo + width) (row.atStart ⟨lo, leftFit⟩) at left
  have right := row.valid ⟨hi - width, rightFit⟩ (by dsimp; omega)
  change IsMinimum values (hi - width) (hi - width + width)
    (row.atStart ⟨hi - width, rightFit⟩) at right
  rw [show hi - width + width = hi by omega] at right
  exact minimum_of_cover left right (by omega) ⟨by omega, nonempty⟩

end SparseMinimumRow

/-- Levels are retained in increasing order. Each record holds its power of
two and the corresponding contiguous row. -/
structure SparseMinimumTable {n : Nat} (values : Fin n → Nat) (height : Nat) where
  rows : Array (Σ w, SparseMinimumRow values w)
  size_eq : rows.size = height
  width_eq : ∀ l : Fin height, (rows[l.val]'(size_eq.symm ▸ l.isLt)).1 = 2 ^ l.val

namespace SparseMinimumTable

variable {n : Nat} {values : Fin n → Nat} {height : Nat}

def atLevel (table : SparseMinimumTable values height) (l : Fin height) :
    Σ w, SparseMinimumRow values w :=
  table.rows[l.val]'(table.size_eq.symm ▸ l.isLt)

private def seed (values : Fin n → Nat) : SparseMinimumTable values 1 where
  rows := #[⟨1, SparseMinimumRow.singleton values⟩]
  size_eq := rfl
  width_eq := by intro e; simp

private def extend (table : SparseMinimumTable values (height + 1)) :
    SparseMinimumTable values (height + 2) :=
  let prev := table.atLevel ⟨height, Nat.lt_succ_self _⟩
  have prevWidth : prev.1 = 2 ^ height := table.width_eq _
  let row := prev.2.double (by rw [prevWidth]; exact Nat.pow_pos (by decide))
  { rows := table.rows.push ⟨prev.1 + prev.1, row⟩
    size_eq := by rw [Array.size_push, table.size_eq]
    width_eq := by
      intro e
      by_cases old : e.val < table.rows.size
      · rw [Array.getElem_push_lt old]
        exact table.width_eq ⟨e.val, table.size_eq ▸ old⟩
      · have last : e.val = table.rows.size := by
          have lt := e.isLt
          rw [table.size_eq] at old ⊢
          omega
        rw [Array.getElem_push, dite_eq_right old]
        change prev.1 + prev.1 = 2 ^ e.val
        rw [prevWidth, last, table.size_eq, Nat.pow_succ, Nat.mul_two] }

/-- Build every row from the preceding retained row. The parameter excludes
the seed row, so all intermediate tables have a last row. -/
def build (values : Fin n → Nat) : (extra : Nat) → SparseMinimumTable values (extra + 1)
  | 0 => seed values
  | extra + 1 => (build values extra).extend

/-- The rectangular macro payload has one power word and `n` entries per
row. A packed implementation can also keep a row base per level within
the same bound after increasing the constant. -/
theorem macro_payload_bound (table : SparseMinimumTable values height) (length : Nat)
    (blocks : n ≤ length / blockWidth length + 1)
    (levels : height ≤ PaperB.OracleContract.L length) :
    table.rows.size * (n + 1) ≤ 18 * (length + 1) := by
  let cap := length / blockWidth length + 1
  have positive : 1 ≤ cap := Nat.succ_le_succ (Nat.zero_le _)
  have cols : n + 1 ≤ 2 * cap := by
    rw [Nat.two_mul]
    exact Nat.add_le_add blocks positive
  rw [table.size_eq]
  calc
    height * (n + 1) ≤ PaperB.OracleContract.L length * (2 * cap) := Nat.mul_le_mul levels cols
    _ = 2 * (cap * PaperB.OracleContract.L length) := by ac_rfl
    _ ≤ 18 * (length + 1) := by
      have budget := blockSparseTable_words length
      change cap * PaperB.OracleContract.L length ≤ 9 * (length + 1) at budget
      omega

/-- The floor-log lookup supplies the level, and reading that row supplies
the width. The query accesses two entries in the row. -/
def query (table : SparseMinimumTable values height) (lo hi : Nat)
    (fit : hi ≤ n) (nonempty : lo < hi)
    (level : Fin height) (logCorrect : level.val = (hi - lo).log2) : Fin n :=
  let row := table.atLevel level
  have widthPow : row.1 = 2 ^ (hi - lo).log2 :=
    (table.width_eq level).trans (congrArg (2 ^ ·) logCorrect)
  have positive : 0 < row.1 := by rw [widthPow]; exact Nat.pow_pos (by decide)
  have enough : lo + row.1 ≤ hi := by
    rw [widthPow]
    have := Nat.log2_self_le (show hi - lo ≠ 0 by omega)
    omega
  row.2.queryOverlap lo hi fit positive enough

theorem query_exact (table : SparseMinimumTable values height) (lo hi : Nat)
    (fit : hi ≤ n) (nonempty : lo < hi)
    (level : Fin height) (logCorrect : level.val = (hi - lo).log2) :
    IsMinimum values lo hi (table.query lo hi fit nonempty level logCorrect) := by
  unfold query
  dsimp only
  apply SparseMinimumRow.queryOverlap_exact
  rw [show (table.atLevel level).1 = 2 ^ level.val from table.width_eq _, logCorrect]
  have bound := Nat.lt_log2_self (n := hi - lo)
  rw [Nat.pow_succ, Nat.mul_two] at bound
  omega

end SparseMinimumTable
end PaperB.StaticLookup
