module

public import PaperB.OracleContract

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
Table sizes for the static tree readers. The macro tables store logarithmically
many entries per selected node or block. The microtree tables are shared by
shape and store one entry per pair of local vertex and depth offsets.
-/

namespace PaperB.StaticLookup

open PaperB.OracleContract (L)

/-- One threshold for both the sparse macro tables and small shape tables. -/
def blockWidth (n : Nat) : Nat :=
  L n / 8 + 1

theorem blockWidth_pos (n : Nat) : 0 < blockWidth n := by
  simp [blockWidth]

/-- Each macro row is charged to a disjoint block of threshold many vertices. -/
theorem macroTable_words {n count : Nat} (disjoint : count * blockWidth n ≤ n) :
    count * L n ≤ 8 * n := by
  have widthPaysForRow : L n ≤ 8 * blockWidth n := by
    unfold blockWidth
    omega
  calc
    count * L n ≤ count * (8 * blockWidth n) := Nat.mul_le_mul_left _ widthPaysForRow
    _ = 8 * (count * blockWidth n) := by ac_rfl
    _ ≤ 8 * n := Nat.mul_le_mul_left _ disjoint

/-- The sparse table over all blocks also pays for the final partial block. -/
theorem blockSparseTable_words (n : Nat) :
    (n / blockWidth n + 1) * L n ≤ 9 * (n + 1) := by
  have full : (n / blockWidth n) * blockWidth n ≤ n :=
    Nat.div_mul_le_self _ _
  have width := macroTable_words full
  have logBound : L n ≤ n + 1 := by
    unfold L
    have smaller : Nat.log2 (n + 1) < 2 ^ Nat.log2 (n + 1) := Nat.lt_two_pow_self
    exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le smaller (Nat.log2_self_le (by omega)))
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- A shape is encoded in at most twice the threshold many bits. With one
cell per pair of local offsets, the table for all codes is still linear. -/
theorem microTable_words (n : Nat) :
    2 ^ (2 * blockWidth n) * blockWidth n ^ 2 ≤ 32 * (n + 1) := by
  let b := blockWidth n
  have widthLePow : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
  have shapeCells : b ^ 2 ≤ 2 ^ (2 * b) := by
    simpa only [Nat.pow_two, Nat.two_mul, Nat.pow_add] using
      Nat.mul_le_mul widthLePow widthLePow
  have exponent : 2 * b + 2 * b ≤ Nat.log2 (n + 1) + 5 := by
    unfold b blockWidth L
    omega
  calc
    2 ^ (2 * b) * b ^ 2 ≤ 2 ^ (2 * b) * 2 ^ (2 * b) :=
      Nat.mul_le_mul_left _ shapeCells
    _ = 2 ^ (2 * b + 2 * b) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ (Nat.log2 (n + 1) + 5) := Nat.pow_le_pow_right (by decide) exponent
    _ = 32 * 2 ^ (Nat.log2 (n + 1)) := by rw [Nat.pow_add, Nat.mul_comm]
    _ ≤ 32 * (n + 1) := Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

/-- Filling each micro table cell by scanning its local path has at most
one additional block-width factor in the total work. -/
theorem microTable_cellVisits (n : Nat) :
    2 ^ (2 * blockWidth n) * blockWidth n ^ 3 ≤ 32 * ((n + 1) * L n) := by
  have widthLeLog : blockWidth n ≤ L n := by
    have positive := PaperB.OracleContract.one_le_L n
    unfold blockWidth
    omega
  rw [Nat.pow_succ (blockWidth n) 2, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (microTable_words n) widthLeLog

end PaperB.StaticLookup
