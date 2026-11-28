module

public import PaperB.StaticSparseMinimum

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
A shared minimum table for small depth blocks. The code of a block
contains the signs of its successive unit changes. A partial block
uses only a prefix of the decoded shape.
-/

namespace PaperB.StaticLookup

/-- One sequential scan, also used to prepare the complete-block minimum. -/
def scanMinimum {n : Nat} (values : Fin n → Nat) (lo : Nat) :
    (extra : Nat) → lo + extra < n → Fin n
  | 0, bound => ⟨lo, by omega⟩
  | extra + 1, bound =>
    smallerIndex values (scanMinimum values lo extra (by omega))
      ⟨lo + extra + 1, by omega⟩

theorem scanMinimum_exact {n : Nat} (values : Fin n → Nat) (lo : Nat) :
    ∀ (extra : Nat) (bound : lo + extra < n),
      IsMinimum values lo (lo + extra + 1) (scanMinimum values lo extra bound)
  | 0, bound => by
      change IsMinimum values lo (lo + 1) ⟨lo, by omega⟩
      refine ⟨Nat.le_refl _, Nat.lt_succ_self _, ?_⟩
      intro j lower upper
      have eq : j = ⟨lo, by omega⟩ := Fin.ext (show j.val = lo by omega)
      rw [eq]
      exact Nat.le_refl _
  | extra + 1, bound => by
      have left := scanMinimum_exact values lo extra (by omega)
      have right := scanMinimum_exact values (lo + extra + 1) 0 bound
      change IsMinimum values (lo + extra + 1) (lo + extra + 1 + 1)
        ⟨lo + extra + 1, bound⟩ at right
      exact minimum_of_cover left right (Nat.le_refl _) ⟨by omega, by omega⟩

/-- The earliest sign is the least significant bit. -/
def encodeChanges : List Bool → Nat
  | [] => 0
  | bit :: rest => 2 * encodeChanges rest + bit.toNat

theorem encodeChanges_fits (changes : List Bool) : encodeChanges changes < 2 ^ changes.length := by
  induction changes with
  | nil => decide
  | cons b rest ih =>
    change 2 * encodeChanges rest + b.toNat < 2 ^ (rest.length + 1)
    rw [Nat.pow_succ, Nat.mul_two]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem encodeChanges_bit (changes : List Bool) (i : Nat) (fit : i < changes.length) :
    (encodeChanges changes).testBit i = changes[i] := by
  induction changes generalizing i with
  | nil => simp at fit
  | cons b rest ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      change decide ((2 * encodeChanges rest + b.toNat) % 2 = 1) = b
      cases b <;> simp
    | succ i =>
      rw [Nat.testBit_succ]
      change ((2 * encodeChanges rest + b.toNat) / 2).testBit i = rest[i]'(by simpa using fit)
      have div : (2 * encodeChanges rest + b.toNat) / 2 = encodeChanges rest := by
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      rw [div]
      exact ih i (by simpa using fit)

/-- Decoded depths start at the block width so no subtraction wraps within
the block. The exponentiation and bit tests occur only at construction. -/
def shapeHeight (width code : Nat) : Nat → Nat
  | 0 => width
  | i + 1 =>
    if code.testBit i then shapeHeight width code i + 1
    else shapeHeight width code i - 1

private theorem shapeHeight_lower (width code : Nat) (i : Nat) :
    width ≤ shapeHeight width code i + i := by
  induction i with
  | zero => simp [shapeHeight]
  | succ i ih =>
    rw [shapeHeight]
    split <;> omega

/-- The sequence of unit changes is the only information needed to reuse a
microtable on a block. The comparison order is invariant under the shift. -/
theorem shapeHeight_shift {n width code : Nat} (values : Fin n → Nat)
    (start : Nat) (positive : start < n) (length : Nat)
    (fits : start + length ≤ n) (small : length ≤ width)
    (unitSteps : ∀ i (_ : i + 1 < length),
      let v := values ⟨start + i, by omega⟩
      let w := values ⟨start + i + 1, by omega⟩
      if code.testBit i then w = v + 1 else v = w + 1) :
    ∀ i (_ : i < length), values ⟨start + i, by omega⟩ + width =
      values ⟨start, positive⟩ + shapeHeight width code i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have prior := ih (by omega)
    have step := unitSteps i hi
    have room := shapeHeight_lower width code i
    change values ⟨start + i + 1, by omega⟩ + width =
      values ⟨start, positive⟩ + shapeHeight width code (i + 1)
    rw [shapeHeight]
    by_cases up : code.testBit i
    · rw [ite_eq_left up] at step ⊢
      omega
    · rw [ite_eq_right up] at step ⊢
      omega

/-- One shape's height column is shared by every interval stored for it. -/
def shapeDepthColumn (b code : Nat) : Array Nat :=
  Array.ofFn (fun i : Fin b => shapeHeight b code i.val)

private theorem shapeDepthColumn_size (b code : Nat) : (shapeDepthColumn b code).size = b :=
  Array.size_ofFn

private def shapeRead (b : Nat) (depths : Array Nat) (size : depths.size = b) (i : Fin b) : Nat :=
  depths[i.val]'(size.symm ▸ i.isLt)

-- The decoder value in the table agrees at every word offset.
private theorem shapeRead_exact (b code : Nat) (i : Fin b) :
    shapeRead b (shapeDepthColumn b code) (shapeDepthColumn_size b code) i =
      shapeHeight b code i.val := by
  simp [shapeRead, shapeDepthColumn]

/-- All local interval minima of a shape, addressed by inclusive offsets.
Invalid pairs have a harmless value and are never queried. -/
def microShape (b code : Nat) : Array (Array (Fin b)) :=
  let depths := shapeDepthColumn b code
  let values := shapeRead b depths (shapeDepthColumn_size b code)
  Array.ofFn fun lo : Fin b => Array.ofFn fun hi : Fin b =>
    if fit : lo.val ≤ hi.val then scanMinimum values lo.val (hi.val - lo.val) (by omega)
    else lo

/-- One shared bank indexed by bit code, first offset and last offset. -/
def microTable (b : Nat) : Array (Array (Array (Fin b))) :=
  Array.ofFn fun code : Fin (2 ^ b) => microShape b code.val

/-- Lookup uses just the three indices. -/
def microRead {b : Nat} (table : Array (Array (Array (Fin b))))
    (code : Fin (2 ^ b)) (lo hi : Fin b)
    (codeFit : code.val < table.size) (loFit : lo.val < table[code.val].size)
    (hiFit : hi.val < table[code.val][lo.val].size) : Fin b :=
  table[code.val][lo.val][hi.val]

theorem microRead_exact {b : Nat} (code : Fin (2 ^ b)) (lo hi : Fin b) (nonempty : lo.val ≤ hi.val) :
    let result := microRead (microTable b) code lo hi
      (by simp [microTable])
      (by simp [microTable, microShape])
      (by simp [microTable, microShape])
    IsMinimum (fun i => shapeHeight b code.val i.val) lo.val (hi.val + 1) result := by
  simp only [microRead, microTable, microShape, Array.getElem_ofFn, nonempty, ↓reduceDIte]
  have result := scanMinimum_exact
    (shapeRead b (shapeDepthColumn b code.val) (shapeDepthColumn_size b code.val))
      lo.val (hi.val - lo.val) (by omega)
  obtain ⟨lower, upper, best⟩ := result
  have endEq := Nat.add_sub_of_le nonempty
  refine ⟨lower, by simpa only [endEq] using upper, ?_⟩
  intro j jLo jHi
  have localUpper : j.val < lo.val + (hi.val - lo.val) + 1 := by omega
  simpa only [shapeRead_exact] using best j jLo localUpper

/-- The same minimum lifts back to the original block, including a last
block shorter than the shared table's width. -/
theorem lift_microMinimum {n b code length : Nat} (values : Fin n → Nat)
    {start lo hi : Nat} (startFit : start < n) (fit : start + length ≤ n)
    (small : length ≤ b) (inside : hi ≤ length)
    (unitSteps : ∀ i (_ : i + 1 < length),
      let v := values ⟨start + i, by omega⟩
      let w := values ⟨start + i + 1, by omega⟩
      if code.testBit i then w = v + 1 else v = w + 1)
    {answer : Fin b} (hit : IsMinimum (fun i => shapeHeight b code i.val) lo hi answer) :
    IsMinimum values (start + lo) (start + hi) ⟨start + answer.val, by
      have := hit.2.1; omega⟩ := by
  obtain ⟨aLo, aHi, best⟩ := hit
  refine ⟨Nat.add_le_add_left aLo start, Nat.add_lt_add_left aHi start, ?_⟩
  intro j jLo jHi
  let off : Fin b := ⟨j.val - start, by omega⟩
  have jEq : j = ⟨start + off.val, by dsimp [off]; omega⟩ := Fin.ext (by dsimp [off]; omega)
  have left := shapeHeight_shift values start startFit length fit small unitSteps answer.val (by omega)
  have right := shapeHeight_shift values start startFit length fit small unitSteps off.val (by dsimp [off]; omega)
  have minLe := best off (by dsimp [off]; omega) (by dsimp [off]; omega)
  have normalized : shapeHeight b code answer.val ≤ shapeHeight b code off.val := minLe
  rw [jEq]
  omega

/-- Encode the order of consecutive values in one block. The final
partial block contributes only the signs that are present. -/
def blockShape {n b : Nat} (values : Fin n → Nat) (start length : Nat)
    (fit : start + length ≤ n) (small : length ≤ b) : Fin (2 ^ b) :=
  let changes := List.ofFn fun i : Fin (length - 1) =>
    decide (values ⟨start + i.val, by omega⟩ < values ⟨start + i.val + 1, by omega⟩)
  have bound := encodeChanges_fits changes
  ⟨encodeChanges changes, Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by
    change (List.ofFn _).length ≤ b
    rw [List.length_ofFn]
    omega))⟩

theorem blockShape_matches {n b : Nat} (values : Fin n → Nat) (start length : Nat)
    (fit : start + length ≤ n) (small : length ≤ b)
    (steps : ∀ i (_ : i + 1 < length),
      let v := values ⟨start + i, by omega⟩
      let w := values ⟨start + i + 1, by omega⟩
      w = v + 1 ∨ v = w + 1) :
    ∀ i (_ : i + 1 < length),
      let v := values ⟨start + i, by omega⟩
      let w := values ⟨start + i + 1, by omega⟩
      if (blockShape values start length fit small).val.testBit i then w = v + 1 else v = w + 1 := by
  intro i hi
  unfold blockShape
  dsimp only
  rw [encodeChanges_bit (fit := by rw [List.length_ofFn]; omega), List.getElem_ofFn]
  have directions := steps i hi
  dsimp only at directions
  split
  · rename_i rising
    have lt := of_decide_eq_true rising
    change values ⟨start + i, by omega⟩ < values ⟨start + i + 1, by omega⟩ at lt
    exact directions.resolve_right (fun fall => by omega)
  · rename_i falling
    have notLt : ¬ values ⟨start + i, by omega⟩ < values ⟨start + i + 1, by omega⟩ :=
      fun lt => falling (decide_eq_true lt)
    exact directions.resolve_left (fun rise => by omega)

/-- Budget for the entries of the shared minimum bank. Temporary decoded
heights use a single additional width-sized row. -/
theorem micro_table_entries_bound (n : Nat) :
    2 ^ blockWidth n * blockWidth n ^ 2 ≤ 32 * (n + 1) := by
  have powers := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2)
    (show blockWidth n ≤ 2 * blockWidth n by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ powers) (microTable_words n)

end PaperB.StaticLookup
