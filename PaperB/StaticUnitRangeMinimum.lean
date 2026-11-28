module

public import PaperB.StaticBlockMinimum
public import PaperB.StaticMicroMinimum

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-!
The static minimum index for a unit-step depth array. This combines the
shared shape bank, the block minima, and the sparse sparse table. The
column constructors here are executable array definitions.
-/

namespace PaperB.StaticLookup

/-- A positive-width partition; the last block can have fewer positions. -/
def blockCount (n width : Nat) : Nat := (n - 1) / width + 1

private theorem uniform_start_lt {n width : Nat} (positive : 0 < width) (nonzero : 0 < n)
    (b : Fin (blockCount n width)) : b.val * width < n := by
  have smaller : b.val ≤ (n - 1) / width := Nat.le_of_lt_succ b.isLt
  have bound := (Nat.le_div_iff_mul_le positive).mp smaller
  omega

private theorem uniform_owner_fits {n width : Nat} (x : Fin n) :
    x.val / width < blockCount n width := by
  have bound : x.val ≤ n - 1 := by have := x.isLt; omega
  exact Nat.lt_succ_of_le (Nat.div_le_div_right bound)

private theorem uniform_stop_eq_of_next {n width : Nat} (positive : 0 < width) (nonzero : 0 < n)
    {a b : Fin (blockCount n width)} (next : a.val + 1 = b.val) :
    min ((a.val + 1) * width) n = b.val * width := by
  rw [next, Nat.min_eq_left (Nat.le_of_lt (uniform_start_lt positive nonzero b))]

/-- Explicit columns avoid multiplication and division at query time. -/
def uniformPartition (n width : Nat) (positive : 0 < width) (nonzero : 0 < n) :
    BlockPartition n (blockCount n width) :=
  let starts := Array.ofFn (fun b : Fin (blockCount n width) => b.val * width)
  let stops := Array.ofFn (fun b : Fin (blockCount n width) => min ((b.val + 1) * width) n)
  let owners := Array.ofFn (fun x : Fin n => (⟨x.val / width, uniform_owner_fits x⟩ : Fin (blockCount n width)))
  { start := fun b => starts[b.val]'(by simp only [starts, Array.size_ofFn]; exact b.isLt)
    stop := fun b => stops[b.val]'(by simp only [stops, Array.size_ofFn]; exact b.isLt)
    owner := fun x => owners[x.val]'(by simp only [owners, Array.size_ofFn]; exact x.isLt)
    nonempty := by
      intro b
      simp only [starts, stops, Array.getElem_ofFn]
      have first := uniform_start_lt positive nonzero b
      have second : b.val * width < (b.val + 1) * width := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) positive
      omega
    fits := by
      intro b
      simp only [stops, Array.getElem_ofFn]
      exact Nat.min_le_right _ _
    contains := by
      intro x
      simp only [starts, stops, owners, Array.getElem_ofFn, Fin.val_mk]
      have left := Nat.div_mul_le_self x.val width
      have right : x.val < (x.val / width + 1) * width :=
        (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self (x.val / width))
      have fit := x.isLt
      omega
    before := by
      intro a b earlier
      simp only [starts, stops, Array.getElem_ofFn]
      have bound : (a.val + 1) * width ≤ b.val * width :=
        Nat.mul_le_mul_right width (Nat.succ_le_of_lt earlier)
      exact Nat.le_trans (Nat.min_le_left _ _) bound
    adjacent := by
      intro a b next
      simp only [starts, stops, Array.getElem_ofFn]
      exact uniform_stop_eq_of_next positive nonzero next }

private theorem uniform_length_le (n width : Nat) (positive : 0 < width) (nonzero : 0 < n)
    (b : Fin (blockCount n width)) :
    let P := uniformPartition n width positive nonzero
    P.stop b - P.start b ≤ width := by
  simp only [uniformPartition, Array.getElem_ofFn]
  rw [Nat.add_mul, Nat.one_mul]
  have := Nat.min_le_left (b.val * width + width) n
  omega

/-- Consecutive depth entries differ by exactly one. -/
def UnitSteps {n : Nat} (values : Fin n → Nat) : Prop :=
  ∀ i (_ : i + 1 < n),
    let v := values ⟨i, by omega⟩
    let w := values ⟨i + 1, by omega⟩
    w = v + 1 ∨ v = w + 1

private theorem block_unit_steps {n : Nat} {values : Fin n → Nat} (steps : UnitSteps values)
    {start length : Nat} (fits : start + length ≤ n) :
    ∀ i (_ : i + 1 < length),
      let v := values ⟨start + i, by omega⟩
      let w := values ⟨start + i + 1, by omega⟩
      w = v + 1 ∨ v = w + 1 := by
  intro i hi
  exact steps (start + i) (by omega)

private def blockShapeColumn {n B width : Nat} (values : Fin n → Nat) (P : BlockPartition n B)
    (small : ∀ b, P.stop b - P.start b ≤ width) : Array (Fin (2 ^ width)) :=
  Array.ofFn fun b : Fin B =>
    blockShape values (P.start b) (P.stop b - P.start b)
      (by have := P.nonempty b; have := P.fits b; omega) (small b)

private def blockMinColumn {n B : Nat} (values : Fin n → Nat) (P : BlockPartition n B) :
    Array (Fin n) :=
  Array.ofFn fun b : Fin B =>
    scanMinimum values (P.start b) (P.stop b - P.start b - 1)
      (by have := P.nonempty b; have := P.fits b; omega)

private theorem floorLog_le_of_le {a b : Nat} (positive : 0 < a) (le : a ≤ b) :
    a.log2 ≤ b.log2 :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) le)

/-- The complete array reader. This definition shares each shape table
and each full-block minimum across every query of the index. -/
def buildUnitReader {n : Nat} (values : Fin n → Nat) (steps : UnitSteps values) (positive : 0 < n) :
    BlockLookups values (uniformPartition n (blockWidth n) (blockWidth_pos n) positive) :=
  let width := blockWidth n
  let B := blockCount n width
  let P := uniformPartition n width (blockWidth_pos n) positive
  let small : ∀ b : Fin B, P.stop b - P.start b ≤ width :=
    uniform_length_le n width (blockWidth_pos n) positive
  let shapes := blockShapeColumn values P small
  let mins := blockMinColumn values P
  let minAt : Fin B → Fin n := fun b => mins[b.val]'(by
    change b.val < (Array.ofFn _).size
    simpa only [Array.size_ofFn] using b.isLt)
  let blockVal : Fin B → Nat := fun b => values (minAt b)
  let sparse := SparseMinimumTable.build blockVal (Nat.log2 (B + 1))
  let logs := Array.ofFn (fun i : Fin (B + 1) => i.val.log2)
  let micro := microTable width
  let getCode (b : Fin B) := shapes[b.val]'(by
    change b.val < (Array.ofFn _).size
    simpa only [Array.size_ofFn] using b.isLt)
  let localRead (b : Fin B) (lo hi : Nat) (lower : P.start b ≤ lo)
      (ne : lo < hi) (upper : hi ≤ P.stop b) : {i // IsMinimum values lo hi i} :=
    let len := P.stop b - P.start b
    have narrow : len ≤ width := small b
    let offA : Fin width := ⟨lo - P.start b, by dsimp [len] at narrow; omega⟩
    let offB : Fin width := ⟨hi - P.start b - 1, by dsimp [len] at narrow; omega⟩
    let code := getCode b
    let result := microRead micro code offA offB
      (by simp [micro, microTable])
      (by simp [micro, microTable, microShape])
      (by simp [micro, microTable, microShape])
    have codeEq : code = blockShape values (P.start b) len
        (by dsimp [len]; have := P.fits b; omega) narrow := by
      simp only [code, getCode, shapes, blockShapeColumn, Array.getElem_ofFn, Fin.eta]
      rfl
    have hit : IsMinimum (fun i => shapeHeight width code.val i.val)
        offA.val (offB.val + 1) result :=
      microRead_exact code offA offB (by dsimp [offA, offB]; omega)
    have fit : P.start b + len ≤ n := by dsimp [len]; have := P.fits b; omega
    have flags := blockShape_matches values (P.start b) len fit narrow (block_unit_steps steps fit)
    have exactFlags : ∀ i (_ : i + 1 < len),
        let v := values ⟨P.start b + i, by omega⟩
        let w := values ⟨P.start b + i + 1, by omega⟩
        if code.val.testBit i then w = v + 1 else v = w + 1 := by
      rw [codeEq]
      exact flags
    have within : offB.val + 1 ≤ len := by dsimp [offB, len]; omega
    have win := lift_microMinimum values (Nat.lt_of_lt_of_le (P.nonempty b) (P.fits b))
      fit narrow within exactFlags hit
    have loEq : P.start b + offA.val = lo := by dsimp [offA]; omega
    have hiEq : P.start b + (offB.val + 1) = hi := by dsimp [offB]; omega
    ⟨⟨P.start b + result.val, by have := hit.2.1; dsimp [offB] at this; have := P.fits b; omega⟩, by
      obtain ⟨winLo, winHi, winMin⟩ := win
      exact ⟨Nat.le_trans (Nat.le_of_eq loEq.symm) winLo,
        Nat.lt_of_lt_of_le winHi (Nat.le_of_eq hiEq), fun j jLo jHi =>
          winMin j (Nat.le_trans (Nat.le_of_eq loEq) jLo)
            (Nat.lt_of_lt_of_le jHi (Nat.le_of_eq hiEq.symm))⟩⟩
  let fullRead (a b : Fin B) (ordered : a.val ≤ b.val) : Fin n :=
    let span := b.val + 1 - a.val
    let levelValue := logs[span]'(by
      change span < (Array.ofFn _).size
      rw [Array.size_ofFn]
      have := b.isLt
      dsimp [span]
      omega)
    have logged : levelValue = span.log2 := by simp [levelValue, logs]
    have spanPos : 0 < span := by dsimp [span]; omega
    have spanFits : span ≤ B + 1 := by have := b.isLt; dsimp [span]; omega
    let level : Fin (Nat.log2 (B + 1) + 1) :=
      ⟨levelValue, by rw [logged]; exact Nat.lt_succ_of_le (floorLog_le_of_le spanPos spanFits)⟩
    minAt (sparse.query a.val (b.val + 1) (by have := b.isLt; omega) (by omega) level logged)
  { within := fun b lo hi lower ne upper => (localRead b lo hi lower ne upper).val
    within_exact := fun b lo hi lower ne upper => (localRead b lo hi lower ne upper).property
    complete := fullRead
    complete_exact := by
      intro a b ordered
      have blockExact (d : Fin B) : IsMinimum values (P.start d) (P.stop d) (minAt d) := by
        have nonempty := P.nonempty d
        have result := scanMinimum_exact values (P.start d) (P.stop d - P.start d - 1)
          (by have := P.fits d; omega)
        have endEq : P.start d + (P.stop d - P.start d - 1) + 1 = P.stop d := by omega
        obtain ⟨lo, hi, best⟩ := result
        have readEq : minAt d = scanMinimum values (P.start d) (P.stop d - P.start d - 1)
            (by have := P.fits d; omega) := by
          simp only [minAt, mins, blockMinColumn, Array.getElem_ofFn, Fin.eta]
        rw [readEq]
        refine ⟨lo, ?_, ?_⟩
        · exact Nat.lt_of_lt_of_le hi (Nat.le_of_eq endEq)
        · intro j lower upper
          apply best j lower
          rw [endEq]
          exact upper
      apply P.lift_blocks values minAt blockExact
      apply SparseMinimumTable.query_exact }

/-- The assembled array reader returns an exact minimum for every
nonempty interval with inclusive endpoints. -/
theorem unitRangeMinimum_exact {n : Nat} (values : Fin n → Nat) (steps : UnitSteps values)
    (positive : 0 < n) (lo hi : Fin n) (ordered : lo.val ≤ hi.val) :
    IsMinimum values lo.val (hi.val + 1) ((buildUnitReader values steps positive).query lo hi ordered) :=
  BlockLookups.query_exact _ _ _ ordered

end PaperB.StaticLookup
