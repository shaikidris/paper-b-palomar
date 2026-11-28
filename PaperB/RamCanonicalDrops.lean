module

public import PaperB.RamEndpointScan
public import PaperB.RamForestColumns
public import PaperB.StaticBirthDepth

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamCanonicalDrops

open LabelledQuotient
open RetainedProperLoss (encodeBackPair backPairFields)
open _root_.EX24.PreStep (CanonNode boundedJumpParent)
open RamEndpointRows (Row nextRow missing)
open RamEndpointScan (reference reference_zero reference_step)

noncomputable section

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat} {F : JumpForest}
variable {valid : ValidJumpForest F}
local notation "G" => buildProperLossForest H rank

/-- Numbering used by the packed forest, with the physical root at zero. -/
structure Numbering (H : LabelledQuotient) (rank : Fin H.vertexCount → Nat)
    (F : JumpForest) (valid : ValidJumpForest F) where
  image : Fin F.size → CanonNode H rank
  injective : Function.Injective image
  onto : Function.Surjective image
  positive : 0 < F.size
  root : image ⟨0, positive⟩ = (buildProperLossForest H rank).rootNode
  parent : ∀ a, image (boundedJumpParent valid a) = (buildProperLossForest H rank).parent (image a)
  depth : ∀ a, F.depthOf a.val = (buildProperLossForest H rank).depth (image a)

def Numbering.packed (D : Numbering H rank F valid) (v : CanonNode H rank) : Fin F.size :=
  Classical.choose (D.onto v)

@[simp] theorem Numbering.image_packed (D : Numbering H rank F valid) (v : CanonNode H rank) :
    D.image (D.packed v) = v := Classical.choose_spec (D.onto v)

@[simp] theorem Numbering.packed_image (D : Numbering H rank F valid) (a : Fin F.size) :
    D.packed (D.image a) = a := D.injective (D.image_packed _)

@[simp] theorem Numbering.packed_root (D : Numbering H rank F valid) :
    D.packed (G).rootNode = ⟨0, D.positive⟩ := by rw [← D.root, D.packed_image]

theorem Numbering.packed_parent (D : Numbering H rank F valid) (v : CanonNode H rank) :
    boundedJumpParent valid (D.packed v) = D.packed ((G).parent v) := by
  apply D.injective
  rw [D.parent, D.image_packed, D.image_packed]

theorem Numbering.packed_depth (D : Numbering H rank F valid) (v : CanonNode H rank) :
    F.depthOf (D.packed v).val = (G).depth v := by rw [D.depth, D.image_packed]

theorem Numbering.depth_fits (D : Numbering H rank F valid) (v : CanonNode H rank) :
    (G).depth v < F.size := by
  obtain ⟨_, inv⟩ := valid.exists_forestInvariant
  rw [← D.packed_depth]
  exact Nat.lt_of_le_of_lt (inv.depthOf_le_self (D.packed v).isLt) (D.packed v).isLt

def Numbering.key (D : Numbering H rank F valid) (i : Nat) : Option (CutPair H) :=
  if h : i < F.size then (G).nodeKey? (D.image ⟨i, h⟩) else none

def Numbering.left (D : Numbering H rank F valid) (i : Nat) : Nat := (encodeBackPair (D.key i)).1

def Numbering.right (D : Numbering H rank F valid) (i : Nat) : Nat := (encodeBackPair (D.key i)).2

@[simp] theorem Numbering.key_val (D : Numbering H rank F valid) (i : Fin F.size) :
    D.key i.val = (G).nodeKey? (D.image i) := by
  unfold Numbering.key
  rw [dite_eq_left i.isLt]

def Numbering.row (D : Numbering H rank F valid) (v : CanonNode H rank) : Row :=
  reference F valid D.left D.right (D.packed v).val

def slotBirth (key : Option (CutPair H)) (row : Row) (s : Fin H.vertexCount) : Nat :=
  if s.val + 1 = (encodeBackPair key).1 then row.birthLeft else row.birthRight

def Numbering.birth (D : Numbering H rank F valid) (s : Fin H.vertexCount) (v : CanonNode H rank) : Nat :=
  slotBirth ((G).nodeKey? v) (D.row v) s

private def hasEndpoint (key : Option (CutPair H)) (s : Fin H.vertexCount) : Prop :=
  match key with
  | none => False
  | some cut => cut.Mem s

private instance (key : Option (CutPair H)) (s : Fin H.vertexCount) : Decidable (hasEndpoint key s) := by
  cases key with
  | none => exact isFalse id
  | some cut => exact inferInstanceAs (Decidable (s = cut.fst ∨ s = cut.snd))

private theorem carries_eq (v : CanonNode H rank) (s : Fin H.vertexCount) :
    Carries G s v ↔ hasEndpoint ((G).nodeKey? v) s := by
  cases key : (G).nodeKey? v with
  | none => simp [Carries, key, hasEndpoint]
  | some cut => simp [Carries, key, hasEndpoint]

private def encodedRow (top depth : Nat) (child parent : Option (CutPair H)) (old : Row) : Row :=
  nextRow top depth (encodeBackPair child).1 (encodeBackPair child).2
    (encodeBackPair parent).1 (encodeBackPair parent).2 old.birthLeft old.birthRight

private theorem slotBirth_left (key : CutPair H) (row : Row) :
    slotBirth (some key) row key.fst = row.birthLeft := by
  simp [slotBirth, encodeBackPair, backPairFields, OptionalFinPair.encode]

private theorem slotBirth_right (key : CutPair H) (row : Row) :
    slotBirth (some key) row key.snd = row.birthRight := by
  simp [slotBirth, encodeBackPair, backPairFields, OptionalFinPair.encode, Fin.val_inj, key.ne.symm]

set_option linter.unusedSimpArgs false in
private theorem inherited {cut : CutPair H} {s : Fin H.vertexCount} (mem : cut.Mem s)
    (top depth : Nat) (parent : Option (CutPair H)) (old : Row) :
    slotBirth (some cut) (encodedRow top depth (some cut) parent old) s =
      if hasEndpoint parent s then slotBirth parent old s else depth := by
  have ner : cut.snd ≠ cut.fst := cut.ne.symm
  rcases mem with eq | eq <;> subst s <;> cases parent <;>
    simp [slotBirth, encodedRow, nextRow, encodeBackPair, backPairFields, OptionalFinPair.encode,
      hasEndpoint, CutPair.Mem, Fin.val_inj, ner]
  all_goals
    split <;> simp_all

private theorem Numbering.row_root (D : Numbering H rank F valid) : D.row (G).rootNode = missing F.size := by
  simp [Numbering.row, reference_zero]

private theorem Numbering.row_step (D : Numbering H rank F valid) {v : CanonNode H rank} {cut : CutPair H}
    (key : (G).nodeKey? v = some cut) :
    D.row v = encodedRow F.size ((G).depth v) (some cut) ((G).nodeKey? ((G).parent v)) (D.row ((G).parent v)) := by
  have pos : 0 < (D.packed v).val := by
    by_cases zero : (D.packed v).val = 0
    · have eq : D.packed v = ⟨0, D.positive⟩ := Fin.ext zero
      have root : v = (G).rootNode := by rw [← D.root, ← eq, D.image_packed]
      rw [root, buildProperLossForest_nodeKey?_root] at key
      cases key
    · omega
  have parentVal : F.parentOf (D.packed v).val = (D.packed ((G).parent v)).val :=
    congrArg Fin.val (D.packed_parent v)
  unfold Numbering.row
  rw [reference_step F valid D.left D.right pos (D.packed v).isLt, D.packed_depth]
  rw [parentVal]
  simp [encodedRow, Numbering.left, Numbering.right, key]

/-- A birth word stored under the canonical number inherits the value
    for the same endpoint, regardless of which parent slot carries it. -/
theorem Numbering.birthDepths (D : Numbering H rank F valid) (s : Fin H.vertexCount) :
    BirthDepths (G).parent (G).depth (Carries G s) (D.birth s) := by
  constructor
  · rintro u ⟨cut, key, mem⟩ fresh
    have absent : ¬ hasEndpoint ((G).nodeKey? ((G).parent u)) s := fun h => fresh ((carries_eq _ _).2 h)
    unfold Numbering.birth
    rw [key, D.row_step key, inherited mem, ite_eq_right absent]
  · rintro u ⟨cut, key, mem⟩ old
    have present : hasEndpoint ((G).nodeKey? ((G).parent u)) s := (carries_eq _ _).1 old
    unfold Numbering.birth
    rw [key, D.row_step key, inherited mem, ite_eq_left present]

set_option linter.unusedSimpArgs false in
private theorem encoded_drops (top depth : Nat) (child parent : CutPair H) (old : Row) :
    let r := encodedRow top depth (some child) (some parent) old
    r.dropLeft = (if child.Mem parent.fst then top else old.birthLeft) ∧
    r.dropRight = (if child.Mem parent.snd then top else old.birthRight) := by
  constructor
  · by_cases l : parent.fst = child.fst <;> by_cases r : parent.fst = child.snd <;>
      simp [encodedRow, nextRow, encodeBackPair, backPairFields, OptionalFinPair.encode, CutPair.Mem, Fin.val_inj, l, r]
  · by_cases l : parent.snd = child.fst <;> by_cases r : parent.snd = child.snd <;>
      simp [encodedRow, nextRow, encodeBackPair, backPairFields, OptionalFinPair.encode, CutPair.Mem, Fin.val_inj, l, r]

private theorem root_of_no_key {v : CanonNode H rank} (key : (G).nodeKey? v = none) :
    v = (G).rootNode := buildProperLossForest_nodeKey?_inj H rank
  (key.trans (buildProperLossForest_nodeKey?_root H rank).symm)

/-- Both drop records agree with the paper, even when both slots of the
    same parent disappear on one edge. The record position is the
    physical parent's slot, so the packed key gives the endpoint ID. -/
theorem Numbering.drop_slots (D : Numbering H rank F valid) {v : CanonNode H rank}
    {cut : CutPair H} (parent : (G).nodeKey? ((G).parent v) = some cut) :
    (D.row v).dropLeft = (if Carries G cut.fst v then F.size else D.birth cut.fst ((G).parent v)) ∧
    (D.row v).dropRight = (if Carries G cut.snd v then F.size else D.birth cut.snd ((G).parent v)) := by
  cases child : (G).nodeKey? v with
  | none =>
    have root : v = (G).rootNode := root_of_no_key child
    rw [root, buildProperLossForest_parent_root, buildProperLossForest_nodeKey?_root] at parent
    cases parent
  | some rowKey =>
    have left : Carries G cut.fst v ↔ rowKey.Mem cut.fst := by rw [carries_eq, child]; rfl
    have right : Carries G cut.snd v ↔ rowKey.Mem cut.snd := by rw [carries_eq, child]; rfl
    have birthLeft : D.birth cut.fst ((G).parent v) = (D.row ((G).parent v)).birthLeft := by
      unfold Numbering.birth
      rw [parent, slotBirth_left]
    have birthRight : D.birth cut.snd ((G).parent v) = (D.row ((G).parent v)).birthRight := by
      unfold Numbering.birth
      rw [parent, slotBirth_right]
    rw [D.row_step child, parent]
    simpa only [left, right, birthLeft, birthRight] using
      (encoded_drops F.size ((G).depth v) rowKey cut (D.row ((G).parent v)))

theorem Numbering.weight_is_min (D : Numbering H rank F valid) (v : CanonNode H rank) :
    (D.row v).weight = min (D.row v).dropLeft (D.row v).dropRight := by
  cases key : (G).nodeKey? v with
  | none => rw [root_of_no_key key, D.row_root]; simp [missing]
  | some cut => rw [D.row_step key]; rfl

/-- The word supplied to the drop range minimum is the canonical edge
    weight. Edges from the dummy root have the sentinel value. -/
theorem Numbering.weight (D : Numbering H rank F valid) (v : CanonNode H rank) :
    (D.row v).weight = dropWeight G D.birth F.size v := by
  cases parent : (G).nodeKey? ((G).parent v) with
  | none =>
    cases child : (G).nodeKey? v with
    | none =>
      have root : v = (G).rootNode := root_of_no_key child
      have value : (D.row v).weight = F.size := by rw [root, D.row_root]; rfl
      rw [value]
      unfold dropWeight
      rw [parent]
    | some cut =>
      rw [D.row_step child, parent, root_of_no_key parent, D.row_root]
      unfold dropWeight
      rw [parent]
      simp [encodedRow, nextRow, encodeBackPair, backPairFields, OptionalFinPair.encode, missing]
  | some cut =>
    have saved := D.drop_slots parent
    rw [D.weight_is_min, saved.1, saved.2]
    unfold dropWeight
    rw [parent]
    rfl

/-- The original packed edge weights can be compared directly with a
    starting ancestor's depth. The mathematical two-drop bound supplies
    the premise for the range-minimum reader. -/
theorem Numbering.threshold (D : Numbering H rank F valid)
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat) {a v : CanonNode H rank} {cut : CutPair H}
    (key : (G).nodeKey? a = some cut) (anc : IsForestAncestor (G).parent a ((G).parent v)) :
    (D.row v).weight ≤ (G).depth a ↔ DropsFrom G cut v := by
  rw [D.weight]
  exact dropWeight_qualifies rankArc flat D.birthDepths key (D.depth_fits a) anc

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.RawBuild (ForestColumns jumpBase backFstBase backSndBase labelsBase)
open RamLadder (atCell)
open RamEndpointRows (Banks Sources Written)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The data handed to the weighted constructors uses the existing
    canonical numbering correspondence. Each record is read at its
    physical, dense row address. -/
structure PackedDrops (D : Numbering H rank F valid) (B : Banks F.size workCap)
    (data : Array (Word bits)) : Prop where
  row : ∀ v : CanonNode H rank, Written B (D.packed v).val (D.row v) data

theorem PackedDrops.minimum (D : Numbering H rank F valid) {B : Banks F.size workCap}
    {data : Array (Word bits)} (table : PackedDrops D B data) (v : CanonNode H rank) :
    atCell data (B.rows + 5 * (D.packed v).val + 4) (dropWeight (G) D.birth F.size v) := by
  rw [← D.weight]
  exact (table.row v).weight

theorem PackedDrops.drops (D : Numbering H rank F valid) {B : Banks F.size workCap}
    {data : Array (Word bits)} (table : PackedDrops D B data) {v : CanonNode H rank}
    {cut : CutPair H} (parent : (G).nodeKey? ((G).parent v) = some cut) :
    atCell data (B.rows + 5 * (D.packed v).val + 2)
        (if Carries (G) cut.fst v then F.size else D.birth cut.fst ((G).parent v)) ∧
    atCell data (B.rows + 5 * (D.packed v).val + 3)
        (if Carries (G) cut.snd v then F.size else D.birth cut.snd ((G).parent v)) := by
  have saved := D.drop_slots parent
  rw [← saved.1, ← saved.2]
  exact ⟨(table.row v).dropLeft, (table.row v).dropRight⟩

/-- The labels and endpoint keys use the same physical numbering
as the new birth and drop rows. -/
structure NumberedColumns (D : Numbering H rank F valid) (data : Array (Word bits)) : Prop where
  left : ∀ a : Fin F.size, atCell data (backFstBase H.vertexCount H.arcCount + a.val) (D.left a.val)
  right : ∀ a : Fin F.size, atCell data (backSndBase H.vertexCount H.arcCount + a.val) (D.right a.val)
  labels : ∀ y : Fin H.vertexCount,
    atCell data (labelsBase H.vertexCount H.arcCount + y.val) (D.packed ((G).label y)).val

theorem NumberedColumns.keep {D : Numbering H rank F valid} {x y : Array (Word bits)}
    (columns : NumberedColumns D x) (used : F.size ≤ H.vertexCount + 1)
    (frame : ∀ j < labelsBase H.vertexCount H.arcCount + H.vertexCount, y[j]? = x[j]?) :
    NumberedColumns D y := by
  have first : backFstBase H.vertexCount H.arcCount + F.size ≤ labelsBase H.vertexCount H.arcCount := by
    unfold labelsBase backSndBase
    omega
  refine ⟨?_,?_,?_⟩
  · intro a
    unfold atCell at *
    rw [frame _ (by have := a.isLt; omega)]
    exact columns.left a
  · intro a
    unfold atCell at *
    rw [frame _ (by
      have ha := a.isLt
      unfold labelsBase
      omega)]
    exact columns.right a
  · intro v
    unfold atCell at *
    rw [frame _ (by have := v.isLt; omega)]
    exact columns.labels v

/-- Recover the exact scanner contract from the independently verified
    packed forest columns. Its inputs are the old physical words and
    the four directory words, with no per-row ghost data in the program. -/
theorem run_columns (wide : 4 < 2 ^ bits) (input : Input M) (before s : State M)
    (forest : ForestColumns H rank F before.data) (B : Banks F.size workCap)
    (same : ∀ addr < labelsBase H.vertexCount H.arcCount, s.data[addr]? = before.data[addr]?)
    (rBase : B.records = jumpBase H.vertexCount H.arcCount)
    (lBase : B.left = backFstBase H.vertexCount H.arcCount)
    (sBase : B.right = backSndBase H.vertexCount H.arcCount)
    (count : (reg s 1).val = F.size) (dirReg : (reg s 14).val = B.descriptor)
    (rAddr : atCell s.data B.descriptor B.records)
    (lAddr : atCell s.data (B.descriptor + 1) B.left)
    (sAddr : atCell s.data (B.descriptor + 2) B.right)
    (outAddr : atCell s.data (B.descriptor + 3) B.rows)
    (word : B.rows + 5 * F.size < 2 ^ bits) (keyFit : H.vertexCount < 2 ^ bits) :
    ∃ t work states, ∃ D : Numbering H rank F forest.records.valid, work ≤ 113 * F.size + 29 ∧
      run (RamEndpointScan.buildPhase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (RamEndpointScan.buildPhase wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ PackedDrops D B t.data ∧
      NumberedColumns D before.data ∧
      (∀ addr, addr < B.rows ∨ B.rows + 5 * F.size ≤ addr → t.data[addr]? = s.data[addr]?) := by
  obtain ⟨image, bijective, root, rows, labels⟩ := forest.represents
  let D : Numbering H rank F forest.records.valid :=
    ⟨image, bijective.1, bijective.2, forest.rootExists, root, fun a => (rows a).1, fun a => (rows a).2.1⟩
  have used := forest.occupied
  have records : RamForestProgram.DepthSeek.Records B.records F s.data := by
    have bounds : B.records + 3 * F.size ≤ labelsBase H.vertexCount H.arcCount := by
      rw [rBase]
      unfold labelsBase backSndBase backFstBase
      omega
    refine ⟨forest.records.valid, ?_, ?_, ?_, ?_⟩
    · rw [s.data_size, ← before.data_size, rBase]; exact forest.records.fit
    · intro i hi
      rw [same _ (by omega), rBase]
      exact forest.records.parent i hi
    · intro i hi
      rw [same _ (by omega), rBase]
      exact forest.records.depth i hi
    · intro i hi
      rw [same _ (by omega), rBase]
      exact forest.records.jump i hi
  have sources : Sources B F D.left D.right s.data := by
    refine ⟨rfl, records, ?_, ?_, rAddr, lAddr, sAddr, outAddr⟩
    · intro j hj
      let i : Fin F.size := ⟨j, hj⟩
      change atCell s.data (B.left + i.val) (D.left i.val)
      unfold atCell Numbering.left
      have inside : B.left + i.val < labelsBase H.vertexCount H.arcCount := by
        rw [lBase]; unfold labelsBase backSndBase
        have := i.isLt
        omega
      rw [same _ inside, lBase, D.key_val]
      exact (rows i).2.2.1
    · intro j hj
      let i : Fin F.size := ⟨j, hj⟩
      change atCell s.data (B.right + i.val) (D.right i.val)
      unfold atCell Numbering.right
      have inside : B.right + i.val < labelsBase H.vertexCount H.arcCount := by
        rw [sBase]; unfold labelsBase
        have := i.isLt
        omega
      rw [same _ inside, sBase, D.key_val]
      exact (rows i).2.2.2
  have rightFit (i : Nat) (_ : i < F.size) : D.right i + 1 < 2 ^ bits := by
    unfold Numbering.right
    cases key : D.key i with
    | none => change 1 < 2 ^ bits; omega
    | some cut =>
      change cut.snd.val + 1 < 2 ^ bits
      have := cut.snd.isLt
      omega
  obtain ⟨t, work, states, cost, ran, trace, peak, ready, frame⟩ :=
    RamEndpointScan.run_build wide input s count dirReg forest.rootExists word sources rightFit
  refine ⟨t, work, states, D, cost, ran, trace, peak, ⟨?_⟩, ⟨?_,?_,?_⟩, frame⟩
  · intro v
    exact ready _ (D.packed v).isLt
  · intro a
    unfold Numbering.left
    rw [D.key_val]
    exact (rows a).2.2.1
  · intro a
    unfold Numbering.right
    rw [D.key_val]
    exact (rows a).2.2.2
  · intro y
    obtain ⟨a, cell, eq⟩ := labels y
    change D.image a = (G).label y at eq
    rwa [← eq, D.packed_image]

end
end PaperB.StaticLookup.RamCanonicalDrops
