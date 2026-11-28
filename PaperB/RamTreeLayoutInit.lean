module

public import PaperB.RamTreeTableSizes
public import PaperB.RamLayoutStraight

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamTreeLayoutInit

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLayoutStraight (Op Image Fits Represents eval phase)
open RamStaticTreeBanks (Placement placement tourWords)
open OracleContract (L)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Reserve the address directory just before the static-tree banks.
    Its base is the source prefix's original end. -/
def directoryWords : Nat := 16

def addressValues (P : Placement) : List Nat :=
  [P.tourDepth, P.blockDesc, P.macroBase, P.minTable, P.levelTable, P.bottom,
    P.jumpDir, P.jumpRows, P.log, P.header, P.minHeights, P.minControl,
    P.levelHeights, P.levelControl, P.jumpControl, P.endOfArena]

private def publish {bits : Nat} : List (Op bits) := [.store 7 12, .add 7 7 8]

private def advance {bits : Nat} (n : Nat) (offset : Fin 15) : List (Op bits) :=
  List.replicate n (.add 12 12 offset)

-- 7 is the address-directory cursor, 12 the current endpoint and 9
-- the cursor in the Euler metadata control record.
private def front (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.copy 7 1, .constant 9 ⟨16, wide⟩, .add 12 1 9] ++ publish ++
  advance 2 2 ++ publish ++ advance 4 4 ++ [.copy 9 12] ++ advance 7 8 ++
  publish ++ advance 1 10 ++ publish ++ [.copy 10 12]

private def middle {bits : Nat} : List (Op bits) :=
  advance 1 13 ++ publish ++ advance 1 14 ++ publish ++ advance 5 0 ++ publish ++
  advance 1 4 ++ publish ++ advance 1 11 ++ advance 1 8 ++ publish ++ advance 1 0 ++ publish

private def tail (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.constant 13 ⟨12, Nat.lt_trans (by decide : 12 < 16) wide⟩] ++ advance 1 13 ++ publish ++ [.copy 14 12] ++
  advance 1 3 ++ publish ++ [.copy 11 12, .constant 13 ⟨5, Nat.lt_trans (by decide : 5 < 16) wide⟩] ++
  advance 1 13 ++ publish ++ advance 1 3 ++ publish ++ advance 1 13 ++ publish ++
  advance 1 13 ++ [.store 7 12]

private def controls (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.constant 12 ⟨7, Nat.lt_trans (by decide : 7 < 16) wide⟩, .add 12 9 12, .store 9 12, .add 9 9 8,
    .add 12 4 8, .store 9 12, .add 9 9 8, .store 9 6, .add 9 9 8,
    .store 9 10, .add 9 9 8, .store 9 3, .add 9 9 8, .store 9 14, .add 9 9 8, .store 9 11]

def ops (wide : 16 < 2 ^ bits) : List (Op bits) := front wide ++ (middle ++ (tail wide ++ controls wide))

private def blocks (n : Nat) : Nat := blockCount (tourWords n) (blockWidth (tourWords n))

/-- The macro and minimum-shape controls occupy the seven words between
    the block descriptors and the macro bank. -/
def controlBase (n start : Nat) : Nat :=
  (placement n start).blockDesc + 4 * blocks n

private def controlValues (n start : Nat) : List Nat :=
  let p := placement n start
  [p.macroBase, blocks n + 1, (blocks n).log2 + 1, p.minTable, blockWidth (tourWords n),
    p.minHeights, p.minControl]

private def writeCells (base : Nat) : List Nat → (Nat → Option Nat) → Nat → Option Nat
  | [], old => old
  | x :: xs, old => writeCells (base + 1) xs (fun a => if a = base then some x else old a)

private theorem readOutside (base : Nat) (xs : List Nat) (old : Nat → Option Nat) (a : Nat)
    (outside : a < base ∨ base + xs.length ≤ a) :
    writeCells base xs old a = old a := by
  induction xs generalizing base old with
  | nil => rfl
  | cons x xs ih =>
    rw [writeCells, ih]
    · rw [ite_eq_right (by simp only [List.length_cons] at outside; omega)]
    · simp only [List.length_cons] at outside
      omega

private theorem readInside (base : Nat) (xs : List Nat) (old : Nat → Option Nat) (j : Nat)
    (within : j < xs.length) :
    writeCells base xs old (base + j) = xs[j]? := by
  induction xs generalizing base old j with
  | nil => simp at within
  | cons x xs ih =>
    cases j with
    | zero =>
      rw [Nat.add_zero, writeCells, readOutside _ _ _ _ (Or.inl (by omega))]
      simp
    | succ j =>
      rw [writeCells, show base + (j + 1) = base + 1 + j by omega]
      exact ih (base+1) _ j (by simp only [List.length_cons] at within; omega)

/-- Relevant registers of an input to the address script. -/
structure Ready (n base : Nat) (I : Image) : Prop where
  size : I.reg 0 = n
  baseWord : I.reg 1 = base
  length : I.reg 2 = tourWords n
  width : I.reg 3 = blockWidth (tourWords n)
  count : I.reg 4 = blocks n
  levels : I.reg 6 = (blocks n).log2 + 1
  unit : I.reg 8 = 1
  macroSize : I.reg 10 = RamMacroMinimum.payloadWords (blocks n) ((blocks n).log2 + 1)
  jumpSize : I.reg 11 = blocks n * L (tourWords n)
  minSize : I.reg 13 = RamMicroMinimum.payloadWords (blockWidth (tourWords n))
  levelSize : I.reg 14 = MicroLevel.Ram.payloadWords (blockWidth (tourWords n))

private theorem setReg_same (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem setReg_other (I : Image) (r q : Fin 15) (v : Nat) (apart : q ≠ r) :
    (I.setReg r v).reg q = I.reg q := by simp [Image.setReg, apart]

private theorem setCell_reg (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

private def writes : List (Op bits) → Image → List (Nat × Nat)
  | [], _ => []
  | op :: rest, I =>
    let tail := writes rest (op.eval I)
    match op with
    | .store address src => (I.reg address, I.reg src) :: tail
    | _ => tail

private def replay : List (Nat × Nat) → (Nat → Option Nat) → Nat → Option Nat
  | [], old => old
  | (a, v) :: rest, old => replay rest (fun j => if j = a then some v else old j)

private theorem eval_cell (program : List (Op bits)) (I : Image) :
    (eval program I).cell = replay (writes program I) I.cell := by
  induction program generalizing I with
  | nil => rfl
  | cons op ops ih =>
    change (eval ops (op.eval I)).cell = _
    rw [ih]
    cases op <;> rfl

private def consecutive (base : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | v :: vs => (base, v) :: consecutive (base + 1) vs

private theorem replay_append (before after : List (Nat × Nat)) (old : Nat → Option Nat) :
    replay (before ++ after) old = replay after (replay before old) := by
  induction before generalizing old with
  | nil => rfl
  | cons entry rest ih =>
    cases entry
    exact ih _

private theorem replay_consecutive (base : Nat) (values : List Nat) (old : Nat → Option Nat) :
    replay (consecutive base values) old = writeCells base values old := by
  induction values generalizing base old with
  | nil => rfl
  | cons v vs ih => exact ih (base + 1) _

private theorem fits_append (ps qs : List (Op bits)) (I : Image) :
    Fits workCap (ps ++ qs) I ↔ Fits workCap ps I ∧ Fits workCap qs (eval ps I) := by
  induction ps generalizing I with
  | nil => simp [Fits, eval]
  | cons p ps ih =>
    change p.fits workCap I ∧ Fits workCap (ps ++ qs) (p.eval I) ↔
      (p.fits workCap I ∧ Fits workCap ps (p.eval I)) ∧ Fits workCap qs (eval ps (p.eval I))
    rw [ih, and_assoc]

private theorem writes_append (ps qs : List (Op bits)) (I : Image) :
    writes (ps ++ qs) I = writes ps I ++ writes qs (eval ps I) := by
  induction ps generalizing I with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp only [writes, List.cons_append, eval, List.foldl_cons, ih]

private theorem agrees (ps : List (Op bits)) {I J : Image} (same : I.reg = J.reg)
    (readFree : ps.all Op.readFree = true) :
    (eval ps I).reg = (eval ps J).reg ∧ writes ps I = writes ps J ∧
      (Fits workCap ps I ↔ Fits workCap ps J) := by
  induction ps generalizing I J with
  | nil => exact ⟨same, rfl, Iff.rfl⟩
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp readFree
    have next : (p.eval I).reg = (p.eval J).reg := by
      cases p <;> simp [Op.eval, Image.setReg, Image.setCell, same]
      case read => cases head
    have h := ih next tail
    cases p <;> first
      | simpa only [eval, List.foldl_cons, writes, Fits, Op.fits, same, h.2.1, h.2.2] using h
      | cases head

private def firstState (I : Image) (n base : Nat) : Image :=
  let start := base + directoryWords
  let P := placement n start
  (((I.setReg 7 (base+4)).setReg 9 (controlBase n start)).setReg 10 P.minTable).setReg 12 P.minTable

private def middleState (I : Image) (n base : Nat) : Image :=
  let P := placement n (base + directoryWords)
  ((firstState I n base).setReg 7 (base+10)).setReg 12 P.header

private def lastState (I : Image) (n base : Nat) : Image :=
  let P := placement n (base + directoryWords)
  let moved := (((middleState I n base).setReg 7 (base+15)).setReg 11 P.minControl).setReg 12 P.endOfArena
  (moved.setReg 13 5).setReg 14 P.minHeights

private def firstFields (P : Placement) : List Nat := [P.tourDepth, P.blockDesc, P.macroBase, P.minTable]
private def middleFields (P : Placement) : List Nat := [P.levelTable, P.bottom, P.jumpDir, P.jumpRows, P.log, P.header]
private def tailFields (P : Placement) : List Nat :=
  [P.minHeights, P.minControl, P.levelHeights, P.levelControl, P.jumpControl, P.endOfArena]


set_option linter.unusedSimpArgs false in
private theorem front_spec (wide : 16 < 2 ^ bits) {n base : Nat} {I : Image}
    (R : Ready n base I) (fits : (placement n (base+directoryWords)).endOfArena < 2 ^ bits)
    (room : (placement n (base+directoryWords)).endOfArena ≤ workCap) :
    Fits workCap (front wide) (I) ∧
    writes (front wide) (I) = consecutive base (firstFields (placement n (base+directoryWords))) ∧
    (eval (front wide) (I)).reg = (firstState I n base).reg := by
  simp only [placement, directoryWords] at fits room
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := first | assumption | decide) only [front,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, Fits, Op.fits, firstState,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true]
    try omega
  · simp (disch := first | assumption | decide) only [front,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, writes, consecutive, firstFields, firstState, List.cons.injEq, Prod.mk.injEq,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true]
    try omega
  · funext r
    have split : r = 7 ∨ r = 9 ∨ r = 10 ∨ r = 12 ∨ (r ≠ 7 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 12) := by simp only [Fin.ext_iff]; omega
    rcases split with rfl | rfl | rfl | rfl | ⟨h7, h9, h10, h12⟩ <;>
      simp (disch := first | assumption | decide) only [front,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, eval, List.foldl_cons, List.foldl_nil, firstState,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true] <;> omega

set_option linter.unusedSimpArgs false in
private theorem middle_spec {n base : Nat} {I : Image}
    (R : Ready n base I) (fits : (placement n (base+directoryWords)).endOfArena < 2 ^ bits)
    (room : (placement n (base+directoryWords)).endOfArena ≤ workCap) :
    Fits workCap (middle (bits := bits)) (firstState I n base) ∧
    writes (middle (bits := bits)) (firstState I n base) = consecutive (base+4) (middleFields (placement n (base+directoryWords))) ∧
    (eval (middle (bits := bits)) (firstState I n base)).reg = (middleState I n base).reg := by
  simp only [placement, directoryWords] at fits room
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := first | assumption | decide) only [middle,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, Fits, Op.fits, firstState, middleState,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true]
    try omega
  · simp (disch := first | assumption | decide) only [middle,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, writes, consecutive, middleFields, firstState, middleState, List.cons.injEq, Prod.mk.injEq,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true]
    try omega
  · funext r
    have split : r = 7 ∨ r = 12 ∨ (r ≠ 7 ∧ r ≠ 12) := by simp only [Fin.ext_iff]; omega
    rcases split with rfl | rfl | ⟨h7, h12⟩ <;>
      simp (disch := first | assumption | decide) only [middle,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, eval, List.foldl_cons, List.foldl_nil, firstState, middleState,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true] <;> omega

set_option linter.unusedSimpArgs false in
private theorem tail_spec (wide : 16 < 2 ^ bits) {n base : Nat} {I : Image}
    (R : Ready n base I) (fits : (placement n (base+directoryWords)).endOfArena < 2 ^ bits)
    (room : (placement n (base+directoryWords)).endOfArena ≤ workCap) :
    Fits workCap (tail wide) (middleState I n base) ∧
    writes (tail wide) (middleState I n base) = consecutive (base+10) (tailFields (placement n (base+directoryWords))) ∧
    (eval (tail wide) (middleState I n base)).reg = (lastState I n base).reg := by
  simp only [placement, directoryWords] at fits room
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := first | assumption | decide) only [tail,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, Fits, Op.fits, firstState, middleState, lastState,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true]
    try omega
  · simp (disch := first | assumption | decide) only [tail,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, writes, consecutive, tailFields, firstState, middleState, lastState, List.cons.injEq, Prod.mk.injEq,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true]
    try omega
  · funext r
    have split : r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ (r ≠ 7 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14) := by simp only [Fin.ext_iff]; omega
    rcases split with rfl | rfl | rfl | rfl | rfl | ⟨h7, h11, h12, h13, h14⟩ <;>
      simp (disch := first | assumption | decide) only [tail,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, eval, List.foldl_cons, List.foldl_nil, firstState, middleState, lastState,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true] <;> omega

set_option linter.unusedSimpArgs false in
private theorem controls_spec (wide : 16 < 2 ^ bits) {n base : Nat} {I : Image}
    (R : Ready n base I) (fits : (placement n (base+directoryWords)).endOfArena < 2 ^ bits)
    (room : (placement n (base+directoryWords)).endOfArena ≤ workCap) :
    Fits workCap (controls wide) (lastState I n base) ∧
    writes (controls wide) (lastState I n base) = consecutive (controlBase n (base+directoryWords)) (controlValues n (base+directoryWords)) := by
  simp only [placement, directoryWords] at fits room
  refine ⟨?_, ?_⟩
  · simp (disch := first | assumption | decide) only [controls,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, Fits, Op.fits, firstState, middleState, lastState,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true]
    try omega
  · simp (disch := first | assumption | decide) only [controls,
        publish, advance, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_nil, writes, consecutive, controlValues, firstState, middleState, lastState, List.cons.injEq, Prod.mk.injEq,
        Op.eval, setReg_same, setReg_other, setCell_reg, Fin.val_mk,
        R.size, R.baseWord, R.length, R.width, R.count, R.levels, R.unit,
        R.macroSize, R.jumpSize, R.minSize, R.levelSize, Nat.add_zero,
        placement, blocks, directoryWords, controlBase, true_and, and_true]
    try omega

private theorem consecutive_append (base : Nat) (xs ys : List Nat) :
    consecutive base (xs ++ ys) = consecutive base xs ++ consecutive (base + xs.length) ys := by
  induction xs generalizing base with
  | nil => simp [consecutive]
  | cons x xs ih =>
    simp only [List.cons_append, consecutive, ih, List.length_cons]
    rw [show base + 1 + xs.length = base + (xs.length + 1) by omega]

private theorem safe_ops (wide : 16 < 2 ^ bits) {n base : Nat} {I : Image}
    (R : Ready n base I) (fits : (placement n (base+directoryWords)).endOfArena < 2 ^ bits)
    (room : (placement n (base+directoryWords)).endOfArena ≤ workCap) :
    Fits workCap (ops wide) I := by
  obtain ⟨a, _, regA⟩ := front_spec wide R fits room
  obtain ⟨b, _, regB⟩ := middle_spec R fits room
  obtain ⟨c, _, regC⟩ := tail_spec wide R fits room
  have d := (controls_spec wide R fits room).1
  rw [ops, fits_append]
  refine ⟨a, ?_⟩
  rw [(agrees (workCap := workCap) (middle ++ (tail wide ++ controls wide)) regA (by rfl)).2.2, fits_append]
  refine ⟨b, ?_⟩
  rw [(agrees (workCap := workCap) (tail wide ++ controls wide) regB (by rfl)).2.2, fits_append]
  refine ⟨c, ?_⟩
  rwa [(agrees (workCap := workCap) (controls wide) regC (by rfl)).2.2]

private theorem exact_writes (wide : 16 < 2 ^ bits) {n base : Nat} {I : Image}
    (R : Ready n base I) (fits : (placement n (base+directoryWords)).endOfArena < 2 ^ bits)
    (room : (placement n (base+directoryWords)).endOfArena ≤ workCap) :
    writes (ops wide) I =
      consecutive base (addressValues (placement n (base + directoryWords))) ++
      consecutive (controlBase n (base + directoryWords)) (controlValues n (base + directoryWords)) := by
  obtain ⟨_, a, regA⟩ := front_spec wide R fits room
  obtain ⟨_, b, regB⟩ := middle_spec R fits room
  obtain ⟨_, c, regC⟩ := tail_spec wide R fits room
  have d := (controls_spec wide R fits room).2
  rw [ops, writes_append, a,
    (agrees (workCap := workCap) (middle ++ (tail wide ++ controls wide)) regA (by rfl)).2.1, writes_append, b,
    (agrees (workCap := workCap) (tail wide ++ controls wide) regB (by rfl)).2.1, writes_append, c,
    (agrees (workCap := workCap) (controls wide) regC (by rfl)).2.1, d]
  let P := placement n (base + directoryWords)
  have fields : addressValues P = firstFields P ++ middleFields P ++ tailFields P := rfl
  rw [fields, consecutive_append, consecutive_append]
  rfl


private theorem data_eq_of_value_eq {before after : Array (Word bits)} {a : Nat}
    (same : (after[a]?).map Fin.val = (before[a]?).map Fin.val) :
    after[a]? = before[a]? :=
  Option.map_injective (fun _ _ h => Fin.ext h) same

private theorem directory_length (P : Placement) : (addressValues P).length = directoryWords := rfl

private theorem controls_length (n start : Nat) : (controlValues n start).length = 7 := rfl

/-- Immutable offsets published by the layout program. The query setup
only needs these offsets. The adjacent construction controls can change. -/
def AddressWords (n base : Nat) (data : Array (Word bits)) : Prop :=
  ∀ i : Fin directoryWords,
    (data[base + i.val]?).map Fin.val = (addressValues (placement n (base + directoryWords)))[i.val]?

structure Initialized (n base : Nat) (data : Array (Word bits)) : Prop where
  addresses : AddressWords n base data
  controls : ∀ i : Fin 7,
    (data[controlBase n (base + directoryWords) + i.val]?).map Fin.val =
      (controlValues n (base + directoryWords))[i.val]?

private theorem input_reg_kept (wide : 16 < 2 ^ bits) (r : Fin 15)
    (live : r.val < 7 ∨ r = 8) : some r ∉ (ops wide).map Op.destination := by
  intro hit
  simp [ops, front, middle, tail, controls, publish, advance, Op.destination,
    Fin.ext_iff] at hit
  rcases live with small | eq
  · omega
  · subst r
    omega

/-- Initialize the address directory and the only two control records
    needed by the Euler range-table phase. The directory immediately
    follows the caller's initial source prefix. -/
theorem run_initialize (wide : 16 < 2 ^ bits) (input : Input M) (s : State M) {n base : Nat}
    (size : (reg s 0).val = n) (baseWord : (reg s 1).val = base)
    (dimensions : RamTreeDimensions.Measured n s) (sizes : RamTreeTableSizes.Sized n s)
    (fits : (placement n (base+directoryWords)).endOfArena < 2 ^ bits)
    (room : (placement n (base+directoryWords)).endOfArena ≤ workCap) :
    ∃ t states, run (phase (hi := hi) (hw := hw) (ops wide)).code input
        ((ops wide).length + 1) (Phase.initial s) = some ⟨t, (ops wide).length + 1⟩ ∧
      SuccessfulTrace (phase (hi := hi) (hw := hw) (ops wide)).code input (Phase.initial s) states
        ⟨t, (ops wide).length + 1⟩ ∧ tracePeakWords input states = footprint M ∧
      Initialized n base t.data ∧
      (∀ r : Fin 15, r.val < 7 ∨ r = 8 → reg t r = reg s r) ∧
      (∀ a, (a < base ∨ base + directoryWords ≤ a) →
        (a < controlBase n (base+directoryWords) ∨ controlBase n (base+directoryWords) + 7 ≤ a) →
        t.data[a]? = s.data[a]?) := by
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have R : Ready n base I := ⟨size, baseWord, dimensions.length, dimensions.width,
    dimensions.blocks, dimensions.levels, dimensions.one, sizes.macroTable, sizes.jumps,
    sizes.minTable, sizes.levelTable⟩
  have before : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨t, states, ran, trace, peak, represented⟩ :=
    RamLayoutStraight.run_phase input s (ops wide) before (safe_ops wide R fits room)
  let start := base + directoryWords
  let p := placement n start
  let ctl := controlBase n start
  have ctrlAfter : base + directoryWords ≤ ctl := by dsimp [ctl, start, controlBase, placement]; omega
  have values (a : Nat) : (t.data[a]?).map Fin.val =
      writeCells ctl (controlValues n start) (writeCells base (addressValues p) I.cell) a := by
    rw [represented.2 a, eval_cell, exact_writes wide R fits room, replay_append,
      replay_consecutive, replay_consecutive]
  refine ⟨t, states, ran, trace, peak, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [values, readOutside _ _ _ _ (Or.inl (by have := i.isLt; omega))]
    exact readInside _ _ _ _ (by rw [directory_length]; exact i.isLt)
  · intro i
    rw [values]
    exact readInside _ _ _ _ (by rw [controls_length]; exact i.isLt)
  · intro r live
    apply Fin.ext
    rw [represented.1 r, RamLayoutStraight.eval_reg_eq _ _ r (input_reg_kept wide r live)]
  · intro a dir frame
    apply data_eq_of_value_eq
    rw [values, readOutside _ _ _ _ (by rwa [controls_length]),
      readOutside _ _ _ _ (by rwa [directory_length])]

theorem instruction_count (wide : 16 < 2 ^ bits) : (ops wide).length + 1 = 88 := by
  simp [ops, front, middle, tail, controls, publish, advance]

/-- Install the initialized records at the exact addresses expected by
    the already verified macro and minimum-microtable builder. -/
theorem Initialized.worker_controls {n base : Nat} {data : Array (Word bits)}
    (done : Initialized n base data) (S : RamStaticTreeBanks.Source n)
    (pos : 0 < n) (uses : S.limit = base + directoryWords)
    (room : (placement n S.limit).endOfArena ≤ workCap) :
    let B := (RamStaticTreeBanks.banks S pos room).euler
    RamMacroPrepare.Control B.euler.control B.euler.macroBank data ∧
    RamMicroPrepare.Control (B.euler.macroBank.base - 4) B.micro data := by
  let B := (RamStaticTreeBanks.banks S pos room).euler
  let ctl := controlBase n (base + directoryWords)
  let P := placement n (base + directoryWords)
  have macroCtl : B.euler.control = ctl :=
    congrArg (fun start => (placement n start).blockDesc + 4 * blocks n) uses
  have macroBase : B.euler.macroBank.base = P.macroBase := by
    change (placement n S.limit).macroBase = _
    rw [uses]
  have microCtl : B.euler.macroBank.base - 4 = ctl + 3 := by
    rw [macroBase]
    dsimp [ctl, P, placement, controlBase, blocks]
    omega
  have sameMin : B.micro.base = P.minTable := by change (placement n S.limit).minTable = _; rw [uses]
  have sameHeights : B.micro.heights = P.minHeights := by
    change (placement n S.limit).minHeights = _
    rw [uses]
  have sameControl : B.micro.descriptor = P.minControl := by
    change (placement n S.limit).minControl = _
    rw [uses]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [macroCtl, macroBase]
    exact done.controls 0
  · rw [macroCtl]
    exact done.controls 1
  · rw [macroCtl]
    exact done.controls 2
  · rw [microCtl, sameMin]
    exact done.controls 3
  · rw [microCtl, sameHeights] at *
    exact done.controls 4
  · rw [microCtl, sameHeights]
    exact done.controls 5
  · rw [microCtl, sameControl]
    exact done.controls 6

end PaperB.StaticLookup.RamTreeLayoutInit
