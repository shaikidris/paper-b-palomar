module

public import PaperB.RamEndpointSelect

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace PaperB.StaticLookup.RamEndpointRows

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.DepthSeek (Records)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval)
open RamEndpointSelect (Pick)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Immutable pair keys and jump records precede the output rows. A
    four-word directory holds their addresses and the row base. -/
structure Banks (n cap : Nat) where
  descriptor : Nat
  records : Nat
  left : Nat
  right : Nat
  rows : Nat
  descriptorBefore : descriptor + 4 ≤ rows
  recordsBefore : records + 3 * n ≤ rows
  leftBefore : left + n ≤ rows
  rightBefore : right + n ≤ rows
  fits : rows + 5 * n ≤ cap

structure Sources {n : Nat} (B : Banks n workCap) (F : JumpForest)
    (left right : Nat → Nat) (data : Array (Word bits)) : Prop where
  size : F.size = n
  records : Records B.records F data
  left : ∀ i < n, atCell data (B.left + i) (left i)
  right : ∀ i < n, atCell data (B.right + i) (right i)
  dirRecords : atCell data B.descriptor B.records
  dirLeft : atCell data (B.descriptor + 1) B.left
  dirRight : atCell data (B.descriptor + 2) B.right
  dirRows : atCell data (B.descriptor + 3) B.rows

structure Row where
  birthLeft : Nat
  birthRight : Nat
  dropLeft : Nat
  dropRight : Nat
  weight : Nat
  deriving Repr, DecidableEq

def missing (top : Nat) : Row := ⟨top, top, top, top, top⟩

/-- The absent pair is encoded as `(0,0)`; for real pairs the first
    field is already one-based and the second field is zero-based. -/
def nextRow (top depth left right parentLeft parentRight bl br : Nat) : Row :=
  let childRight := right + 1
  let oldRight := if parentLeft = 0 then 0 else parentRight + 1
  let birthL := if left = parentLeft then bl else if left = oldRight then br else depth
  let birthR := if childRight = parentLeft then bl else if childRight = oldRight then br else depth
  let dropL := if parentLeft = left then top else if parentLeft = childRight then top else bl
  let dropR := if oldRight = left then top else if oldRight = childRight then top else br
  ⟨birthL, birthR, dropL, dropR, min dropL dropR⟩

structure Written {n : Nat} (B : Banks n workCap) (i : Nat) (row : Row)
    (data : Array (Word bits)) : Prop where
  birthLeft : atCell data (B.rows + 5 * i) row.birthLeft
  birthRight : atCell data (B.rows + 5 * i + 1) row.birthRight
  dropLeft : atCell data (B.rows + 5 * i + 2) row.dropLeft
  dropRight : atCell data (B.rows + 5 * i + 3) row.dropRight
  weight : atCell data (B.rows + 5 * i + 4) row.weight

structure Cursor {n : Nat} (B : Banks n workCap) (i : Nat) (s : State M) : Prop where
  index : (reg s 0).val = i
  count : (reg s 1).val = n
  descriptor : (reg s 14).val = B.descriptor

private def small (wide : 4 < 2 ^ bits) (k : Nat) (valid : k < 4) : Word bits :=
  ⟨k, Nat.lt_trans valid wide⟩

private def dir (wide : 4 < 2 ^ bits) (slot : Nat) (valid : slot < 4) (dst : Fin 15) : List (Op bits) :=
  [.constant 12 (small wide slot valid), .add 13 14 12, .read dst 13]

private def loadOps (wide : 4 < 2 ^ bits) : List (Op bits) :=
  dir wide 0 (by decide) 8 ++
  [.add 3 0 0, .add 3 3 0, .add 13 8 3, .read 2 13,
    .constant 12 (small wide 1 (by decide)), .add 13 13 12, .read 3 13] ++
  dir wide 1 (by decide) 10 ++ dir wide 2 (by decide) 11 ++
  [.add 13 10 0, .read 4 13, .add 13 11 0, .read 5 13,
    .add 13 10 2, .read 6 13, .add 13 11 2, .read 7 13] ++
  dir wide 3 (by decide) 13 ++
  [.add 8 2 2, .add 8 8 8, .add 8 8 2, .add 13 13 8, .read 8 13,
    .constant 12 (small wide 1 (by decide)), .add 13 13 12, .read 9 13,
    .add 5 5 12, .add 7 7 12, .constant 12 0]

private def loadPhase (wide : 4 < 2 ^ bits) : Phase M := RamLayoutStraight.phase (loadOps wide)

private theorem reg_same (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem reg_other (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem cell_same (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem array_congr {a b : Array (Word bits)}
    (same : ∀ p : Nat, (a[p]?).map Fin.val = (b[p]?).map Fin.val) : a = b := by
  apply Array.ext_getElem?
  intro p
  exact Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h) (same p)

private structure Loaded (i n descriptor d l r pl pr bl br : Nat) (s : State M) : Prop where
  index : (reg s 0).val = i
  count : (reg s 1).val = n
  descriptorAt : (reg s 14).val = descriptor
  depth : (reg s 3).val = d
  left : (reg s 4).val = l
  right : (reg s 5).val = r + 1
  parentLeft : (reg s 6).val = pl
  parentRight : (reg s 7).val = pr + 1
  birthLeft : (reg s 8).val = bl
  birthRight : (reg s 9).val = br
  zero : (reg s 12).val = 0

set_option linter.unusedSimpArgs false in
private theorem run_load (wide : 4 < 2 ^ bits) (input : Input M) {s : State M}
    {n i : Nat} {B : Banks n workCap} (cursor : Cursor B i s)
    {F : JumpForest} {left right : Nat → Nat} (src : Sources B F left right s.data)
    (inside : i < n) (word : B.rows + 5 * n < 2 ^ bits)
    (rightWord : ∀ j < n, right j + 1 < 2 ^ bits)
    (row : Row) (parent : Written B (F.parentOf i) row s.data) :
    ∃ t, run (loadPhase wide).code input 39 (Phase.initial s) = some ⟨t, 39⟩ ∧
      Loaded i n B.descriptor (F.depthOf i) (left i) (right i) (left (F.parentOf i))
        (right (F.parentOf i)) row.birthLeft row.birthRight t ∧ t.data = s.data := by
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  let p := F.parentOf i
  have inF : i < F.size := by rw [src.size]; exact inside
  have parentFit : p < n := by rw [← src.size]; exact src.records.valid.parentOf_lt_size inF
  have count : I.reg 0 = i := cursor.index
  have bound : I.reg 1 = n := cursor.count
  have base : I.reg 14 = B.descriptor := cursor.descriptor
  have recAddr : I.cell B.descriptor = some B.records := src.dirRecords
  have leftAddr : I.cell (B.descriptor + 1) = some B.left := src.dirLeft
  have rightAddr : I.cell (B.descriptor + 2) = some B.right := src.dirRight
  have rowAddr : I.cell (B.descriptor + 3) = some B.rows := src.dirRows
  have par : I.cell (B.records + (i + i + i)) = some p := by
    have ar : i + i + i = 3 * i := by omega
    rw [ar]; exact src.records.parent i inF
  have dep : I.cell (B.records + (i + i + i) + 1) = some (F.depthOf i) := by
    have ar : B.records + (i + i + i) + 1 = B.records + 1 + 3 * i := by omega
    rw [ar]; exact src.records.depth i inF
  have l : I.cell (B.left + i) = some (left i) := src.left i inside
  have r : I.cell (B.right + i) = some (right i) := src.right i inside
  have pl : I.cell (B.left + p) = some (left p) := src.left p parentFit
  have pr : I.cell (B.right + p) = some (right p) := src.right p parentFit
  have bl : I.cell (B.rows + (p + p + (p + p) + p)) = some row.birthLeft := by
    have ar : p + p + (p + p) + p = 5 * p := by omega
    rw [ar]; exact parent.birthLeft
  have br : I.cell (B.rows + (p + p + (p + p) + p) + 1) = some row.birthRight := by
    have ar : p + p + (p + p) + p = 5 * p := by omega
    rw [ar]; exact parent.birthRight
  have dBound := B.descriptorBefore
  have rBound := B.recordsBefore
  have lBound := B.leftBefore
  have sBound := B.rightBefore
  have oBound := B.fits
  have childKeyFit := rightWord i inside
  have parentKeyFit := rightWord p parentFit
  have safe : Fits workCap (loadOps wide) I := by
    simp (disch := decide) only [loadOps, dir, small, List.cons_append, List.nil_append,
      Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same, Fin.val_mk, count, base,
      Nat.add_zero, recAddr, leftAddr, rightAddr, rowAddr, par, dep, l, r, pl, pr, bl, br,
      Option.isSome_some, Option.getD_some, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (loadOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, array_congr out.2⟩
  · rw [out.1, RamLayoutStraight.eval_reg_eq (loadOps wide) I 0 (by simp [loadOps, dir, Op.destination]), count]
  · rw [out.1, RamLayoutStraight.eval_reg_eq (loadOps wide) I 1 (by simp [loadOps, dir, Op.destination]), bound]
  · rw [out.1, RamLayoutStraight.eval_reg_eq (loadOps wide) I 14 (by simp [loadOps, dir, Op.destination]), base]
  all_goals
    rw [out.1]
    simp (disch := decide) only [eval, loadOps, dir, small, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil, Op.eval, reg_same, reg_other, cell_same, Fin.val_mk, count,
      base, bound, Nat.add_zero, recAddr, leftAddr, rightAddr, rowAddr, par, dep, l, r, pl, pr, bl, br,
      Fin.val_zero, Option.getD_some]
    try rfl

private def picks : List Pick :=
  [⟨true, 6, 12, 7, 12, 7⟩,
    ⟨true, 4, 7, 10, 9, 3⟩, ⟨true, 4, 6, 10, 8, 10⟩,
    ⟨true, 5, 7, 11, 9, 3⟩, ⟨true, 5, 6, 11, 8, 11⟩,
    ⟨true, 6, 5, 8, 1, 8⟩, ⟨true, 6, 4, 8, 1, 8⟩,
    ⟨true, 7, 5, 9, 1, 9⟩, ⟨true, 7, 4, 9, 1, 9⟩,
    ⟨false, 8, 9, 2, 8, 9⟩]

private structure Ready (row : Row) (s : State M) : Prop where
  birthLeft : (reg s 10).val = row.birthLeft
  birthRight : (reg s 11).val = row.birthRight
  dropLeft : (reg s 8).val = row.dropLeft
  dropRight : (reg s 9).val = row.dropRight
  weight : (reg s 2).val = row.weight

private theorem pick_value (f : Fin 15 → Nat) (p : Pick) (r : Fin 15) :
    Pick.eval f p r = (if r = p.dest then
      if (if p.equality then f p.left = f p.right else f p.left < f p.right) then f p.yes else f p.no
      else f r) := by
  unfold Pick.eval
  split
  · split <;> split <;> rfl
  · rfl

private theorem min_from_strict (a b : Nat) : (if a < b then a else b) = min a b := by
  by_cases lt : a < b
  · rw [ite_eq_left lt, Nat.min_eq_left (Nat.le_of_lt lt)]
  · rw [ite_eq_right lt, Nat.min_eq_right (by omega)]

set_option linter.unusedSimpArgs false in
private theorem run_select (input : Input M) {s : State M} {n i d l r pl pr bl br : Nat}
    {B : Banks n workCap} (atRow : Loaded i n B.descriptor d l r pl pr bl br s) :
    ∃ t work, work ≤ 51 ∧
      PhasesRun input (picks.map (Pick.phase (hi := hi) (hw := hw))) s t work ∧
      Cursor B i t ∧ Ready (nextRow n d l r pl pr bl br) t ∧ t.data = s.data := by
  obtain ⟨t, work, bound, execution, values, data⟩ := RamEndpointSelect.run_picks input s picks
  refine ⟨t, work, bound, execution, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, data⟩
  all_goals
    rw [values]
    simp [picks, pick_value, atRow.index, atRow.count, atRow.descriptorAt, atRow.depth,
      atRow.left, atRow.right, atRow.parentLeft, atRow.parentRight, atRow.birthLeft,
      atRow.birthRight, atRow.zero, nextRow, min_from_strict]
    try omega

private def storeOps (wide : 4 < 2 ^ bits) : List (Op bits) :=
  dir wide 3 (by decide) 13 ++
  [.add 3 0 0, .add 3 3 3, .add 3 3 0, .add 13 13 3, .store 13 10,
    .constant 12 (small wide 1 (by decide)),
    .add 13 13 12, .store 13 11, .add 13 13 12, .store 13 8,
    .add 13 13 12, .store 13 9, .add 13 13 12, .store 13 2]

private def storePhase (wide : 4 < 2 ^ bits) : Phase M := RamLayoutStraight.phase (storeOps wide)

private theorem reg_store (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

set_option linter.unusedSimpArgs false in
private theorem run_store (wide : 4 < 2 ^ bits) (input : Input M) {s : State M}
    {n i : Nat} {B : Banks n workCap} (cursor : Cursor B i s) (inside : i < n)
    (word : B.rows + 5 * n < 2 ^ bits) (row : Row) (ready : Ready row s)
    (rowsAt : atCell s.data (B.descriptor + 3) B.rows) :
    ∃ t, run (storePhase wide).code input 18 (Phase.initial s) = some ⟨t, 18⟩ ∧
      Cursor B i t ∧ Written B i row t.data ∧
      (∀ addr, addr < B.rows + 5 * i ∨ B.rows + 5 * (i + 1) ≤ addr → t.data[addr]? = s.data[addr]?) := by
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  let addr := B.rows + 5 * i
  have index : I.reg 0 = i := cursor.index
  have count : I.reg 1 = n := cursor.count
  have base : I.reg 14 = B.descriptor := cursor.descriptor
  have out : I.cell (B.descriptor + 3) = some B.rows := rowsAt
  have a0 : B.rows + (i + i + (i + i) + i) = addr := by dsimp [addr]; omega
  have bL : I.reg 10 = row.birthLeft := ready.birthLeft
  have bR : I.reg 11 = row.birthRight := ready.birthRight
  have dL : I.reg 8 = row.dropLeft := ready.dropLeft
  have dR : I.reg 9 = row.dropRight := ready.dropRight
  have w : I.reg 2 = row.weight := ready.weight
  have fit := B.fits
  have desc := B.descriptorBefore
  have safe : Fits workCap (storeOps wide) I := by
    simp (disch := decide) only [storeOps, dir, small, List.cons_append, List.nil_append,
      Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same, reg_store, Fin.val_mk, index, base, out,
      a0, Option.isSome_some, Option.getD_some, true_and, and_true]
    dsimp [addr]
    omega
  obtain ⟨t, _, ran, _, _, rep⟩ := RamLayoutStraight.run_phase input s (storeOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  have evaluate (a : Nat) : (t.data[a]?).map Fin.val =
      (((((I.setCell addr row.birthLeft).setCell (addr + 1) row.birthRight).setCell
        (addr + 2) row.dropLeft).setCell (addr + 3) row.dropRight).setCell (addr + 4) row.weight).cell a := by
    rw [rep.2]
    simp (disch := decide) only [eval, storeOps, dir, small, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil, Op.eval, reg_same, reg_other, cell_same, reg_store,
      Fin.val_mk, index, base, out, a0, bL, bR, dL, dR, w, Option.getD_some]
    rfl
  refine ⟨t, ran, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [rep.1, RamLayoutStraight.eval_reg_eq (storeOps wide) I 0 (by simp [storeOps, dir, Op.destination]), index]
  · rw [rep.1, RamLayoutStraight.eval_reg_eq (storeOps wide) I 1 (by simp [storeOps, dir, Op.destination]), count]
  · rw [rep.1, RamLayoutStraight.eval_reg_eq (storeOps wide) I 14 (by simp [storeOps, dir, Op.destination]), base]
  · change (t.data[addr]?).map Fin.val = _
    rw [evaluate]
    simp (disch := omega) [Image.setCell]
  · change (t.data[addr+1]?).map Fin.val = _
    rw [evaluate]
    simp (disch := omega) [Image.setCell]
  · change (t.data[addr+2]?).map Fin.val = _
    rw [evaluate]
    simp (disch := omega) [Image.setCell]
  · change (t.data[addr+3]?).map Fin.val = _
    rw [evaluate]
    simp (disch := omega) [Image.setCell]
  · change (t.data[addr+4]?).map Fin.val = _
    rw [evaluate]
    simp [Image.setCell]
  · intro a outside
    have out : a < addr ∨ addr + 5 ≤ a := by dsimp [addr] at *; omega
    have b0 : a ≠ addr := by omega
    have b1 : a ≠ addr + 1 := by omega
    have b2 : a ≠ addr + 2 := by omega
    have b3 : a ≠ addr + 3 := by omega
    have b4 : a ≠ addr + 4 := by omega
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    rw [evaluate]
    simp only [Image.setCell, b0, b1, b2, b3, b4, ite_false]
    rfl

open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

private def selectorPhase : Phase M := pipelinePhase (picks.map Pick.phase)

/-- Read the original packed parent, depth and endpoint columns, copy
    inherited births by endpoint identity, and write both drops and the
    minimum. In particular, neither slot can mask a drop in the other. -/
def rowPhase (wide : 4 < 2 ^ bits) : Phase M :=
  pipelinePhase [loadPhase wide, selectorPhase, storePhase wide]

theorem run_row (wide : 4 < 2 ^ bits) (input : Input M) {s : State M}
    {n i : Nat} {B : Banks n workCap} (cursor : Cursor B i s)
    {F : JumpForest} {left right : Nat → Nat} (src : Sources B F left right s.data)
    (inside : i < n) (word : B.rows + 5 * n < 2 ^ bits)
    (rightWord : ∀ j < n, right j + 1 < 2 ^ bits)
    (row : Row) (parent : Written B (F.parentOf i) row s.data) :
    let p := F.parentOf i
    let result := nextRow n (F.depthOf i) (left i) (right i) (left p) (right p) row.birthLeft row.birthRight
    ∃ t work states, work ≤ 109 ∧
      run (rowPhase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (rowPhase wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ Cursor B i t ∧ Written B i result t.data ∧
      (∀ addr, addr < B.rows + 5 * i ∨ B.rows + 5 * (i + 1) ≤ addr → t.data[addr]? = s.data[addr]?) := by
  intro p result
  obtain ⟨a, read, loaded, dataA⟩ := run_load wide input cursor src inside word rightWord row parent
  obtain ⟨b, ops, limit, tests, kept, chosen, dataB⟩ := run_select input loaded
  obtain ⟨u, _, linkRegs, linkData, selectRun, _, _⟩ := run_pipeline tests
  have ranB : run (selectorPhase (hi := hi) (hw := hw)).code input ops (Phase.initial a) = some ⟨u, ops⟩ := by
    simpa only [selectorPhase, pipelinePhase_code] using selectRun
  have keptU : Cursor B i u := by
    constructor
    · rw [MicroTableBuild.linked_register_eq linkRegs, kept.index]
    · rw [MicroTableBuild.linked_register_eq linkRegs, kept.count]
    · rw [MicroTableBuild.linked_register_eq linkRegs, kept.descriptor]
  have chosenU : Ready result u := by
    constructor
    · rw [MicroTableBuild.linked_register_eq linkRegs, chosen.birthLeft]
    · rw [MicroTableBuild.linked_register_eq linkRegs, chosen.birthRight]
    · rw [MicroTableBuild.linked_register_eq linkRegs, chosen.dropLeft]
    · rw [MicroTableBuild.linked_register_eq linkRegs, chosen.dropRight]
    · rw [MicroTableBuild.linked_register_eq linkRegs, chosen.weight]
  obtain ⟨c, write, done, filled, keepData⟩ := run_store wide input keptU inside word result chosenU
    (by rw [linkData, dataB, dataA]; exact src.dirRows)
  let work := 39 + (ops + (18 + 1))
  have exec : PhasesRun input [loadPhase wide, selectorPhase, storePhase wide] s (Phase.initial c) work :=
    .cons read (.cons ranB (.cons write .nil))
  obtain ⟨t, states, finalRegs, finalData, ran, trace, peak⟩ := run_pipeline exec
  have final : t.regs = c.regs := finalRegs
  have codeEq : (rowPhase (hi := hi) (hw := hw) wide).code =
      pipeline [loadPhase wide, selectorPhase, storePhase wide] := pipelinePhase_code _
  rw [codeEq]
  refine ⟨t, work, states, by dsimp only [work]; omega, ran, trace, peak, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [MicroTableBuild.linked_register_eq final, done.index]
  · rw [MicroTableBuild.linked_register_eq final, done.count]
  · rw [MicroTableBuild.linked_register_eq final, done.descriptor]
  · rw [finalData, Phase.initial_data]; exact filled
  · intro addr outside
    rw [finalData, Phase.initial_data, keepData _ outside, linkData, dataB, dataA]

private def rootOps : List (Op bits) :=
  [.constant 0 0, .copy 2 1, .copy 8 1, .copy 9 1, .copy 10 1, .copy 11 1]

private def rootSetup : Phase M := RamLayoutStraight.phase rootOps

def rootPhase (wide : 4 < 2 ^ bits) : Phase M := rootSetup.link (storePhase wide)

/-- The artificial root contains neither endpoint. Its birth words use
    the same sentinel as its two missing drops. -/
theorem run_root (wide : 4 < 2 ^ bits) (input : Input M) (s : State M)
    {n : Nat} {B : Banks n workCap} (pos : 0 < n) (word : B.rows + 5 * n < 2 ^ bits)
    (count : (reg s 1).val = n) (directory : (reg s 14).val = B.descriptor)
    (rowsAt : atCell s.data (B.descriptor + 3) B.rows) :
    ∃ t states, run (rootPhase (hi := hi) (hw := hw) wide).code input 25 (Phase.initial s) = some ⟨t, 25⟩ ∧
      SuccessfulTrace (rootPhase wide).code input (Phase.initial s) states ⟨t, 25⟩ ∧
      tracePeakWords input states = footprint M ∧ Cursor B 0 t ∧ Written B 0 (missing n) t.data ∧
      (∀ addr, addr < B.rows ∨ B.rows + 5 ≤ addr → t.data[addr]? = s.data[addr]?) := by
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  obtain ⟨a, _, ra, _, _, state⟩ := RamLayoutStraight.run_phase input s rootOps
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ (by simp [rootOps, Fits, Op.fits])
  have c : I.reg 1 = n := count
  have dirVal : I.reg 14 = B.descriptor := directory
  have earlier : Cursor B 0 a ∧ Ready (missing n) a := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals
      rw [state.1]
      simp [eval, rootOps, Op.eval, Image.setReg, c, dirVal, missing]
  have memory : a.data = s.data := array_congr state.2
  obtain ⟨b, rb, done, built, frame⟩ := run_store wide input earlier.1 pos word
    (missing n) earlier.2 (by rw [memory]; exact rowsAt)
  let tail := storePhase (hi := hi) (hw := hw) wide
  obtain ⟨t, states, finalRegs, data, ran, trace, peak⟩ := run_linked_pair
    (rootSetup (hi := hi) (hw := hw)) tail.code (Nat.zero_lt_of_lt tail.haltFits) ra rb
  refine ⟨t, states, ran, trace, peak, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [MicroTableBuild.linked_register_eq finalRegs, done.index]
  · rw [MicroTableBuild.linked_register_eq finalRegs, done.count]
  · rw [MicroTableBuild.linked_register_eq finalRegs, done.descriptor]
  · rw [data]; exact built
  · intro addr outside
    rw [data, frame _ outside, memory]

end PaperB.StaticLookup.RamEndpointRows
