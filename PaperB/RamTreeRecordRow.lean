module

public import PaperB.RamLevelTableBuild
public import PaperB.RamForestDepthSeek
public import PaperB.RamEndpointSelect

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

namespace PaperB.StaticLookup.RamTreeRecords

open LabelledQuotient
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.DepthSeek (Records)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open RamEndpointSelect (Pick)

structure Banks (N cap : Nat) where
  parent : Nat
  records : Nat
  apart : parent + N ≤ records
  fits : records + 5*N ≤ cap

variable {N cap : Nat}

def Banks.rank (B : Banks N cap) : Nat := B.records + 3*N
def Banks.depth (B : Banks N cap) : Nat := B.rank + N
def Banks.limit (B : Banks N cap) : Nat := B.depth + N

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

def ParentAt (B : Banks N cap) (parent : Fin N → Fin N) (data : Array (Word bits)) : Prop :=
  ∀ v, atCell data (B.parent + v.val) (parent v).val

structure Cursor (B : Banks N workCap) (i : Nat) (s : State M) : Prop where
  size : (reg s 0).val = N
  parent : (reg s 1).val = B.parent
  records : (reg s 2).val = B.records
  rank : (reg s 3).val = B.rank
  depth : (reg s 4).val = B.depth
  one : (reg s 5).val = 1
  next : (reg s 6).val = i
  address : (reg s 14).val = B.records + 3*i

theorem Cursor.carry {B : Banks N workCap} {s t : State M} {i : Nat}
    (old : Cursor B i s) (regs : ∀ r, reg t r = reg s r) : Cursor B i t :=
  ⟨by rw [regs, old.size], by rw [regs, old.parent], by rw [regs, old.records],
    by rw [regs, old.rank], by rw [regs, old.depth], by rw [regs, old.one],
    by rw [regs, old.next], by rw [regs, old.address]⟩

structure Row (B : Banks N cap) (i d : Nat) (data : Array (Word bits)) : Prop where
  rank : atCell data (B.rank + i) i
  depth : atCell data (B.depth + i) d

private def image (s : State M) : Image :=
  ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩

private theorem regSame (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem regOther (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem regCell (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

private theorem cellReg (I : Image) (r : Fin 15) (v a : Nat) :
    (I.setReg r v).cell a = I.cell a := rfl

private theorem commuteWrite (I : Image) (r : Fin 15) (v a w : Nat) :
    (I.setReg r v).setCell a w = (I.setCell a w).setReg r v := rfl

private theorem keepCell {s t : State M} (j : Nat)
    (same : (t.data[j]?).map Fin.val = (s.data[j]?).map Fin.val) :
    t.data[j]? = s.data[j]? :=
  Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq) same

private def readOps : List (Op bits) :=
  [.add 13 1 6, .read 7 13,
    .add 13 7 7, .add 13 13 7, .add 13 13 2, .add 13 13 5, .read 8 13, .add 13 13 5, .read 9 13,
    .add 13 9 9, .add 13 13 9, .add 13 13 2, .add 13 13 5, .read 10 13, .add 13 13 5, .read 11 13,
    .add 13 11 11, .add 13 13 11, .add 13 13 2, .add 13 13 5, .read 12 13,
    .subtract 12 10 12, .subtract 10 8 10, .constant 9 0]

private def reads : Phase M := RamLayoutStraight.phase readOps
private def firstLength (F : JumpForest) (p : Nat) : Nat := F.depthOf p - F.depthOf (F.jumpOf p)
private def nextJump (F : JumpForest) (p : Nat) : Nat := F.jumpOf (F.jumpOf p)
private def nextLength (F : JumpForest) (p : Nat) : Nat :=
  F.depthOf (F.jumpOf p) - F.depthOf (nextJump F p)

private def cursorReg (r : Fin 15) : Prop := r.val ≤ 6 ∨ r = 14

private theorem cursorKeep {B : Banks N workCap} {i : Nat} {s t : State M} (old : Cursor B i s)
    (regs : ∀ r, cursorReg r → reg t r = reg s r) : Cursor B i t :=
  ⟨by rw [regs 0 (Or.inl (by decide)), old.size], by rw [regs 1 (Or.inl (by decide)), old.parent],
    by rw [regs 2 (Or.inl (by decide)), old.records], by rw [regs 3 (Or.inl (by decide)), old.rank],
    by rw [regs 4 (Or.inl (by decide)), old.depth], by rw [regs 5 (Or.inl (by decide)), old.one],
    by rw [regs 6 (Or.inl (by decide)), old.next], by rw [regs 14 (Or.inr rfl), old.address]⟩

private theorem keepRead (r : Fin 15) (keep : cursorReg r) :
    some r ∉ (readOps (bits := bits)).map Op.destination := by
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 14 := by
    rcases keep with small | eq
    · simp only [← Fin.val_inj]; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr eq))))))
  rcases cases with h | h | h | h | h | h | h | h <;> subst r <;> simp [readOps, Op.destination]

private structure ReadReady (F : JumpForest) (p : Nat) (s : State M) : Prop where
  parent : (reg s 7).val = p
  depth : (reg s 8).val = F.depthOf p
  zero : (reg s 9).val = 0
  firstLen : (reg s 10).val = firstLength F p
  jump : (reg s 11).val = nextJump F p
  nextLen : (reg s 12).val = nextLength F p

private theorem shiftPack (b v : Nat) : v+v+v+b = b + 3*v := by omega

set_option linter.unusedSimpArgs false in
private theorem run_reads (input : Input M) (s : State M) (B : Banks N workCap)
    (parent : Fin N → Fin N) (F : JumpForest) (v : Fin N)
    (cursor : Cursor B v.val s) (parents : ParentAt B parent s.data)
    (rows : Records B.records F s.data) (old : (parent v).val < F.size) (size : F.size = v.val) :
    ∃ t, run reads.code input 25 (Phase.initial s) = some ⟨t, 25⟩ ∧
      Cursor B v.val t ∧ ReadReady F (parent v).val t ∧ t.data = s.data := by
  let p := (parent v).val
  let a := F.jumpOf p
  let b := F.jumpOf a
  let I := image s
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have pa : I.reg 1 = B.parent := cursor.parent
  have recBase : I.reg 2 = B.records := cursor.records
  have one : I.reg 5 = 1 := cursor.one
  have ix : I.reg 6 = v.val := cursor.next
  have pv : I.cell (B.parent + v.val) = some p := parents v
  have aFit : a < F.size := rows.valid.jumpOf_lt_size old
  have bFit : b < F.size := rows.valid.jumpOf_lt_size aFit
  have dP : I.cell (B.records + 3*p + 1) = some (F.depthOf p) := by
    have addr : B.records + 3*p + 1 = B.records + 1 + 3*p := by omega
    rw [addr]; exact rows.depth _ old
  have dA : I.cell (B.records + 3*a + 1) = some (F.depthOf a) := by
    have addr : B.records + 3*a + 1 = B.records + 1 + 3*a := by omega
    rw [addr]; exact rows.depth _ aFit
  have dB : I.cell (B.records + 3*b + 1) = some (F.depthOf b) := by
    have addr : B.records + 3*b + 1 = B.records + 1 + 3*b := by omega
    rw [addr]; exact rows.depth _ bFit
  have jP : I.cell (B.records + 3*p + 1 + 1) = some a := by
    have addr : B.records + 3*p + 1 + 1 = B.records + 2 + 3*p := by omega
    rw [addr]; exact rows.jump _ old
  have jA : I.cell (B.records + 3*a + 1 + 1) = some b := by
    have addr : B.records + 3*a + 1 + 1 = B.records + 2 + 3*a := by omega
    rw [addr]; exact rows.jump _ aFit
  have first : F.depthOf a ≤ F.depthOf p := (record_fields_bounded rows.valid old).2.2.2
  have next : F.depthOf b ≤ F.depthOf a := (record_fields_bounded rows.valid aFit).2.2.2
  have fit := B.fits
  have separated := B.apart
  have before := v.isLt
  have safe : Fits workCap (readOps (bits := bits)) I := by
    simp (disch := decide) only [readOps, Fits, Op.fits, Op.eval, regSame, regOther,
      cellReg, Fin.val_zero, recBase, pa, one, ix, pv, Option.isSome_some, Option.getD_some,
      shiftPack, dP, dA, dB, jP, jA, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s readOps init safe
  have frame (r : Fin 15) (keep : cursorReg r) : reg t r = reg s r := by
    apply Fin.ext
    rw [out.1, RamLayoutStraight.eval_reg_eq _ _ _ (keepRead r keep)]; rfl
  have q7 : (eval (readOps (bits := bits)) I).reg 7 = p := by
    simp (disch := decide) only [eval, readOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, recBase, pa, one, ix, pv, dP, dA, dB, jP, jA, shiftPack, Option.getD_some]
  have q8 : (eval (readOps (bits := bits)) I).reg 8 = F.depthOf p := by
    simp (disch := decide) only [eval, readOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, recBase, pa, one, ix, pv, dP, dA, dB, jP, jA, shiftPack, Option.getD_some]
  have q10 : (eval (readOps (bits := bits)) I).reg 10 = firstLength F p := by
    simp (disch := decide) only [eval, readOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, recBase, pa, one, ix, pv, dP, dA, dB, jP, jA, shiftPack, Option.getD_some,
      firstLength]
    rfl
  have q11 : (eval (readOps (bits := bits)) I).reg 11 = nextJump F p := by
    simp (disch := decide) only [eval, readOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, recBase, pa, one, ix, pv, dP, dA, dB, jP, jA, shiftPack, Option.getD_some, nextJump]
    rfl
  have q12 : (eval (readOps (bits := bits)) I).reg 12 = nextLength F p := by
    simp (disch := decide) only [eval, readOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, recBase, pa, one, ix, pv, dP, dA, dB, jP, jA, shiftPack, Option.getD_some,
      nextLength, nextJump]
    rfl
  exact ⟨t, ran, cursorKeep cursor frame,
    ⟨(out.1 7).trans q7, (out.1 8).trans q8, out.1 9, (out.1 10).trans q10, (out.1 11).trans q11,
      (out.1 12).trans q12⟩, Array.ext_getElem? (fun x => keepCell x (out.2 x))⟩

private def picks : List Pick := [⟨true, 10, 12, 11, 11, 7⟩, ⟨false, 9, 10, 11, 11, 7⟩]

private structure WriteReady (F : JumpForest) (p : Nat) (s : State M) : Prop where
  parent : (reg s 7).val = p
  depth : (reg s 8).val = F.depthOf p
  jump : (reg s 11).val = (F.mkAppendedRecord p).jump

private def select : Phase M := pipelinePhase (picks.map Pick.phase)

set_option linter.unusedSimpArgs false in
private theorem run_select (input : Input M) (s : State M) (B : Banks N workCap)
    (F : JumpForest) (p i : Nat) (cursor : Cursor B i s) (ready : ReadReady F p s) :
    ∃ t work, work ≤ 11 ∧ run select.code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Cursor B i t ∧ WriteReady F p t ∧ t.data = s.data := by
  obtain ⟨a, work, bound, phases, regs, mem⟩ := RamEndpointSelect.run_picks input s picks
  obtain ⟨t, _, regsT, memT, exec, _, _⟩ := run_pipeline phases
  have value (r : Fin 15) :
      (reg t r).val = (picks.foldl Pick.eval (fun j => (reg s j).val)) r :=
    (congrArg Fin.val (MicroTableBuild.linked_register_eq regsT r)).trans (regs r)
  have keep (r : Fin 15) (h : r ≠ 11) : (reg t r).val = (reg s r).val := by
    rw [value]
    simp [picks, Pick.eval, h]
  have frame (r : Fin 15) (h : cursorReg r) : reg t r = reg s r := by
    apply Fin.ext
    apply keep
    intro eq
    subst r
    exact (by unfold cursorReg; decide : ¬cursorReg 11) h
  refine ⟨t, work, bound, ?_, cursorKeep cursor frame,
    ⟨(keep 7 (by decide)).trans ready.parent, (keep 8 (by decide)).trans ready.depth, ?_⟩, memT.trans mem⟩
  · simpa only [select, pipelinePhase_code] using exec
  · have rule : (F.mkAppendedRecord p).jump =
        if 0 < firstLength F p ∧ firstLength F p = nextLength F p then nextJump F p else p := rfl
    rw [rule, value 11]
    by_cases zero : firstLength F p = 0
    · simp [picks, Pick.eval, ready.parent, ready.zero, ready.firstLen, ready.nextLen, zero]
    · have pos : 0 < firstLength F p := Nat.pos_of_ne_zero zero
      by_cases same : firstLength F p = nextLength F p
      · simp [picks, Pick.eval, ready.parent, ready.zero, ready.firstLen, ready.nextLen,
          ready.jump, ← same, zero, pos]
      · simp [picks, Pick.eval, ready.parent, ready.zero, ready.firstLen, ready.nextLen,
          ready.jump, zero, pos, same]

/-- The addresses touched by a single packed row. -/
def OutsideRow (B : Banks N cap) (i j : Nat) : Prop :=
  (j < B.records + 3*i ∨ B.records + 3*i + 3 ≤ j) ∧
  j ≠ B.rank + i ∧ j ≠ B.depth + i

private def writeOps : List (Op bits) :=
  [.add 8 8 5, .store 14 7, .add 13 14 5, .store 13 8, .add 13 13 5, .store 13 11,
    .add 14 13 5, .add 13 3 6, .store 13 6, .add 13 4 6, .store 13 8, .add 6 6 5]

private def writes : Phase M := RamLayoutStraight.phase writeOps

set_option linter.unusedSimpArgs false in
private theorem run_writes (input : Input M) (s : State M) (B : Banks N workCap)
    (F : JumpForest) (p : Nat) (v : Fin N) (cursor : Cursor B v.val s) (ready : WriteReady F p s)
    (rows : Records B.records F s.data) (old : p < F.size) (size : F.size = v.val) :
    ∃ t, run writes.code input 13 (Phase.initial s) = some ⟨t, 13⟩ ∧
      Cursor B (v.val+1) t ∧ Records B.records (F.appendLeaf p) t.data ∧
      Row B v.val (F.depthOf p + 1) t.data ∧
      (∀ j, OutsideRow B v.val j → t.data[j]? = s.data[j]?) := by
  let I := image s
  let dp := F.depthOf p + 1
  let jump := (F.mkAppendedRecord p).jump
  let start := B.records + 3*v.val
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have rank : I.reg 3 = B.rank := cursor.rank
  have depth : I.reg 4 = B.depth := cursor.depth
  have one : I.reg 5 = 1 := cursor.one
  have ix : I.reg 6 = v.val := cursor.next
  have addr : I.reg 14 = start := cursor.address
  have par : I.reg 7 = p := ready.parent
  have dep : I.reg 8 = F.depthOf p := ready.depth
  have jmp : I.reg 11 = jump := ready.jump
  have depWord : F.depthOf p ≤ F.size - 1 := (record_fields_bounded rows.valid old).2.1
  have fit := B.fits
  have vFit := v.isLt
  have safe : Fits workCap (writeOps (bits := bits)) I := by
    simp (disch := decide) only [writeOps, Fits, Op.fits, Op.eval, regSame, regOther, regCell,
      rank, depth, one, ix, addr, par, dep, jmp, true_and, and_true]
    unfold start Banks.depth Banks.rank
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s writeOps init safe
  have cells (j : Nat) : (t.data[j]?).map Fin.val =
      (((((I.setCell start p).setCell (start+1) dp).setCell (start+1+1) jump).setCell
        (B.rank+v.val) v.val).setCell (B.depth+v.val) dp).cell j := by
    rw [out.2]
    simp (disch := decide) only [eval, writeOps, List.foldl_cons, List.foldl_nil, Op.eval, regSame,
      regOther, regCell, cellReg, commuteWrite, rank, depth, one, ix, addr, par, dep, jmp, dp]
  have frame (j : Nat) (outside : OutsideRow B v.val j) : t.data[j]? = s.data[j]? := by
    apply keepCell
    rw [cells]
    have r0 : j ≠ start := by unfold OutsideRow at outside; dsimp [start]; omega
    have r1 : j ≠ start+1 := by unfold OutsideRow at outside; dsimp [start]; omega
    have r2 : j ≠ start+1+1 := by unfold OutsideRow at outside; dsimp [start]; omega
    simp only [Image.setCell, r0, r1, r2, outside.2.1, outside.2.2, ite_false]
    rfl
  have rowFit (k : Nat) (kFit : k < 3) : start + k < B.rank := by
    unfold start Banks.rank; omega
  have misses (k : Nat) (hk : k < 3) :
      start + k ≠ B.rank + v.val ∧ start + k ≠ B.depth + v.val := by
    have below := rowFit k hk
    unfold Banks.depth
    exact ⟨by omega, by omega⟩
  have new0 : atCell t.data start p := by
    obtain ⟨x, y⟩ := misses 0 (by decide)
    rw [Nat.add_zero] at x y
    unfold atCell
    rw [cells]
    have l : start ≠ start+1 := by omega
    have r : start ≠ start+1+1 := by omega
    simp [Image.setCell, x, y, l, r]
  have new1 : atCell t.data (start+1) dp := by
    obtain ⟨x, y⟩ := misses 1 (by decide)
    unfold atCell
    rw [cells]
    have r : start+1 ≠ start+1+1 := by omega
    simp only [Image.setCell, x, y, r, ite_false, ite_true]
  have new2 : atCell t.data (start+2) jump := by
    obtain ⟨x, y⟩ := misses 2 (by decide)
    unfold atCell
    rw [cells]
    have r : start+2 = start+1+1 := by omega
    simp only [Image.setCell, x, y, r, ite_false, ite_true]
  have oldCell (j k : Nat) (before : j < v.val) (off : k < 3) :
      t.data[B.records + 3*j+k]? = s.data[B.records + 3*j+k]? := by
    apply frame
    unfold OutsideRow Banks.depth Banks.rank
    exact ⟨Or.inl (by omega), by omega, by omega⟩
  have ext : Records B.records (F.appendLeaf p) t.data := by
    have last := F.size_appendLeaf p
    refine ⟨.appendLeaf rows.valid old, by rw [last, t.data_size]; change B.records + 3 * (F.size+1) ≤ workCap; omega, ?_, ?_, ?_⟩
    · intro j inRange
      by_cases eq : j = F.size
      · subst j
        have joined := recordAt_appendLeaf_new F p
        rw [JumpForest.parentOf, joined, size]
        exact new0
      · have prior : j < F.size := by omega
        rw [parentOf_appendLeaf_old F p prior, ← Nat.add_zero (B.records + 3*j), oldCell _ 0 (by omega) (by decide), Nat.add_zero]
        exact rows.parent _ prior
    · intro j inRange
      have addrEq : B.records + 1 + 3*j = B.records + 3*j + 1 := by omega
      rw [addrEq]
      by_cases eq : j = F.size
      · subst j
        rw [JumpForest.depthOf, recordAt_appendLeaf_new F p, size]
        exact new1
      · have prior : j < F.size := by omega
        rw [depthOf_appendLeaf_old F p prior, oldCell _ 1 (by omega) (by decide), ← addrEq]
        exact rows.depth _ prior
    · intro j inRange
      have addrEq : B.records + 2 + 3*j = B.records + 3*j + 2 := by omega
      rw [addrEq]
      by_cases eq : j = F.size
      · subst j
        rw [JumpForest.jumpOf, recordAt_appendLeaf_new F p, size]
        exact new2
      · have prior : j < F.size := by omega
        rw [jumpOf_appendLeaf_old F p prior, oldCell _ 2 (by omega) (by decide), ← addrEq]
        exact rows.jump _ prior
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ext, ⟨?_, ?_⟩, frame⟩
  · exact (out.1 0).trans cursor.size
  · exact (out.1 1).trans cursor.parent
  · exact (out.1 2).trans cursor.records
  · exact (out.1 3).trans cursor.rank
  · exact (out.1 4).trans cursor.depth
  · exact (out.1 5).trans cursor.one
  · rw [out.1 6]
    change I.reg 6 + I.reg 5 = v.val+1
    rw [ix, one]
  · rw [out.1 14]
    change I.reg 14 + I.reg 5 + I.reg 5 + I.reg 5 = B.records + 3*(v.val+1)
    rw [addr, one]
    unfold start
    omega
  · unfold atCell
    rw [cells]
    have diff : B.rank ≠ B.depth := by unfold Banks.depth; omega
    simp [Image.setCell, diff]
  · unfold atCell
    rw [cells]
    simp [Image.setCell, dp]

def rowPhase : Phase M := pipelinePhase [reads, select, writes]

theorem run_row (input : Input M) (s : State M) (B : Banks N workCap)
    (parent : Fin N → Fin N) (F : JumpForest) (v : Fin N)
    (cursor : Cursor B v.val s) (parents : ParentAt B parent s.data)
    (rows : Records B.records F s.data) (old : (parent v).val < F.size) (size : F.size = v.val) :
    ∃ t work, work ≤ 50 ∧ run rowPhase.code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Cursor B (v.val+1) t ∧ Records B.records (F.appendLeaf (parent v).val) t.data ∧
      Row B v.val (F.depthOf (parent v).val + 1) t.data ∧
      (∀ j, OutsideRow B v.val j → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, ra, ca, read, ma⟩ := run_reads input s B parent F v cursor parents rows old size
  obtain ⟨b, wb, cost, rb, cb, ready, mb⟩ := run_select input a B F (parent v).val v.val ca read
  obtain ⟨c, rc, cc, rec, rn, mc⟩ := run_writes input b B F (parent v).val v cb ready
    (by rw [mb, ma]; exact rows) old size
  have phases : PhasesRun input [reads, select, writes] s (Phase.initial c) (25+(wb+(13+1))) :=
    .cons ra (.cons rb (.cons rc .nil))
  obtain ⟨t, _, regs, mem, ran, _, _⟩ := run_pipeline phases
  refine ⟨t, 25+(wb+(13+1)), by omega, ?_, cc.carry
    (MicroTableBuild.linked_register_eq regs), ?_, ?_, ?_⟩
  · simpa only [rowPhase, pipelinePhase_code] using ran
  · rwa [mem, Phase.initial_data]
  · rwa [mem, Phase.initial_data]
  · intro j outside
    rw [mem, Phase.initial_data, mc j outside, mb, ma]

end PaperB.StaticLookup.RamTreeRecords
