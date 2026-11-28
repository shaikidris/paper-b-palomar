module

public import PaperB.RamDropRowRead
public import PaperB.RamCompare
public import PaperB.RamQuotientCopy

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamDropSlots

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def moveLeaf (r : Fin 15) : Phase M := opsPhase [.copy r 14]
private def skip : Program M := #[.halt]

private def chooseSide (key : Fin 15) : Phase M :=
  Compare.branch (liftReg key) (liftReg 2) (moveLeaf 8).code (moveLeaf 9).code

def applySlot (key depth : Fin 15) : Phase M :=
  Compare.branch (liftReg 3) (liftReg depth) skip (chooseSide key).code

def SlotUpdate (v : Fin 15 → Nat) (key depth r : Fin 15) : Nat :=
  if v 3 < v depth then v r
  else if v key < v 2 then if r = 8 then v 14 else v r
  else if r = 9 then v 14 else v r

private theorem reg_frame {s t : State M} (same : t.regs = s.regs) (r : Fin 15) :
    (image t).reg r = (image s).reg r := by
  change (t.regs[r.val]'_).val = (s.regs[r.val]'_).val
  simp only [same]
  rfl

private theorem run_moveLeaf (input : Input M) (s : State M) (dst : Fin 15) :
    ∃ t, run (moveLeaf (hi := hi) (hw := hw) dst).code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      t.data = s.data ∧ ∀ r : Fin 15, (image t).reg r = if r = dst then (image s).reg 14 else (image s).reg r := by
  obtain ⟨t, ran, out⟩ := run_ops input s [.copy dst 14] ⟨trivial, trivial⟩
  refine ⟨t, ran, ?_, ?_⟩
  · apply Array.ext_getElem?
    intro j
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    exact congrArg (fun V : Image => V.cell j) out
  · intro r
    exact congrArg (fun V : Image => V.reg r) out

private theorem run_chooseSide (input : Input M) (s : State M) (key : Fin 15) :
    ∃ t, run (chooseSide (hi := hi) (hw := hw) key).code input 4 (Phase.initial s) = some ⟨t, 4⟩ ∧
      t.data = s.data ∧ ∀ r : Fin 15, (image t).reg r =
        if (image s).reg key < (image s).reg 2 then if r = 8 then (image s).reg 14 else (image s).reg r
        else if r = 9 then (image s).reg 14 else (image s).reg r := by
  let l : Phase M := moveLeaf 8
  let u : Phase M := moveLeaf 9
  let dst : Fin 15 := if (image s).reg key < (image s).reg 2 then 8 else 9
  obtain ⟨mid, rm, mem, args⟩ := run_moveLeaf input s dst
  have runSelected : run (if (reg s (liftReg key)).val < (reg s (liftReg 2)).val then l.code else u.code)
      input 2 (Phase.initial s) = some ⟨mid, 2⟩ := by
    change run (if (image s).reg key < (image s).reg 2 then l.code else u.code) _ _ _ = _
    unfold dst at rm
    by_cases side : (image s).reg key < (image s).reg 2
    · simpa only [ite_eq_left side, l] using rm
    · simpa only [ite_eq_right side, u] using rm
  obtain ⟨t, ran, regs, data⟩ := Compare.run_branch input s (liftReg key) (liftReg 2) l.code u.code runSelected
  refine ⟨t, ran, data.trans mem, ?_⟩
  intro r
  rw [reg_frame regs, args]
  unfold dst
  split <;> rfl

theorem run_applySlot (input : Input M) (s : State M) (key depth : Fin 15) :
    ∃ t cost, cost ≤ 6 ∧
      run (applySlot (hi := hi) (hw := hw) key depth).code input cost (Phase.initial s) = some ⟨t, cost⟩ ∧
      t.data = s.data ∧ ∀ r, (image t).reg r = SlotUpdate (image s).reg key depth r := by
  obtain ⟨u, cost, bound, exec, data, values⟩ :
      ∃ u cost, cost ≤ 4 ∧
      run (if (reg s (liftReg 3)).val < (reg s (liftReg depth)).val then skip else (chooseSide key).code)
        input cost (Phase.initial s) = some ⟨u, cost⟩ ∧ u.data = s.data ∧
      ∀ r, (image u).reg r = SlotUpdate (image s).reg key depth r := by
    change ∃ u cost, cost ≤ 4 ∧
      run (if (image s).reg 3 < (image s).reg depth then skip else (chooseSide key).code)
        input cost (Phase.initial s) = some ⟨u, cost⟩ ∧ u.data = s.data ∧
      ∀ r, (image u).reg r = SlotUpdate (image s).reg key depth r
    by_cases reject : (image s).reg 3 < (image s).reg depth
    · refine ⟨Phase.initial s, 1, by decide, ?_, rfl, ?_⟩
      · rw [ite_eq_left reject]
        exact (Steps.zero (Phase.initial s)).halts (step_halt_at rfl)
      · intro r
        unfold SlotUpdate
        rw [ite_eq_left reject]
        rfl
    · obtain ⟨u, branch, mem, values⟩ := run_chooseSide input s key
      refine ⟨u, 4, by decide, ?_, mem, ?_⟩
      · rw [ite_eq_right reject]; exact branch
      · intro r
        unfold SlotUpdate
        rw [ite_eq_right reject]
        exact values r
  obtain ⟨t, ran, regs, mem⟩ := Compare.run_branch input s (liftReg 3) (liftReg depth)
    skip (chooseSide key).code exec
  exact ⟨t, cost+2, by omega, ran, mem.trans data, fun r => (reg_frame regs r).trans (values r)⟩

theorem SlotUpdate.keep (v : Fin 15 → Nat) (key depth r : Fin 15) (left : r ≠ 8) (right : r ≠ 9) :
    SlotUpdate v key depth r = v r := by simp [SlotUpdate, left, right]

private def bump (wide : 1 < 2^bits) : Phase M :=
  opsPhase [.constant 0 ⟨1, wide⟩, .add 14 14 0]

private theorem run_bump (wide : 1 < 2^bits) (input : Input M) (s : State M)
    (fit : (image s).reg 14+1 < 2^bits) :
    ∃ t, run (bump (hi := hi) (hw := hw) wide).code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      t.data = s.data ∧ (image t).reg 14 = (image s).reg 14+1 ∧
      ∀ r, r ≠ 0 → r ≠ 14 → (image t).reg r = (image s).reg r := by
  have safe : Fits workCap [.constant 0 ⟨1, wide⟩, .add 14 14 0] (image s) := ⟨trivial, fit, trivial⟩
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t, ran, ?_, congrArg (fun V : Image => V.reg 14) eq, ?_⟩
  · apply Array.ext_getElem?
    intro j
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    exact congrArg (fun V : Image => V.cell j) eq
  · intro r a b
    rw [congrArg (fun V : Image => V.reg r) eq]
    simp [eval, Op.eval, Image.setReg, a, b]

end PaperB.StaticLookup.RamDropSlots

namespace PaperB.StaticLookup.RamDropSlots

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image seedPipeline seedPipeline_code)
open RamEndpointRows (Banks)
open RamCanonicalDrops (Numbering PackedDrops)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- Process a reported edge. Register 2 holds the larger starting
endpoint's code and register 3 holds the starting depth. Registers 8
and 9 accumulate the leaf IDs for the two starting endpoints. -/
def applyEdge (wide : 3 < 2^bits) : Phase M :=
  seedPipeline [readEdge wide, applySlot 11 12, bump (by omega), applySlot 10 13]

def updateLower (old pivot threshold key depth leaf : Nat) : Nat :=
  if depth ≤ threshold ∧ key < pivot then leaf else old

def updateUpper (old pivot threshold key depth leaf : Nat) : Nat :=
  if depth ≤ threshold ∧ pivot ≤ key then leaf else old

private theorem SlotUpdate.lower (v : Fin 15 → Nat) (key depth : Fin 15) :
    SlotUpdate v key depth 8 = updateLower (v 8) (v 2) (v 3) (v key) (v depth) (v 14) := by
  unfold SlotUpdate updateLower
  by_cases band : v 3 < v depth
  · have no : ¬ v depth ≤ v 3 := by omega
    simp [band, no]
  · have yes : v depth ≤ v 3 := by omega
    by_cases before : v key < v 2 <;> simp [band, yes, before]

private theorem SlotUpdate.upper (v : Fin 15 → Nat) (key depth : Fin 15) :
    SlotUpdate v key depth 9 = updateUpper (v 9) (v 2) (v 3) (v key) (v depth) (v 14) := by
  unfold SlotUpdate updateUpper
  by_cases band : v 3 < v depth
  · have no : ¬ v depth ≤ v 3 := by omega
    simp [band, no]
  · have yes : v depth ≤ v 3 := by omega
    by_cases before : v key < v 2
    · have no : ¬ v 2 ≤ v key := by omega
      simp [band, yes, before, no]
    · have pass : v 2 ≤ v key := by omega
      simp [band, yes, before, pass]

theorem run_applyEdge {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F} (D : Numbering H rank F valid)
    (wide : 3 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (B : Banks F.size workCap)
    (keyFit : H.vertexCount < 2^bits) (sitesFit : 4*F.size+1 ≤ 2^bits)
    (tables : KeyColumns D B s.data) (rows : PackedDrops D B s.data)
    (e : Fin F.size) (seen : (image s).reg 0 = e.val)
    (rb : (image s).reg 4 = B.records) (lb : (image s).reg 5 = B.left)
    (sb : (image s).reg 6 = B.right) (db : (image s).reg 7 = B.rows) :
    let pivot := (image s).reg 2
    let cut := (image s).reg 3
    let row := D.row (D.image e)
    let left := D.left (F.parentOf e.val)
    let right := D.right (F.parentOf e.val)+1
    let leaf := (Occurrence.Site.drop e 0).id.val
    ∃ t work, work ≤ 41 ∧
      run (applyEdge (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      t.data = s.data ∧ (∀ r : Fin 15, 1 ≤ r.val → r.val ≤ 7 → (image t).reg r = (image s).reg r) ∧
      (image t).reg 8 = updateLower (updateLower ((image s).reg 8) pivot cut left row.dropLeft leaf)
        pivot cut right row.dropRight (leaf+1) ∧
      (image t).reg 9 = updateUpper (updateUpper ((image s).reg 9) pivot cut left row.dropLeft leaf)
        pivot cut right row.dropRight (leaf+1) := by
  intro pivot cut row left right leaf
  obtain ⟨a, ra, fields, ma, keptA⟩ :=
    run_readEdge D wide word input s B keyFit tables rows e seen rb lb sb db
  have a7 (r : Fin 15) (lo : 1 ≤ r.val) (hi : r.val ≤ 9) :
      (image a).reg r = (image s).reg r := congrArg Fin.val (keptA r lo hi)
  have a11 : (image a).reg 11 = left := fields.leftKey
  have a10 : (image a).reg 10 = right := fields.rightKey
  have a12 : (image a).reg 12 = row.dropLeft := fields.leftDepth
  have a13 : (image a).reg 13 = row.dropRight := fields.rightDepth
  have a14 : (image a).reg 14 = leaf := fields.firstLeaf
  obtain ⟨b, wb, cb, rb, mb, outB⟩ := run_applySlot input a 11 12
  have bkeep (r : Fin 15) (l : r ≠ 8) (u : r ≠ 9) : (image b).reg r = (image a).reg r :=
    (outB r).trans (SlotUpdate.keep _ _ _ _ l u)
  have bL : (image b).reg 8 = updateLower ((image s).reg 8) pivot cut left row.dropLeft leaf := by
    rw [outB, SlotUpdate.lower, a7 8 (by decide) (by decide), a7 2 (by decide) (by decide),
      a7 3 (by decide) (by decide), a11, a12, a14]
  have bR : (image b).reg 9 = updateUpper ((image s).reg 9) pivot cut left row.dropLeft leaf := by
    rw [outB, SlotUpdate.upper, a7 9 (by decide) (by decide), a7 2 (by decide) (by decide),
      a7 3 (by decide) (by decide), a11, a12, a14]
  have fit : (image b).reg 14+1 < 2^bits := by
    rw [bkeep 14 (by decide) (by decide), a14]
    have upper := e.isLt
    dsimp only [leaf, Occurrence.Site.id]
    omega
  let unit : 1 < 2^bits := by omega
  obtain ⟨c, rc, mc, c14, ckeep⟩ := run_bump unit input b fit
  have cv14 : (image c).reg 14 = leaf+1 := by rw [c14, bkeep 14 (by decide) (by decide), a14]
  have cv (r : Fin 15) (l : r ≠ 8) (u : r ≠ 9) (z : r ≠ 0) (f : r ≠ 14) :
      (image c).reg r = (image a).reg r := (ckeep r z f).trans (bkeep r l u)
  obtain ⟨d, wd, cd, rd, md, outD⟩ := run_applySlot input c 10 13
  have phases : PhasesRun input [readEdge wide, applySlot 11 12, bump unit, applySlot 10 13]
      s (Phase.initial d) (25+(wb+(3+(wd+1)))) := .cons ra (.cons rb (.cons rc (.cons rd .nil)))
  obtain ⟨t, _, regs, mem, ran, _, _⟩ := run_pipeline phases
  rw [← seedPipeline_code] at ran
  rw [Phase.initial_data] at mem
  have actual (r : Fin 15) : (image t).reg r = (image d).reg r := reg_frame regs r
  refine ⟨t, 25+(wb+(3+(wd+1))), by omega, ran, mem.trans (md.trans (mc.trans (mb.trans ma))), ?_, ?_, ?_⟩
  · intro r lo hi
    have l : r ≠ 8 := fun e => by rw [e] at hi; omega
    have u : r ≠ 9 := fun e => by rw [e] at hi; omega
    have z : r ≠ 0 := fun e => by rw [e] at lo; omega
    have f : r ≠ 14 := fun e => by rw [e] at hi; omega
    rw [actual, outD, SlotUpdate.keep _ _ _ _ l u, cv r l u z f]
    exact a7 r lo (by omega)
  · rw [actual, outD, SlotUpdate.lower, cv 2 (by decide) (by decide) (by decide) (by decide),
      cv 3 (by decide) (by decide) (by decide) (by decide),
      cv 10 (by decide) (by decide) (by decide) (by decide),
      cv 13 (by decide) (by decide) (by decide) (by decide),
      a7 2 (by decide) (by decide), a7 3 (by decide) (by decide), a10, a13, cv14,
      ckeep 8 (by decide) (by decide), bL]
  · rw [actual, outD, SlotUpdate.upper, cv 2 (by decide) (by decide) (by decide) (by decide),
      cv 3 (by decide) (by decide) (by decide) (by decide),
      cv 10 (by decide) (by decide) (by decide) (by decide),
      cv 13 (by decide) (by decide) (by decide) (by decide),
      a7 2 (by decide) (by decide), a7 3 (by decide) (by decide), a10, a13, cv14,
      ckeep 9 (by decide) (by decide), bR]

end PaperB.StaticLookup.RamDropSlots
