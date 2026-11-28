module

public import PaperB.RamWeightedWindow
public import PaperB.RamQuotientCopyOps

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamWeightedWindow

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout arena)
open RamStaticTreeBanks (tourWords)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval)
open RamQuotientSeed (image opsPhase run_ops)
open Reconstruction.UnionForest (nodeCount)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- A directory has one word for each scalar used by the weighted reader.
The offsets are relative to its selected resident window. -/
def callFields (n : Nat) : Fin 9 → Nat :=
  fun i => #[n, (treeSource n).first, (treeSource n).visits,
    (arena n).columns.labels, (arena n).weights.base, (treePlacement n).tourDepth + tourWords (nodeCount n),
    (treePlacement n).minTable,
    (treePlacement n).blockDesc + 4*blockCount (tourWords (nodeCount n)) (blockWidth (tourWords (nodeCount n))),
    (treePlacement n).tourDepth][i.val]'i.isLt

def CallDirectory (n base : Nat) (data : Array (Word bits)) : Prop :=
  ∀ i : Fin 9, atCell data (base+i.val) (callFields n i)

private def loadOps (wide : 1 < 2^bits) : List (Op bits) :=
  [.constant 1 ⟨1, wide⟩,
   .read 7 9, .add 9 9 1, .read 2 9, .add 9 9 1, .read 3 9, .add 9 9 1,
   .read 5 9, .add 9 9 1, .read 6 9, .add 9 9 1, .read 0 9, .add 9 9 1,
   .read 12 9, .add 9 9 1, .read 13 9, .add 9 9 1, .read 14 9]

/-- The directory address comes in register 9. The two query vertices
and the controller's register 8 are preserved. -/
def loadCall (wide : 1 < 2^bits) : Phase M := opsPhase (loadOps wide)

set_option linter.unusedSimpArgs false in
theorem run_loadCall (wide : 1 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) {n base : Nat} (x y : Fin n)
    (room : base+9 ≤ workCap)
    (address : (reg s (liftReg 9)).val = base)
    (left : (reg s (liftReg 10)).val = x.val)
    (right : (reg s (liftReg 11)).val = y.val)
    (dir : CallDirectory n base s.data) :
    ∃ t, run (loadCall (hi := hi) (hw := hw) wide).code input 19 (Phase.initial s) = some ⟨t, 19⟩ ∧
      Call n x y t ∧ t.data = s.data ∧ reg t (liftReg 8) = reg s (liftReg 8) := by
  let I := image s
  have addr : I.reg 9 = base := address
  have h0 : I.cell base = some (callFields n 0) := dir 0
  have h1 : I.cell (base+1) = some (callFields n 1) := dir 1
  have h2 : I.cell (base+1+1) = some (callFields n 2) := dir 2
  have h3 : I.cell (base+1+1+1) = some (callFields n 3) := dir 3
  have h4 : I.cell (base+1+1+1+1) = some (callFields n 4) := dir 4
  have h5 : I.cell (base+1+1+1+1+1) = some (callFields n 5) := dir 5
  have h6 : I.cell (base+1+1+1+1+1+1) = some (callFields n 6) := dir 6
  have h7 : I.cell (base+1+1+1+1+1+1+1) = some (callFields n 7) := dir 7
  have h8 : I.cell (base+1+1+1+1+1+1+1+1) = some (callFields n 8) := dir 8
  have safe : Fits workCap (loadOps wide) I := by
    simp [loadOps, Fits, Op.fits, Op.eval, Image.setReg, addr, Nat.add_zero] at h0 ⊢
    simp [h0,h1,h2,h3,h4,h5,h6,h7,h8]
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s (loadOps wide) safe
  have out (r : Fin 15) : (reg t (liftReg r)).val = (eval (loadOps wide) I).reg r :=
    congrArg (fun V : Image => V.reg r) eq
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [out 7]; simp [eval, loadOps, Op.eval, Image.setReg, addr, h0, callFields] <;> rfl
  · exact (out 10).trans left
  · exact (out 11).trans right
  · rw [out 2]; simp [eval, loadOps, Op.eval, Image.setReg, addr, h1, callFields] <;> rfl
  · rw [out 3]; simp [eval, loadOps, Op.eval, Image.setReg, addr, h2, callFields] <;> rfl
  · rw [out 5]; simp [eval, loadOps, Op.eval, Image.setReg, addr, h3, callFields] <;> rfl
  · rw [out 6]; simp [eval, loadOps, Op.eval, Image.setReg, addr, h4, callFields] <;> rfl
  · rw [out 0]; simp [eval, loadOps, Op.eval, Image.setReg, addr, h5, callFields] <;> rfl
  · rw [out 12]; simp [eval, loadOps, Op.eval, Image.setReg, addr, h6, callFields] <;> rfl
  · rw [out 13]; simp [eval, loadOps, Op.eval, Image.setReg, addr, h7, callFields] <;> rfl
  · rw [out 14]; simp [eval, loadOps, Op.eval, Image.setReg, addr, h8, callFields] <;> rfl
  · apply Array.ext_getElem?
    intro j
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ e => Fin.ext e)
    exact congrArg (fun V : Image => V.cell j) eq
  · exact Fin.ext (out 8)

end PaperB.StaticLookup.RamWeightedWindow

namespace PaperB.StaticLookup.RamWeightedWindow

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout Slot sliceWords WeightedAt)
open Reconstruction (Separates)


variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

def callProgram (wide : 3 < 2^bits) (S : Slot workCap) (room : retainedWords n ≤ S.words)
    (scratch : Scratch workCap) (pin ptr : Word bits) : Program M :=
  let prepare := loadCall (hi := hi) (hw := hw) (by omega : 1 < 2^bits)
  join prepare.code (code wide S room scratch pin ptr) prepare.haltPC prepare.haltFits

/-- Load the directory and carry out the weighted query in a single trace. -/
theorem run_call (wide : 16 < 2^bits) (word : workCap < 2^bits)
    (fit : sliceWords n < 2^bits) (input : Input M) (s : State M) (S : Slot workCap)
    (room : retainedWords n ≤ S.words) (scratch : Scratch workCap) (pin ptr : Word bits)
    (P : RamReadWindow.Placement (retainedSlot S n room) scratch.slot pin ptr s)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) {reverse : Bool} {top : Nat} {weight : Fin n → Nat}
    (bounded : ∀ e, weight e ≤ top)
    (resident : WeightedAt wide fit T reverse top weight (S.view s.data))
    (x y : Fin n) (distinct : x ≠ y) {dir : Nat} (dirFit : dir+9 ≤ workCap)
    (atDir : (reg s (liftReg 9)).val = dir) (directory : CallDirectory n dir s.data)
    (left : (reg s (liftReg 10)).val = x.val) (right : (reg s (liftReg 11)).val = y.val) :
    let narrow : 3 < 2^bits := by omega
    ∃ t used, ∃ edge : Fin n, used ≤ 692 ∧
      run (callProgram (hi := hi) narrow S room scratch pin ptr) input used (Phase.initial s) = some ⟨t, used⟩ ∧
      (reg t (liftReg 0)).val = edge.val ∧ (reg t (liftReg 1)).val = weight edge ∧
      edge ≠ root ∧ Separates parent edge x y ∧
      (∀ e, e ≠ root → Separates parent e x y →
        if reverse then weight edge ≤ weight e else weight e ≤ weight edge) ∧
      (∀ j, j < scratch.base ∨ scratch.base+4 ≤ j → t.data[j]? = s.data[j]?) := by
  intro narrow
  obtain ⟨a, ra, seen, mem, _⟩ := run_loadCall (by omega : 1 < 2^bits) word input s x y
    dirFit atDir left right directory
  have placement : RamReadWindow.Placement (retainedSlot S n room) scratch.slot pin ptr a :=
    ⟨by rw [mem]; exact P.readPtr, by rw [mem]; exact P.scratchPtr,
      P.pinOutside, P.ptrOutside, P.separate⟩
  obtain ⟨b, cost, _, edge, bound, rb, _, _, halt, got, ew, real, split, opt, untouched⟩ :=
    run_fromWeightedAt wide word fit input a S room scratch pin ptr placement T bounded
      (by rw [mem]; exact resident) x y distinct seen
  obtain ⟨t, _, regs, data, ran, _, _⟩ :=
    run_linked_pair (loadCall (by omega : 1 < 2^bits)) (code narrow S room scratch pin ptr)
      (by omega) ra rb
  refine ⟨t, 19+cost, edge, by omega, ran, ?_, ?_, real, split, opt, ?_⟩
  · change (t.regs[0]'_).val = _
    simp only [regs]
    exact got
  · change (t.regs[1]'_).val = _
    simp only [regs]
    exact ew
  · intro j outside
    rw [data, untouched j outside, mem]

end PaperB.StaticLookup.RamWeightedWindow
