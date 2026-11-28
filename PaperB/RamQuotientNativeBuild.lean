module

public import PaperB.RamQuotientSeed

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamQuotientSeed

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamLayoutStraight (Op Image Fits eval)
open RamWeightedSlices (outerLayout Placement)
open RamLadder (atCell)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Pointers (bits : Nat) where
  empty : Word bits
  drop : Word bits
  lower : Word bits
  upper : Word bits

def Pointers.addresses (p : Pointers bits) : List Nat :=
  [p.empty.val, p.drop.val, p.lower.val, p.upper.val]

structure PointerValues (p : Pointers bits) (P : Placement n workCap)
    (data : Array (Word bits)) : Prop where
  empty : atCell data p.empty.val 0
  drop : atCell data p.drop.val P.drops.base
  lower : atCell data p.lower.val P.lower.base
  upper : atCell data p.upper.val P.upper.base

private def pointerOps (p : Pointers bits) : List (Op bits) :=
  [.constant 9 p.empty, .constant 10 0, .store 9 10,
   .constant 9 p.drop, .store 9 5,
   .constant 9 p.lower, .store 9 6,
   .constant 9 p.upper, .store 9 7]

/-- Initialize the shared input-offset cell and the three window pointers. -/
def writePointers (p : Pointers bits) : Phase M := opsPhase (pointerOps p)

theorem run_writePointers (p : Pointers bits) (P : Placement n workCap)
    (distinct : p.addresses.Nodup) (before : ∀ j ∈ p.addresses, j < P.base)
    (input : Input M) (s : State M)
    (drop : (image s).reg 5 = P.drops.base)
    (lower : (image s).reg 6 = P.lower.base)
    (upper : (image s).reg 7 = P.upper.base) :
    ∃ t, run (writePointers (hi := hi) (hw := hw) p).code input 10 (Phase.initial s) = some ⟨t, 10⟩ ∧
      PointerValues p P t.data ∧
      (∀ j, j ∉ p.addresses → t.data[j]? = s.data[j]?) := by
  have fit := P.fit
  have addr (j : Nat) (mem : j ∈ p.addresses) : j < workCap := by have := before j mem; omega
  have safe : Fits workCap (pointerOps p) (image s) := by
    simp [pointerOps, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell]
    exact ⟨addr _ (by simp [Pointers.addresses]), addr _ (by simp [Pointers.addresses]),
      addr _ (by simp [Pointers.addresses]), addr _ (by simp [Pointers.addresses])⟩
  obtain ⟨t, ran, output⟩ := run_ops input s _ safe
  have pointers (j : Nat) : (image t).cell j =
      (if j = p.upper.val then some P.upper.base else
       if j = p.lower.val then some P.lower.base else
       if j = p.drop.val then some P.drops.base else
       if j = p.empty.val then some 0 else (image s).cell j) := by
    rw [output]
    simp [eval, pointerOps, Op.eval, Image.setReg, Image.setCell, drop, lower, upper]
  have distinct' : (p.empty.val ≠ p.drop.val ∧ p.empty.val ≠ p.lower.val ∧ p.empty.val ≠ p.upper.val) ∧
      (p.drop.val ≠ p.lower.val ∧ p.drop.val ≠ p.upper.val) ∧ p.lower.val ≠ p.upper.val := by
    simpa [Pointers.addresses, List.nodup_cons, List.mem_cons, List.not_mem_nil] using distinct
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (pointers _).trans (by simp [distinct'.1.1, distinct'.1.2.1, distinct'.1.2.2])
  · exact (pointers _).trans (by simp [distinct'.2.1.1, distinct'.2.1.2])
  · exact (pointers _).trans (by simp [distinct'.2.2])
  · exact (pointers _).trans (by simp)
  · intro j outside
    have ne : j ≠ p.empty.val ∧ j ≠ p.drop.val ∧ j ≠ p.lower.val ∧ j ≠ p.upper.val := by
      simpa [Pointers.addresses] using outside
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ e => Fin.ext e)
    change (image t).cell j = (image s).cell j
    rw [pointers]
    simp [ne.1, ne.2.1, ne.2.2.1, ne.2.2.2]

end PaperB.StaticLookup.RamQuotientSeed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 1600

namespace PaperB.StaticLookup.RamQuotientSeed

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamWeightedSlices
open Reconstruction.UnionForest.RamMerge.WeightedStatic (buildWork buildWork_le)
open OracleContract (L one_le_L)
open RamLadder (atCell)
open ExitMap.Retention (RankBound)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- Write the quotient's directory and prepare all three weighted windows. -/
def prepare (wide : 21 < 2^bits) (p : Pointers bits) : Phase M :=
  (prepareWindows wide).link (writePointers p)

theorem run_prepare (wide : 21 < 2^bits) (word : workCap < 2^bits)
    {n : Nat} (P : Placement n workCap) (S : Sources n P.base) (top : Nat)
    (p : Pointers bits) (distinct : p.addresses.Nodup) (before : ∀ j ∈ p.addresses, j < P.base)
    (input : Input M) (s : State M) (regs : Registers P S top s) (positive : 0 < n) :
    ∃ t work, work ≤ 240*n+321 ∧
      run (prepare (hi := hi) (hw := hw) wide p).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Initialized P S top s.data t.data ∧ PointerValues p P t.data ∧
      (∀ j, j ∉ p.addresses → j < P.base ∨ P.base+totalWords n ≤ j → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, wa, cost, ra, ok, kept, frameA⟩ :=
    run_prepareWindows wide word P S top input s regs positive
  obtain ⟨b, rb, pointers, frameB⟩ := run_writePointers p P distinct before input a
    ((kept 5 (Or.inr ⟨by decide, by decide⟩)).trans regs.first)
    ((kept 6 (Or.inr ⟨by decide, by decide⟩)).trans regs.second)
    ((kept 7 (Or.inr ⟨by decide, by decide⟩)).trans regs.third)
  have nonempty := Nat.zero_lt_of_lt (writePointers (hi := hi) (hw := hw) p).haltFits
  obtain ⟨t, _, _, mem, ran, _, _⟩ :=
    run_linked_pair (prepareWindows wide) (writePointers p).code nonempty ra rb
  have after (j : Nat) (hj : P.base ≤ j) : b.data[j]? = a.data[j]? :=
    frameB j (fun m => Nat.not_lt_of_ge hj (before j m))
  have header (k : HeaderKind) (base : Nat) (lower : P.base ≤ base)
      (H : HeaderWords k n top base a.data) : HeaderWords k n top base b.data := by
    intro j
    unfold atCell
    rw [after _ (by omega)]
    exact H j
  refine ⟨t, wa+10, by omega, ran, ?_, ?_, ?_⟩
  · rw [mem]
    refine ⟨?_, header .drops _ (header_span P .drops).1 ok.first,
      header .lower _ (header_span P .lower).1 ok.lower,
      header .upper _ (header_span P .upper).1 ok.upper⟩
    intro k j inside
    rw [after _ (by have := (copyFits P k).1; omega), ok.copied k j inside]
  · rw [mem]
    exact pointers
  · intro j noPointer outside
    rw [mem, frameB j noPointer, frameA j outside]

/-- Construct all resident weighted indexes from the native packed rows.
The input windows may contain arbitrary words before this program runs. -/
def fromNative (n : Nat) (wide : 21 < 2^bits) (fitD : sliceWords n < 2^bits)
    (fitO : sliceWords (4*n+1) < 2^bits) (p : Pointers bits) : Program M :=
  let start := prepare (hi := hi) (hw := hw) wide p
  join start.code (packedProgram n (by omega) fitD fitO p.empty p.drop p.lower p.upper)
    start.haltPC start.haltFits

def nativeWork (n : Nat) : Nat :=
  240*n+324 + 4*((buildWork n+14*n+50)+2*(buildWork (4*n+1)+22*(4*n+1)+56))

theorem nativeWork_le (n : Nat) (positive : 0 < n) : nativeWork n ≤ 11000000*n*L n := by
  have lPos := one_le_L n
  have scale : (4*(n+1)).log2 = (n+1).log2+2 := by
    rw [show 4*(n+1) = 2*(2*(n+1)) by omega,
      Nat.log2_two_mul (by omega), Nat.log2_two_mul (by omega)]
  have mono : (4*n+2).log2 ≤ (4*(n+1)).log2 := by
    apply (Nat.le_log2 (show 4*(n+1) ≠ 0 by omega)).mpr
    exact Nat.le_trans (Nat.log2_self_le (by omega)) (by omega)
  have smallLog : L (4*n+1) ≤ 3*L n := by
    unfold L at lPos ⊢
    rw [show 4*n+1+1 = 4*n+2 by omega]
    omega
  have lower := Nat.mul_le_mul_left n lPos
  have base : 1 ≤ n*L n := by rw [Nat.mul_one] at lower; omega
  have prod : (4*n+1)*L (4*n+1) ≤ 15*(n*L n) := by
    calc
      _ ≤ (5*n)*(3*L n) := Nat.mul_le_mul (by omega) smallLog
      _ = _ := by ac_rfl
  have big := buildWork_le (4*n+1) (by omega)
  rw [Nat.mul_assoc] at big
  have scaleWork := Nat.mul_le_mul_left 86263 prod
  rw [← Nat.mul_assoc] at scaleWork
  have small := buildWork_le n positive
  rw [Nat.mul_assoc] at small
  rw [Nat.mul_assoc]
  unfold nativeWork
  omega

theorem nativeWords_le (n : Nat) (positive : 0 < n) :
    totalWords n ≤ 20300*n := by
  unfold totalWords sliceWords
  omega

theorem run_fromNative {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F}
    (P : Placement F.size workCap) (S : Sources F.size P.base)
    (D : RamCanonicalDrops.Numbering H rank F valid)
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat) (O : Occurrence.Forest F.size) (top : Nat)
    (bounds : ∀ v : Occurrence.Site F.size, RankBound top (O.entering v).2)
    (wide : 21 < 2^bits) (word : workCap < 2^bits)
    (fitD : sliceWords F.size < 2^bits) (fitO : sliceWords (4*F.size+1) < 2^bits)
    (p : Pointers bits) (distinct : p.addresses.Nodup) (before : ∀ j ∈ p.addresses, j < P.base)
    (input : Input M) (s : State M) (regs : Registers P S top s)
    (native : NativeRows D O S s.data) :
    let small : 16 < 2^bits := by omega
    let code := fromNative F.size wide fitD fitO p
    ∃ t work states, work ≤ nativeWork F.size ∧
      run code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ t.pc+1 = code.size ∧ PointerValues p P t.data ∧
      WeightedAt small fitD (RamDropWeightInputs.validTree valid D.positive) true F.size
        (RamDropWeightInputs.dropWeightAt D) (P.drops.view t.data) ∧
      WeightedAt small fitO (Occurrence.Weights.validTree O) true top
        (Occurrence.Weights.weight false top O) (P.lower.view t.data) ∧
      WeightedAt small fitO (Occurrence.Weights.validTree O) false top
        (Occurrence.Weights.weight true top O) (P.upper.view t.data) ∧
      (∀ j, j ∉ p.addresses → j < P.base ∨ P.base+totalWords F.size ≤ j → t.data[j]? = s.data[j]?) := by
  intro small code
  obtain ⟨a, wa, ca, ra, init, ptr, frameA⟩ :=
    run_prepare wide word P S top p distinct before input s regs D.positive
  have ep := before p.empty.val (by simp [Pointers.addresses])
  have dp := before p.drop.val (by simp [Pointers.addresses])
  have lp := before p.lower.val (by simp [Pointers.addresses])
  have up := before p.upper.val (by simp [Pointers.addresses])
  obtain ⟨b, wb, _, cb, rb, _, _, endB, resultD, resultL, resultU, frameB⟩ :=
    run_packedProgram P D rankArc flat O top bounds small fitD fitO input a
      p.empty p.drop p.lower p.upper ep dp lp up ptr.empty ptr.drop ptr.lower ptr.upper
      (init.dropSeed D O a.data_size native) (init.lowerSeed a.data_size O native.occurrence)
      (init.upperSeed a.data_size O native.occurrence)
  let right : Program M := packedProgram F.size small fitD fitO p.empty p.drop p.lower p.upper
  have rb' : run right input wb (Phase.initial a) = some ⟨b, wb⟩ := rb
  have positive : 0 < right.size := by
    have endAt : b.pc + 1 = right.size := endB
    omega
  let start := prepare (hi := hi) (hw := hw) wide p
  have endA : a.pc = start.haltPC := by
    obtain ⟨_, last, _, halted, _⟩ := run_has_steps_then_halt ra
    obtain ⟨fetch, same⟩ := halted_fetch_and_state halted
    change a = last at same
    rw [same]
    exact start.uniqueHalt _ fetch
  obtain ⟨t, states, endT, _, mem, ran, trace, peak⟩ :=
    run_join_at start.haltFits start.haltAt positive ra endA rb'
  have charged : wa+wb ≤ nativeWork F.size := by
    unfold nativeWork
    omega
  refine ⟨t, wa+wb, states, charged, ran, trace, peak, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have size : code.size = start.code.size+right.size := by
      simp only [code, fromNative, join, Array.size_append, Array.size_set, Array.size_map]
      rfl
    change b.pc+1 = right.size at endB
    omega
  · rw [mem]
    constructor <;> unfold atCell
    · rw [frameB _ (Or.inl ep)]; exact ptr.empty
    · rw [frameB _ (Or.inl dp)]; exact ptr.drop
    · rw [frameB _ (Or.inl lp)]; exact ptr.lower
    · rw [frameB _ (Or.inl up)]; exact ptr.upper
  · rw [mem]; exact resultD
  · rw [mem]; exact resultL
  · rw [mem]; exact resultU
  · intro j noPointer outside
    rw [mem, frameB j outside, frameA j noPointer outside]

end PaperB.StaticLookup.RamQuotientSeed
