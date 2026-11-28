module

public import PaperB.RamWeightedQuotientBuild
public import PaperB.RamExitFamilyInit
public import PaperB.RamRegisterTrace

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
open RamWeightedSlices (outerLayout)
open RamDagReach (rOne r11 r12 r13 r14)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}

local notation "M" => outerLayout bits inputCap workCap hi hw
local notation "Inner" => RamForestProgram.layout bits inputCap workCap hi hw

private def registerMap : ArenaMap Inner M := fun i => ⟨i.val, Nat.lt_trans i.isLt (by change 15 < 16; decide)⟩

private theorem map_inj {a b : Fin 15}
    (h : registerMap (hi := hi) (hw := hw) a = registerMap b) : a = b :=
  Fin.ext (congrArg (fun r : Fin 16 => r.val) h)

def image (s : State M) : Image :=
  ⟨fun r => (reg s (registerMap r)).val, fun a => (s.data[a]?).map Fin.val⟩

theorem image_reg_val (s : State M) (r : Fin 15) :
    (image s).reg r = (reg s ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val := by
  change (reg s (registerMap r)).val = (reg s ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val
  congr 1

def opsPhase (ops : List (Op bits)) : Phase M :=
  let small := RamLayoutStraight.phase (hi := hi) (hw := hw) ops
  { code := embedProgram registerMap small.code
    haltPC := small.haltPC
    haltFits := by rw [size_embedProgram]; exact small.haltFits
    haltAt := by rw [getElem?_embedProgram, small.haltAt]; rfl
    uniqueHalt := by
      intro i atI
      rw [getElem?_embedProgram] at atI
      cases f : small.code[i]? with
      | none => rw [f] at atI; cases atI
      | some op =>
        have same : op = .halt := by
          rw [f] at atI
          cases op <;> cases atI <;> rfl
        exact small.uniqueHalt i (same ▸ f) }

theorem run_ops (input : Input M) (s : State M) (ops : List (Op bits))
    (fits : Fits workCap ops (image s)) :
    ∃ t, run (opsPhase (hi := hi) (hw := hw) ops).code input (ops.length+1) (Phase.initial s) =
      some ⟨t, ops.length+1⟩ ∧ image t = eval ops (image s) := by
  let small : State Inner :=
    { regs := s.regs.extract 0 15
      data := s.data
      pc := 0
      regs_size := by
        have count : s.regs.size = 16 := s.regs_size
        rw [Array.size_extract, count]
        rfl
      data_size := s.data_size }
  let i : Input Inner := ⟨input.words, input.size_eq⟩
  have agree : ArenaAgreement registerMap (Phase.initial s) (Phase.initial small) (Phase.initial s) := by
    refine ⟨rfl, rfl, ?_, fun _ _ => rfl⟩
    intro r
    have count : s.regs.size = 16 := s.regs_size
    have eq := Array.getElem?_extract (xs := s.regs) (start := 0) (stop := 15) (i := r.val)
    rw [count, Nat.min_eq_left (by decide : 15 ≤ 16), Nat.sub_zero, ite_eq_left r.isLt, Nat.zero_add] at eq
    rw [Array.getElem?_eq_getElem (by rw [Array.size_extract, count]; exact r.isLt),
      Array.getElem?_eq_getElem (by rw [count]; have upper : r.val < 15 := r.isLt; omega)] at eq
    exact Option.some.inj eq
  have rep : RamLayoutStraight.Represents small (image s) :=
    ⟨fun r => congrArg Fin.val (agree.reg_eq r), fun _ => rfl⟩
  obtain ⟨u, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase i small ops rep fits
  obtain ⟨w, last, path, halt, count⟩ := run_has_steps_then_halt ran
  obtain ⟨v, t, trace, stop, agreement⟩ :=
    path.embedRegisterFramesWithStore_thenHalt halt (fun h => map_inj h) rfl agree
  change ops.length+1 = w+1 at count
  refine ⟨t, by rw [count]; exact trace.halts stop, ?_⟩
  have same {x y : Image} (r : x.reg = y.reg) (m : x.cell = y.cell) : x = y := by
    cases x
    cases y
    cases r
    cases m
    rfl
  apply same
  · funext r
    exact (congrArg Fin.val (agreement.reg_eq r)).symm.trans (out.1 r)
  · funext a
    unfold image
    rw [← agreement.data_eq]
    exact out.2 a

def copyPhase : Phase M :=
  Phase.ofLast (#[.branchLt r11 r13 1 6, .loadData r14 r11, .storeData r12 r14,
    .add r11 r11 rOne, .add r12 r12 rOne, .goto 0, .halt] : Program M) 6 rfl rfl rfl

theorem run_copy (input : Input M) (s : State M) (wide : workCap < 2^bits)
    {src dst len : Nat} (srcFit : src+len ≤ workCap) (dstFit : dst+len ≤ workCap)
    (apart : src+len ≤ dst) (one : (reg s rOne).val = 1)
    (readPtr : (reg s r11).val = src) (into : (reg s r12).val = dst) (lim : (reg s r13).val = src+len) :
    ∃ t, run (copyPhase (hi := hi) (hw := hw)).code input (6*len+2) (Phase.initial s) = some ⟨t, 6*len+2⟩ ∧
      (∀ j < len, t.data[dst+j]? = s.data[src+j]?) ∧
      (∀ j, j < dst ∨ dst+len ≤ j → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, r.val < 11 → (image t).reg r = (image s).reg r) := by
  have placed := RamSealedPacker.copyLoop_slicePlaced (hi := hi) (hw := hw)
    (code := (copyPhase (hi := hi) (hw := hw)).code)
    (base := 0) (loopPC := 0) (exitPC := 6) rfl rfl rfl rfl rfl rfl
  obtain ⟨t, k, cost, trace, exit, _, _, _, _, keep, copied, frame⟩ :=
    RamExitFamilyLoop.run_copyLoop16 placed (by change 6 < 7; decide) (by change 5 < 7; decide) wide srcFit dstFit (Or.inr (Or.inl apart))
      (s₀ := Phase.initial s) rfl s.data_size one readPtr into lim
  have stop := step_halt_at (code := (copyPhase (hi := hi) (hw := hw)).code) (input := input)
    (s := t) (by rw [exit]; rfl)
  have work := trace.halts stop
  refine ⟨t, ?_, copied, frame, ?_⟩
  · rw [cost, Nat.add_assoc] at work
    exact work
  · intro r small
    change (reg t (registerMap r)).val = (reg s (registerMap r)).val
    have neq (z : Fin 16) (hz : 11 ≤ z.val) : registerMap (hi := hi) (hw := hw) r ≠ z :=
      fun eq => by have e := congrArg Fin.val eq; change r.val = z.val at e; omega
    exact congrArg Fin.val (keep _ (neq r11 (by decide)) (neq r12 (by decide)) (neq r14 (by decide)))

end PaperB.StaticLookup.RamQuotientSeed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

namespace PaperB.StaticLookup.RamQuotientSeed

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamLayoutStraight (Op Image Fits eval)
open RamWeightedSlices (outerLayout)
open RamDagReach (rOne r11 r12 r13 r14)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

inductive CopyKind where
  | records
  | drops
  | lower
  | upper

def CopyKind.sourceReg : CopyKind → Fin 15
  | .records => 2
  | .drops => 3
  | .lower | .upper => 4

def CopyKind.targetReg : CopyKind → Fin 15
  | .records | .drops => 5
  | .lower => 6
  | .upper => 7

def CopyKind.stride : CopyKind → Nat
  | .records => 3
  | .drops => 5
  | .lower | .upper => 16

def CopyKind.extra : CopyKind → Nat
  | .records | .drops => 0
  | .lower | .upper => 4

def CopyKind.length (k : CopyKind) (n : Nat) : Nat := k.stride*n+k.extra

def CopyKind.pad : CopyKind → Nat
  | .drops => 3
  | _ => 0

def CopyKind.offset : CopyKind → Nat
  | .drops => 17
  | _ => 13

def CopyKind.start (k : CopyKind) (n base : Nat) : Nat := base+k.offset+k.pad*n

private def lit (wide : 21 < 2^bits) (v : Nat) (small : v ≤ 21) : Word bits :=
  ⟨v, Nat.lt_of_le_of_lt small wide⟩

private def copyOps (wide : 21 < 2^bits) (k : CopyKind) : List (Op bits) :=
  [.copy 11 k.sourceReg, .copy 12 k.targetReg,
    .constant 1 (lit wide 1 (by decide)),
    .constant 10 (lit wide k.offset (by cases k <;> decide)), .add 12 12 10,
    .add 9 0 0] ++
  (match k with
   | .records => [.add 13 9 0]
   | .drops => [.add 12 12 9, .add 12 12 0, .add 13 9 9, .add 13 13 0]
   | .lower | .upper => [.add 13 9 9, .add 13 13 13, .add 13 13 13,
       .constant 10 (lit wide 4 (by decide)), .add 13 13 10]) ++
  [.add 13 11 13]

private def setup (wide : 21 < 2^bits) (k : CopyKind) : Phase M := opsPhase (copyOps wide k)

private theorem setup_length (wide : 21 < 2^bits) (k : CopyKind) :
    (copyOps wide k).length+1 ≤ 25 := by
  cases k <;> simp [copyOps]

def copy (wide : 21 < 2^bits) (k : CopyKind) : Phase M :=
  (setup wide k).link (copyPhase (hi := hi) (hw := hw))

set_option linter.unusedSimpArgs false in
theorem run_copyKind (wide : 21 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (k : CopyKind) {n src base : Nat}
    (count : (image s).reg 0 = n) (source : (image s).reg k.sourceReg = src)
    (target : (image s).reg k.targetReg = base)
    (before : src+k.length n ≤ k.start n base)
    (room : k.start n base+k.length n ≤ workCap) :
    ∃ t work, work ≤ 6*k.length n+27 ∧
      run (copy (hi := hi) (hw := hw) wide k).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (∀ j < k.length n, t.data[k.start n base+j]? = s.data[src+j]?) ∧
      (∀ j, j < k.start n base ∨ k.start n base+k.length n ≤ j → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, r.val < 9 → r ≠ 1 → (image t).reg r = (image s).reg r) := by
  let I := image s
  have countI : I.reg 0 = n := count
  have srcI : I.reg k.sourceReg = src := source
  have dstI : I.reg k.targetReg = base := target
  have safe : Fits workCap (copyOps wide k) I := by
    cases k <;> simp only [CopyKind.sourceReg, CopyKind.targetReg] at srcI dstI
    all_goals
      simp [copyOps, Fits, Op.fits, Op.eval, Image.setReg, lit, CopyKind.offset,
        CopyKind.sourceReg, CopyKind.targetReg, countI, srcI, dstI]
    all_goals
      simp [CopyKind.length, CopyKind.start, CopyKind.pad, CopyKind.stride, CopyKind.extra,
        CopyKind.offset] at before room
      omega
  obtain ⟨a, ranA, out⟩ := run_ops input s (copyOps wide k) safe
  have misc (r : Fin 15) (low : r.val < 9) (notOne : r ≠ 1) :
      (image a).reg r = (image s).reg r := by
    rw [out]
    apply RamLayoutStraight.eval_reg_eq
    have other (z : Fin 15) (hz : 9 ≤ z.val) : r ≠ z := fun eq => by rw [eq] at low; omega
    cases k <;> simp [copyOps, List.replicate_succ, CopyKind.pad, CopyKind.stride, Op.destination,
      notOne, other 9 (by decide), other 10 (by decide), other 11 (by decide), other 12 (by decide), other 13 (by decide)]
  have same : a.data = s.data := by
    apply Array.ext_getElem?
    intro j
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ e => Fin.ext e)
    change (image a).cell j = (image s).cell j
    rw [out]
    cases k <;> rfl
  have one : (reg a rOne).val = 1 := by
    change (image a).reg 1 = 1
    rw [out]
    cases k <;> rfl
  have srcA : (reg a r11).val = src := by
    change (image a).reg 11 = src
    rw [out]
    cases k <;> exact source
  have dstA : (reg a r12).val = k.start n base := by
    change (image a).reg 12 = k.start n base
    rw [out]
    change (eval (copyOps wide k) I).reg 12 = _
    cases k <;> simp only [CopyKind.targetReg] at dstI
    all_goals simp [eval, copyOps, Op.eval, Image.setReg, lit, CopyKind.sourceReg,
      CopyKind.targetReg, CopyKind.pad, CopyKind.offset, CopyKind.start, countI, dstI]
    all_goals omega
  have endA : (reg a r13).val = src+k.length n := by
    change (image a).reg 13 = src+k.length n
    rw [out]
    change (eval (copyOps wide k) I).reg 13 = _
    cases k <;> simp only [CopyKind.sourceReg] at srcI
    all_goals simp [eval, copyOps, Op.eval, Image.setReg, lit, CopyKind.sourceReg,
      CopyKind.targetReg, CopyKind.offset, CopyKind.length, CopyKind.stride, CopyKind.extra, countI, srcI]
    all_goals omega
  have sourceFit : src+k.length n ≤ workCap := by omega
  obtain ⟨b, ranB, moved, frame, held⟩ :=
    run_copy input a word sourceFit room before one srcA dstA endA
  obtain ⟨t, _, regs, data, ran, _, _⟩ :=
    run_linked_pair (setup wide k) (copyPhase (hi := hi) (hw := hw)).code
      (Nat.zero_lt_of_lt (copyPhase (hi := hi) (hw := hw)).haltFits) ranA ranB
  have upper := setup_length wide k
  refine ⟨t, _, by omega, ran, ?_, ?_, ?_⟩
  · intro i inside
    rw [data, moved i inside, same]
  · intro i outside
    rw [data, frame i outside, same]
  · intro r low notOne
    have eq : (image t).reg r = (image b).reg r := by
      unfold image
      change (t.regs[r.val]'_).val = (b.regs[r.val]'_).val
      simp only [regs]
      rfl
    rw [eq, held r (by omega), misc r low notOne]

end PaperB.StaticLookup.RamQuotientSeed
