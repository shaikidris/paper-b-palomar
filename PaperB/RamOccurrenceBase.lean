module

public import PaperB.RamOccurrenceTarget
public import PaperB.RamOccurrenceExtrema

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Occurrence.RamBase

open Machine (Word)
open ExitMap
open ExitMap.Retention (RankBound)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamLadder (atCell)
open RamDataSliceAdapter (liftReg)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (regEq memory_eq)
open RamLayoutStraight (Op Image Fits eval eval_reg_eq)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

def kind : Interval → Nat
  | .empty => 0
  | .span _ _ => 1

def payload (upper : Bool) : Interval → Nat
  | .empty => 0
  | .span lo hi => if upper then hi else lo

/-- Canonical interval triple at the address of a retained base slot. -/
structure WordsAt (data : Array (Word bits)) (base : Nat) (I : Interval) : Prop where
  tag : atCell data base (kind I)
  lower : atCell data (base+1) (payload false I)
  upper : atCell data (base+2) (payload true I)

private def one (wide : 1 < 2 ^ bits) : Word bits := ⟨1, wide⟩

private def loads (wide : 1 < 2 ^ bits) : List (Op bits) :=
  [.constant 8 (one wide), .subtract 5 3 8, .add 6 5 5, .add 6 6 5, .add 6 2 6,
   .read 5 6, .add 6 6 8, .read 7 6, .add 6 6 8, .read 8 6]

private def noOp : Phase M := opsPhase []

private theorem run_noOp (input : Input M) (s : State M) :
    ∃ t, run (noOp (hi := hi) (hw := hw)).code input 1 (Phase.initial s) =
      some ⟨t, 1⟩ ∧ image t = image s ∧ t.data = s.data := by
  obtain ⟨t, ran, eq⟩ := run_ops input s [] trivial
  exact ⟨t, ran, eq, memory_eq eq (fun _ => rfl)⟩

private def copy (dst src : Fin 15) : Phase M := opsPhase [.copy dst src]

private def minimum : Phase M :=
  Compare.branch (liftReg 7) (liftReg 0) (copy 0 7).code noOp.code

private def maximum : Phase M :=
  Compare.branch (liftReg 1) (liftReg 8) (copy 1 8).code noOp.code

private def joinSpan : Phase M :=
  (minimum (hi := hi) (hw := hw)).link (maximum (hi := hi) (hw := hw))

private def present (wide : 1 < 2 ^ bits) : Phase M :=
  (opsPhase (hi := hi) (hw := hw) (loads wide)).link
    (Compare.branch (liftReg 4) (liftReg 5) joinSpan.code noOp.code)

/-- Restore the base for a retained occurrence. Register 3 is its one-based
slot, or zero for a drop. The encoded interval pair in 0 and 1 is updated
without writing data memory. Register 2 is the first word of the target row
and register 4 is zero. -/
def phase (wide : 1 < 2 ^ bits) : Phase M :=
  Compare.branch (liftReg 4) (liftReg 3) (present wide).code noOp.code

private def Kept (s t : State M) (except : List (Fin 15)) : Prop :=
  ∀ r, r ∉ except → (image t).reg r = (image s).reg r

private theorem run_copyOrSkip (input : Input M) (s : State M)
    (x y a b : Fin 15) :
    ∃ t work, work ≤ 4 ∧
      run (Compare.branch (liftReg x) (liftReg y) (copy a b).code noOp.code).code
        input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (image t).reg a =
        (if (image s).reg x < (image s).reg y then (image s).reg b else (image s).reg a) ∧
      Kept s t [a] ∧ t.data = s.data := by
  let yes : Program M := (copy a b).code
  let no : Program M := noOp.code
  have prove {u : State M} {steps : Nat} (bound : steps ≤ 2)
      (ran : run (if (reg s (liftReg x)).val < (reg s (liftReg y)).val then yes else no)
          input steps (Phase.initial s) = some ⟨u, steps⟩)
      (out : (image u).reg a =
        (if (image s).reg x < (image s).reg y then (image s).reg b else (image s).reg a))
      (keep : Kept s u [a]) (mem : u.data = s.data) :
      ∃ t work, work ≤ 4 ∧
        run (Compare.branch (liftReg x) (liftReg y) yes no).code input work (Phase.initial s) =
          some ⟨t, work⟩ ∧
        (image t).reg a =
          (if (image s).reg x < (image s).reg y then (image s).reg b else (image s).reg a) ∧
        Kept s t [a] ∧ t.data = s.data := by
    obtain ⟨t, ran, regs, data⟩ := Compare.run_branch input s _ _ yes no ran
    exact ⟨t, steps+2, by omega, ran, (regEq regs a).trans out,
      fun r h => (regEq regs r).trans (keep r h), data.trans mem⟩
  by_cases take : (image s).reg x < (image s).reg y
  · have safe : Fits workCap ([.copy a b] : List (Op bits)) (image s) := by simp [Fits, Op.fits]
    obtain ⟨u, ran, eq⟩ := run_ops input s [.copy a b] safe
    have selected : run yes input 2 (Phase.initial s) = some ⟨u, 2⟩ := ran
    have guard : (reg s (liftReg x)).val < (reg s (liftReg y)).val := take
    refine prove (steps := 2) (by decide) (by simpa only [ite_eq_left guard] using selected)
      ?_ ?_ (memory_eq eq (fun _ => rfl))
    · rw [ite_eq_left take, eq]; simp [eval, Op.eval, Image.setReg]
    · intro r keep
      rw [eq]
      exact eval_reg_eq _ _ _ (by simpa [Op.destination] using keep)
  · obtain ⟨u, ran, eq, mem⟩ := run_noOp input s
    have selected : run no input 1 (Phase.initial s) = some ⟨u, 1⟩ := ran
    have guard : ¬ (reg s (liftReg x)).val < (reg s (liftReg y)).val := take
    exact prove (steps := 1) (by decide) (by simpa only [ite_eq_right guard] using selected)
      (by rw [ite_eq_right take, eq]) (fun r _ => congrArg (fun V : Image => V.reg r) eq) mem

private theorem run_joinSpan (input : Input M) (s : State M) :
    ∃ t work, work ≤ 8 ∧ run (joinSpan (hi := hi) (hw := hw)).code input work
      (Phase.initial s) = some ⟨t, work⟩ ∧
      (image t).reg 0 = min ((image s).reg 0) ((image s).reg 7) ∧
      (image t).reg 1 = max ((image s).reg 1) ((image s).reg 8) ∧ t.data = s.data := by
  obtain ⟨a, wa, boundA, ra, low, ak, am⟩ := run_copyOrSkip input s 7 0 0 7
  obtain ⟨b, wb, boundB, rb, high, bk, bm⟩ := run_copyOrSkip input a 1 8 1 8
  obtain ⟨t, _, regs, data, ran, _, _⟩ := run_linked_pair minimum maximum.code
    (Nat.zero_lt_of_lt maximum.haltFits) ra rb
  refine ⟨t, wa+wb, by omega, ran, ?_, ?_, data.trans (bm.trans am)⟩
  · rw [regEq regs 0, bk 0 (by decide), low]
    split <;> omega
  · rw [regEq regs 1, high, ak 1 (by decide), ak 8 (by decide)]
    split <;> omega

private theorem run_loads (wide : 1 < 2 ^ bits) (word : workCap < 2 ^ bits)
    (input : Input M) (s : State M) {start slot : Nat} (I : Interval)
    (row : (image s).reg 2 = start) (pos : 0 < slot) (picked : (image s).reg 3 = slot)
    (room : start+3*(slot-1)+2 < workCap)
    (stored : WordsAt s.data (start+3*(slot-1)) I) :
    ∃ t, run (opsPhase (loads wide)).code input 11 (Phase.initial s) = some ⟨t, 11⟩ ∧
      (image t).reg 5 = kind I ∧ (image t).reg 7 = payload false I ∧
      (image t).reg 8 = payload true I ∧ Kept s t [5,6,7,8] ∧ t.data = s.data := by
  have addr : start+((slot-1+(slot-1))+(slot-1)) = start+3*(slot-1) := by omega
  have tag : (image s).cell (start+3*(slot-1)) = some (kind I) := stored.tag
  have lower : (image s).cell (start+3*(slot-1)+1) = some (payload false I) := stored.lower
  have upper : (image s).cell (start+3*(slot-1)+1+1) = some (payload true I) := stored.upper
  have safe : Fits workCap (loads wide) (image s) := by
    simp [loads, Fits, Op.fits, Op.eval, Image.setReg, one, row, picked, addr, tag, lower, upper]
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s (loads wide) safe
  refine ⟨t, ran, ?_, ?_, ?_, ?_, memory_eq eq (fun _ => rfl)⟩
  all_goals try
    rw [eq]
    simp [eval, loads, Op.eval, Image.setReg, one, row, picked, addr, tag, lower, upper]
  intro r keep
  rw [eq]
  apply eval_reg_eq
  simpa [loads, Op.destination, or_comm, or_left_comm] using keep

private theorem run_present (wide : 1 < 2 ^ bits) (word : workCap < 2 ^ bits)
    (input : Input M) (s : State M) {start slot top : Nat} {P Q : Interval}
    (row : (image s).reg 2 = start) (pos : 0 < slot) (picked : (image s).reg 3 = slot)
    (zero : (image s).reg 4 = 0) (room : start+3*(slot-1)+2 < workCap)
    (base : WordsAt s.data (start+3*(slot-1)) Q) (pb : RankBound top P) (qb : RankBound top Q)
    (lo : (image s).reg 0 = Weights.encode false top P)
    (up : (image s).reg 1 = Weights.encode true top P) :
    ∃ t work, work ≤ 21 ∧ run (present wide).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      (image t).reg 0 = Weights.encode false top (P.join Q) ∧
      (image t).reg 1 = Weights.encode true top (P.join Q) ∧ t.data = s.data := by
  obtain ⟨a, ranA, tag, low, high, keep, memA⟩ := run_loads wide word input s Q row pos picked room base
  let yes : Program M := (joinSpan (hi := hi) (hw := hw)).code
  let no : Program M := noOp.code
  have test : ((reg a (liftReg 4)).val < (reg a (liftReg 5)).val) ↔ 0 < kind Q := by
    change (image a).reg 4 < (image a).reg 5 ↔ _
    rw [keep 4 (by decide), zero, tag]
  have finish {b : State M} {work : Nat} (bound : work ≤ 8)
      (runB : run (if (reg a (liftReg 4)).val < (reg a (liftReg 5)).val then yes else no)
         input work (Phase.initial a) = some ⟨b,work⟩)
      (q0 : (image b).reg 0 = Weights.encode false top (P.join Q))
      (q1 : (image b).reg 1 = Weights.encode true top (P.join Q))
      (memB : b.data = a.data) :
      ∃ t work, work ≤ 21 ∧ run (present wide).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
        (image t).reg 0 = Weights.encode false top (P.join Q) ∧
        (image t).reg 1 = Weights.encode true top (P.join Q) ∧ t.data = s.data := by
    obtain ⟨c, runC, car, cam⟩ := Compare.run_branch input a (liftReg 4) (liftReg 5) yes no runB
    let branch := Compare.branch (liftReg 4) (liftReg 5) yes no
    obtain ⟨t, _, regs, data, ran, _, _⟩ := run_linked_pair (opsPhase (loads wide)) branch.code
      (Nat.zero_lt_of_lt branch.haltFits) ranA runC
    have registers := regs.trans car
    exact ⟨t,11+(work+2), by omega, ran, (regEq registers 0).trans q0, (regEq registers 1).trans q1,
      data.trans (cam.trans (memB.trans memA))⟩
  cases Q with
  | empty =>
    have guard : ¬ (reg a (liftReg 4)).val < (reg a (liftReg 5)).val :=
      fun h => Nat.lt_irrefl 0 (test.mp h)
    obtain ⟨b, halt, state, mem⟩ := run_noOp input a
    have selected : run no input 1 (Phase.initial a) = some ⟨b, 1⟩ := halt
    refine finish (work := 1) (by decide) (by simpa only [ite_eq_right guard] using selected) ?_ ?_ mem
    · rw [Interval.join_empty, state]; exact (keep 0 (by decide)).trans lo
    · rw [Interval.join_empty, state]; exact (keep 1 (by decide)).trans up
  | span l h =>
    have guard := test.mpr (show 0 < kind (.span l h) from Nat.zero_lt_one)
    obtain ⟨b, work, bound, ran, outLo, outHi, mem⟩ := run_joinSpan input a
    refine finish bound (by simpa only [ite_eq_left guard] using ran) ?_ ?_ mem
    · rw [outLo, keep 0 (by decide), lo, low, Weights.encode_join false top pb qb]
      rfl
    · rw [outHi, keep 1 (by decide), up, high, Weights.encode_join true top pb qb]
      rfl

theorem run_phase (wide : 1 < 2 ^ bits) (word : workCap < 2 ^ bits)
    (input : Input M) (s : State M) {start slot top : Nat} {P Q : Interval}
    (row : (image s).reg 2 = start) (picked : (image s).reg 3 = slot)
    (zero : (image s).reg 4 = 0)
    (base : if slot = 0 then Q = .empty else
      start+3*(slot-1)+2 < workCap ∧ WordsAt s.data (start+3*(slot-1)) Q)
    (pb : RankBound top P) (qb : RankBound top Q)
    (lo : (image s).reg 0 = Weights.encode false top P)
    (up : (image s).reg 1 = Weights.encode true top P) :
    ∃ t work, work ≤ 23 ∧ run (phase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (image t).reg 0 = Weights.encode false top (P.join Q) ∧
      (image t).reg 1 = Weights.encode true top (P.join Q) ∧ t.data = s.data := by
  let yes : Program M := (present wide).code
  let no : Program M := noOp.code
  have test : ((reg s (liftReg 4)).val < (reg s (liftReg 3)).val) ↔ 0 < slot := by
    change (image s).reg 4 < (image s).reg 3 ↔ _
    rw [zero, picked]
  have finish {a : State M} {work : Nat} (bound : work ≤ 21)
      (ran : run (if (reg s (liftReg 4)).val < (reg s (liftReg 3)).val then yes else no)
        input work (Phase.initial s) = some ⟨a,work⟩)
      (out0 : (image a).reg 0 = Weights.encode false top (P.join Q))
      (out1 : (image a).reg 1 = Weights.encode true top (P.join Q))
      (mem : a.data = s.data) :
      ∃ t work, work ≤ 23 ∧ run (phase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
        (image t).reg 0 = Weights.encode false top (P.join Q) ∧
        (image t).reg 1 = Weights.encode true top (P.join Q) ∧ t.data = s.data := by
    obtain ⟨t, ran, regs, data⟩ := Compare.run_branch input s (liftReg 4) (liftReg 3) yes no ran
    exact ⟨t,work+2,by omega,ran,(regEq regs 0).trans out0,(regEq regs 1).trans out1,data.trans mem⟩
  by_cases hz : slot = 0
  · have guard : ¬ (reg s (liftReg 4)).val < (reg s (liftReg 3)).val :=
      fun h => Nat.ne_of_gt (test.mp h) hz
    obtain ⟨a, halt, state, mem⟩ := run_noOp input s
    have selected : run no input 1 (Phase.initial s) = some ⟨a,1⟩ := halt
    rw [ite_eq_left hz] at base
    subst Q
    rw [Interval.join_empty] at finish
    simpa only [Interval.join_empty] using finish (work := 1) (by decide)
      (by simpa only [ite_eq_right guard] using selected)
      (by rw [state]; exact lo) (by rw [state]; exact up) mem
  · have pos := Nat.pos_of_ne_zero hz
    rw [ite_eq_right hz] at base
    obtain ⟨a, work, bound, ran, out0, out1, mem⟩ :=
      run_present wide word input s row pos picked zero base.1 base.2 pb qb lo up
    exact finish bound (by simpa only [ite_eq_left (test.mpr pos)] using ran) out0 out1 mem

end PaperB.StaticLookup.Occurrence.RamBase
