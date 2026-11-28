module

public import PaperB.RamWeightedSort
public import PaperB.RamCountLoop
public import PaperB.RamLayoutStraight
public import PaperB.RamEndpointSelect
public import PaperB.RamLevelTableBuild

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Reconstruction.WeightedSort.Prepare

open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open PaperB.RamForestProgram.CountLoop (Invariant)
open PaperB.RamForestProgram.RawBuild
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

/-- Source weights are a dense column indexed by original vertex ID. -/
structure Source (n cap : Nat) where
  base : Nat
  above : dictBase n 0 ≤ base
  fits : base + n ≤ cap

/-- Place the source immediately after the original sort arena.
This uses `33*n + 17` writable words in total. -/
def Source.packed (n : Nat) : Source n (rawWorkCap n 0 + n) where
  base := rawWorkCap n 0
  above := by
    unfold rawWorkCap dictBase candSndBBase candFstBBase candSndABase candFstABase
      predBufBase rowEndBase rowStartBase ranksBase orderBase stampsBase indegBase csrArenaWords
    omega
  fits := Nat.le_refl _

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

structure Controls (S : Source n workCap) (root : Fin n) (bound : Nat) (s : State M) : Prop where
  weights : (reg s 2).val = S.base
  rootAt : (reg s 3).val = root.val
  boundAt : (reg s 4).val = bound
  first : (reg s 14).val = candFstABase n 0
  second : (reg s 1).val = candSndABase n 0

structure Raw (S : Source n workCap) (root : Fin n) (bound : Nat) (s : State M) : Prop where
  controls : Controls S root bound s
  count : (reg s 0).val = n
  spareFirst : (reg s 11).val = candFstBBase n 0
  spareSecond : (reg s 12).val = candSndBBase n 0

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

private def fixed (n : Nat) (s : State M) : Prop :=
  (reg s 7).val = 0 ∧ (reg s 5).val = 1 ∧ (reg s 10).val = n - 1

private def setupOps (wide : 8 ≤ 2 ^ bits) : List (Op bits) :=
  [.constant 13 ⟨3, Nat.lt_of_lt_of_le (by decide : 3 < 8) wide⟩, .store 13 11,
    .constant 13 ⟨4, Nat.lt_of_lt_of_le (by decide : 4 < 8) wide⟩, .store 13 12,
    .constant 7 0, .constant 5 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 8) wide⟩,
    .copy 9 7, .subtract 10 0 5]

private def setup (wide : 8 ≤ 2 ^ bits) : Phase M := RamLayoutStraight.phase (setupOps wide)

set_option linter.unusedSimpArgs false in
private theorem run_setup (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    (S : Source n workCap) (root : Fin n) (bound : Nat)
    (room : rawWorkCap n 0 ≤ workCap) (raw : Raw S root bound s) :
    ∃ t, run (setup wide).code input 9 (Phase.initial s) = some ⟨t, 9⟩ ∧
      Controls S root bound t ∧ fixed n t ∧ (reg t 9).val = 0 ∧
      atCell t.data 3 (candFstBBase n 0) ∧ atCell t.data 4 (candSndBBase n 0) ∧
      (∀ j, j ≠ 3 → j ≠ 4 → t.data[j]? = s.data[j]?) := by
  let I := image s
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have pos := root.isLt
  have count : I.reg 0 = n := raw.count
  have safe : Fits workCap (setupOps wide) I := by
    simp (disch := decide) only [setupOps, Fits, Op.fits, Op.eval, regCell, regSame, regOther,
      Fin.val_mk, count, true_and, and_true]
    unfold rawWorkCap at room
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (setupOps wide) init safe
  have regs (r : Fin 15) (keep : some r ∉ (setupOps wide).map Op.destination) :
      (reg t r).val = (reg s r).val := by rw [out.1, RamLayoutStraight.eval_reg_eq _ _ _ keep]; rfl
  have cells (j : Nat) : (t.data[j]?).map Fin.val =
      ((I.setCell 3 (candFstBBase n 0)).setCell 4 (candSndBBase n 0)).cell j := by
    have first : I.reg 11 = candFstBBase n 0 := raw.spareFirst
    have second : I.reg 12 = candSndBBase n 0 := raw.spareSecond
    rw [out.2]
    simp (disch := decide) only [eval, setupOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, regCell, cellReg, commuteWrite, Fin.val_mk, first, second]
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨out.1 7, out.1 5, ?_⟩, out.1 9, ?_, ?_, ?_⟩
  · exact (regs 2 (by simp [setupOps, Op.destination])).trans raw.controls.weights
  · exact (regs 3 (by simp [setupOps, Op.destination])).trans raw.controls.rootAt
  · exact (regs 4 (by simp [setupOps, Op.destination])).trans raw.controls.boundAt
  · exact (regs 14 (by simp [setupOps, Op.destination])).trans raw.controls.first
  · exact (regs 1 (by simp [setupOps, Op.destination])).trans raw.controls.second
  · exact (out.1 10).trans (congrArg (fun v : Nat => v-1) count)
  · unfold atCell; rw [cells]; rfl
  · unfold atCell; rw [cells]; rfl
  · intro j first second
    apply keepCell
    rw [cells]
    simp only [Image.setCell, first, second, ite_false]
    rfl

private def choose : RamEndpointSelect.Pick := ⟨false, 9, 3, 8, 9, 6⟩

private def offset : Phase M := RamLayoutStraight.phase ([.add 6 9 5] : List (Op bits))

private def writeOps (reverse : Bool) : List (Op bits) :=
  [.add 13 2 8, .read 6 13] ++
    (if reverse then [.subtract 6 4 6] else []) ++
    [.add 13 14 9, .store 13 6, .add 13 1 9, .store 13 8, .add 9 9 5]

private def write (reverse : Bool) : Phase M := RamLayoutStraight.phase (writeOps reverse)

private def rowPhase (reverse : Bool) : Phase M := pipelinePhase [offset, choose.phase, write reverse]

set_option linter.unusedSimpArgs false in
private theorem run_write (reverse : Bool) (input : Input M) (s : State M)
    (S : Source n workCap) (root : Fin n) (bound : Nat) (weight : Fin n → Nat)
    (i : Fin (n-1)) (controls : Controls S root bound s) (stable : fixed n s)
    (index : (reg s 9).val = i.val)
    (id : (reg s 8).val = (WeightedOrder.skip root i).val)
    (w : atCell s.data (S.base + (WeightedOrder.skip root i).val) (weight (WeightedOrder.skip root i)))
    (bounded : weight (WeightedOrder.skip root i) ≤ bound) :
    ∃ t work, work ≤ 9 ∧
      run (write reverse).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Controls S root bound t ∧ fixed n t ∧ (reg t 9).val = i.val + 1 ∧
      atCell t.data (candFstABase n 0 + i.val)
        (WeightedOrder.key reverse bound weight (WeightedOrder.skip root i)).1 ∧
      atCell t.data (candSndABase n 0 + i.val) (WeightedOrder.skip root i).val ∧
      (∀ j, j ≠ candFstABase n 0 + i.val → j ≠ candSndABase n 0 + i.val → t.data[j]? = s.data[j]?) := by
  let v := WeightedOrder.skip root i
  let I := image s
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have wt : I.cell (S.base + v.val) = some (weight v) := w
  have vFit := v.isLt
  have weightBound : weight v ≤ bound := bounded
  have iFit := i.isLt
  have cap := S.fits
  have above := S.above
  have fitsN : n ≤ workCap := by omega
  have iv : I.reg 9 = i.val := index
  have vertex : I.reg 8 = v.val := id
  have ws : I.reg 2 = S.base := controls.weights
  have upper : I.reg 4 = bound := controls.boundAt
  have first : I.reg 14 = candFstABase n 0 := controls.first
  have second : I.reg 1 = candSndABase n 0 := controls.second
  have one : I.reg 5 = 1 := stable.2.1
  have banks : candSndABase n 0 = candFstABase n 0 + n := rfl
  have safe : Fits workCap (writeOps (bits := bits) reverse) I := by
    cases reverse <;>
      simp (disch := decide) only [writeOps, Bool.false_eq_true, ite_false, ite_true, List.cons_append,
        List.nil_append, Fits, Op.fits, Op.eval, regSame, regOther, regCell, cellReg, iv, vertex,
        ws, upper, first, second, wt, one, Option.getD_some, Option.isSome_some, true_and, and_true] <;>
      unfold dictBase candSndBBase candFstBBase at above <;> omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (writeOps reverse) init safe
  have cost : (writeOps (bits := bits) reverse).length + 1 ≤ 9 := by cases reverse <;> simp [writeOps]
  have unchanged (r : Fin 15) (stable : some r ∉ (writeOps (bits := bits) reverse).map Op.destination) :
      (reg t r).val = (reg s r).val := by
    rw [out.1, RamLayoutStraight.eval_reg_eq _ _ _ stable]; rfl
  have cells (j : Nat) : (t.data[j]?).map Fin.val =
      ((I.setCell (candFstABase n 0 + i.val) (WeightedOrder.key reverse bound weight v).1).setCell
        (candSndABase n 0 + i.val) v.val).cell j := by
    rw [out.2]
    cases reverse <;>
      simp (disch := decide) only [eval, writeOps, List.cons_append, List.nil_append, Bool.false_eq_true,
        ite_false, ite_true, List.foldl_cons, List.foldl_nil, Op.eval, regSame, regOther, regCell,
        cellReg, commuteWrite, iv, vertex, ws, upper, first, second, wt, one, Option.getD_some,
        WeightedOrder.key]
  refine ⟨t, _, cost, ran, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (unchanged 2 (by cases reverse <;> simp [writeOps, Op.destination])).trans controls.weights
  · exact (unchanged 3 (by cases reverse <;> simp [writeOps, Op.destination])).trans controls.rootAt
  · exact (unchanged 4 (by cases reverse <;> simp [writeOps, Op.destination])).trans controls.boundAt
  · exact (unchanged 14 (by cases reverse <;> simp [writeOps, Op.destination])).trans controls.first
  · exact (unchanged 1 (by cases reverse <;> simp [writeOps, Op.destination])).trans controls.second
  · exact (unchanged 7 (by cases reverse <;> simp [writeOps, Op.destination])).trans stable.1
  · exact (unchanged 5 (by cases reverse <;> simp [writeOps, Op.destination])).trans stable.2.1
  · exact (unchanged 10 (by cases reverse <;> simp [writeOps, Op.destination])).trans stable.2.2
  · rw [out.1]
    cases reverse <;>
      simp (disch := decide) only [eval, writeOps, List.cons_append, List.nil_append, Bool.false_eq_true,
        ite_false, ite_true, List.foldl_cons, List.foldl_nil, Op.eval, regSame, regOther, regCell,
        cellReg, iv, vertex, ws, upper, first, second, wt, one, Option.getD_some]
  · unfold atCell
    rw [cells]
    have distinct : candFstABase n 0 ≠ candSndABase n 0 := by
      unfold candSndABase
      omega
    simp [Image.setCell, distinct, v]
  · unfold atCell
    rw [cells]
    simp [Image.setCell, v]
  · intro j left right
    apply keepCell
    rw [cells]
    simp only [Image.setCell, left, right, ite_false]
    rfl

private theorem Controls.carry {S : Source n workCap} {root : Fin n} {bound : Nat}
    {s t : State M} (old : Controls S root bound s)
    (keep : ∀ r : Fin 15, r ≠ 6 → r ≠ 8 → reg t r = reg s r) : Controls S root bound t :=
  ⟨by rw [keep 2 (by decide) (by decide), old.weights],
   by rw [keep 3 (by decide) (by decide), old.rootAt],
   by rw [keep 4 (by decide) (by decide), old.boundAt],
   by rw [keep 14 (by decide) (by decide), old.first],
   by rw [keep 1 (by decide) (by decide), old.second]⟩

private theorem fixed_carry {s t : State M} (old : fixed n s)
    (keep : ∀ r : Fin 15, r ≠ 6 → r ≠ 8 → reg t r = reg s r) : fixed n t :=
  ⟨by rw [keep 7 (by decide) (by decide), old.1],
   by rw [keep 5 (by decide) (by decide), old.2.1],
   by rw [keep 10 (by decide) (by decide), old.2.2]⟩

set_option linter.unusedSimpArgs false in
private theorem run_row (reverse : Bool) (input : Input M) (s : State M)
    (S : Source n workCap) (root : Fin n) (bound : Nat) (weight : Fin n → Nat)
    (i : Fin (n-1)) (controls : Controls S root bound s) (stable : fixed n s)
    (index : (reg s 9).val = i.val)
    (w : atCell s.data (S.base + (WeightedOrder.skip root i).val) (weight (WeightedOrder.skip root i)))
    (bounded : weight (WeightedOrder.skip root i) ≤ bound) :
    ∃ t work, work ≤ 17 ∧
      run (rowPhase reverse).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Controls S root bound t ∧ fixed n t ∧ (reg t 9).val = i.val + 1 ∧
      atCell t.data (candFstABase n 0 + i.val)
        (WeightedOrder.key reverse bound weight (WeightedOrder.skip root i)).1 ∧
      atCell t.data (candSndABase n 0 + i.val) (WeightedOrder.skip root i).val ∧
      (∀ j, j ≠ candFstABase n 0 + i.val → j ≠ candSndABase n 0 + i.val → t.data[j]? = s.data[j]?) := by
  let I := image s
  let ops : List (Op bits) := [.add 6 9 5]
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have idx : I.reg 9 = i.val := index
  have one : I.reg 5 = 1 := stable.2.1
  have iFit := i.isLt
  have cap := S.fits
  have safe : Fits workCap ops I := by
    simp [ops, Fits, Op.fits, idx, one]
    omega
  obtain ⟨a, _, ranA, _, _, view⟩ := RamLayoutStraight.run_phase input s ops init safe
  have memA : a.data = s.data := Array.ext_getElem? (fun j => keepCell j (view.2 j))
  have regsA (r : Fin 15) (keep : r ≠ 6) : reg a r = reg s r := by
    apply Fin.ext
    rw [view.1]
    simp [eval, ops, Op.eval, Image.setReg, keep]
    rfl
  have inc : (reg a 6).val = i.val + 1 := by
    rw [view.1]
    change I.reg 9 + I.reg 5 = i.val + 1
    rw [idx, one]
  obtain ⟨b, wb, cb, ranB, sel, memB, regsB⟩ := RamEndpointSelect.run_less input a 9 3 8 9 6
  have kept (r : Fin 15) (keep6 : r ≠ 6) (keep8 : r ≠ 8) : reg b r = reg s r :=
    (regsB r keep8).trans (regsA r keep6)
  have eqId : (reg b 8).val = (WeightedOrder.skip root i).val := by
    rw [sel, regsA 9 (by decide), regsA 3 (by decide), index, controls.rootAt]
    unfold WeightedOrder.skip
    split
    · rw [regsA 9 (by decide), index]
    · exact inc
  obtain ⟨c, wc, cc, ranC, ctl, fixedC, next, left, right, memC⟩ :=
    run_write reverse input b S root bound weight i (controls.carry kept) (fixed_carry stable kept)
      (by rw [kept 9 (by decide) (by decide), index]) eqId (by rw [memB, memA]; exact w) bounded
  have phases : PhasesRun input [offset, choose.phase, write reverse] s (Phase.initial c)
      (2 + (wb + (wc + 1))) := .cons ranA (.cons ranB (.cons ranC .nil))
  obtain ⟨t, _, regs, mem, ran, _, _⟩ := run_pipeline phases
  have regFrame (r : Fin 15) := MicroTableBuild.linked_register_eq regs r
  refine ⟨t, 2 + (wb + (wc + 1)), by omega, ?_, ctl.carry (fun r _ _ => regFrame r), fixed_carry fixedC
    (fun r _ _ => regFrame r), ?_, ?_, ?_, ?_⟩
  · simpa only [rowPhase, pipelinePhase_code] using ran
  · rw [regFrame]; exact next
  · rwa [mem, Phase.initial_data]
  · rwa [mem, Phase.initial_data]
  · intro j p q
    rw [mem, Phase.initial_data, memC j p q, memB, memA]

private def loopPhase (reverse : Bool) : Phase M :=
  PaperB.RamForestProgram.CountLoop.phase (rowPhase reverse) 9 10

private theorem run_loop (reverse : Bool) (input : Input M) (s : State M)
    (S : Source n workCap) (root : Fin n) (bound : Nat) (weight : Fin n → Nat)
    (controls : Controls S root bound s) (stable : fixed n s) (start : (reg s 9).val = 0)
    (weights : ∀ v : Fin n, atCell s.data (S.base + v.val) (weight v))
    (bounded : ∀ v, weight v ≤ bound) :
    ∃ t work, work ≤ 18*(n-1)+2 ∧
      run (loopPhase reverse).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Controls S root bound t ∧ fixed n t ∧
      (∀ i : Fin (n-1), atCell t.data (candFstABase n 0 + i.val)
        (WeightedOrder.key reverse bound weight (WeightedOrder.skip root i)).1 ∧
        atCell t.data (candSndABase n 0 + i.val) (WeightedOrder.skip root i).val) ∧
      (∀ j, j < 6 ∨ dictBase n 0 ≤ j → t.data[j]? = s.data[j]?) := by
  let P (k : Nat) (a : State M) : Prop :=
    Controls S root bound a ∧ fixed n a ∧ (reg a 9).val = k ∧
      (∀ i : Fin (n-1), i.val < k → atCell a.data (candFstABase n 0 + i.val)
        (WeightedOrder.key reverse bound weight (WeightedOrder.skip root i)).1 ∧
        atCell a.data (candSndABase n 0 + i.val) (WeightedOrder.skip root i).val) ∧
      (∀ j, j < 6 ∨ dictBase n 0 ≤ j → a.data[j]? = s.data[j]?)
  have loop : Invariant (rowPhase reverse) 9 10 input (n-1) 17 P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ regs mem h
      exact ⟨h.1.carry (fun r _ _ => regs r), fixed_carry h.2.1 (fun r _ _ => regs r),
        by rw [regs, h.2.2.1], by rw [mem]; exact h.2.2.2⟩
    · intro _ _ lt h
      rwa [h.2.2.1, h.2.1.2.2]
    · intro _ h
      rw [h.2.2.1, h.2.1.2.2]
      exact Nat.le_refl _
    · intro k a inside h
      let i : Fin (n-1) := ⟨k, inside⟩
      let v := WeightedOrder.skip root i
      have w : atCell a.data (S.base + v.val) (weight v) := by
        have above := S.above
        unfold atCell
        rw [h.2.2.2.2 _ (Or.inr (by omega))]
        exact weights v
      obtain ⟨t, ticks, cost, ran, ctl, fix, next, left, right, frame⟩ :=
        run_row reverse input a S root bound weight i h.1 h.2.1 h.2.2.1 w (bounded v)
      refine ⟨t, ticks, cost, ran, ctl, fix, next, ?_, ?_⟩
      · intro j before
        by_cases eq : j = i
        · subst j; exact ⟨left, right⟩
        have diff : j.val ≠ k := fun p => eq (Fin.ext p)
        have existsBefore := h.2.2.2.1 j (by omega)
        have fit := j.isLt
        have keep (x : Nat) (loc : x = candFstABase n 0 + j.val ∨ x = candSndABase n 0 + j.val) :
            t.data[x]? = a.data[x]? := by
          apply frame <;> unfold candSndABase at * <;> omega
        exact ⟨by unfold atCell; rw [keep _ (Or.inl rfl)]; exact existsBefore.1,
          by unfold atCell; rw [keep _ (Or.inr rfl)]; exact existsBefore.2⟩
      · intro j outside
        have last : candSndABase n 0 + i.val < dictBase n 0 := by
          unfold dictBase candSndBBase candFstBBase
          omega
        have first : 6 ≤ candFstABase n 0 := by
          unfold candFstABase predBufBase rowEndBase rowStartBase ranksBase orderBase stampsBase
            indegBase csrArenaWords
          omega
        exact (frame j (by unfold candSndABase at last; omega)
          (by unfold candSndABase at *; omega)).trans (h.2.2.2.2 j outside)
  obtain ⟨t, work, _, cost, ran, _, _, h⟩ :=
    PaperB.RamForestProgram.CountLoop.run_phase loop s
      ⟨controls, stable, start, fun _ impossible => (Nat.not_lt_zero _ impossible).elim, fun _ _ => rfl⟩
  exact ⟨t, work, cost, ran, h.1, h.2.1, fun i => h.2.2.2.1 i i.isLt, h.2.2.2.2⟩

/-- Build the keys from packed weights, skip the root, and run the
verified merge sorter. The output ID column determines the semantic
edge order and the source weight column remains intact. -/
def sortFromWeights (wide : 8 ≤ 2 ^ bits) (reverse : Bool) : Phase M :=
  pipelinePhase [setup wide, loopPhase reverse, RamForestProgram.DictSort.sortPhase hi hw wide]

theorem run_from_weights (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    (S : Source n workCap) (root : Fin n) (reverse : Bool) (bound : Nat) (weight : Fin n → Nat)
    (room : rawWorkCap n 0 ≤ workCap) (raw : Raw S root bound s)
    (weights : ∀ v : Fin n, atCell s.data (S.base + v.val) (weight v))
    (bounded : ∀ v, weight v ≤ bound) :
    ∃ t work states, work ≤ (51*n+11)*OracleContract.L n + 18*(n-1) + 21 ∧
      run (sortFromWeights wide reverse).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (sortFromWeights wide reverse).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (reg t 1).val = candSndABase n 0 ∧ (reg t 10).val = n - 1 ∧
      (∃ xs, ∃ valid : WeightedOrder.Sorted root reverse bound weight xs,
        ∀ i : Fin (n-1), atCell t.data (candSndABase n 0 + i.val) (valid.order.edge i).val) ∧
      (∀ j, j < 3 ∨ j = 5 ∨ dictBase n 0 ≤ j → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, ra, controls, stable, index, first, second, memA⟩ :=
    run_setup wide input s S root bound room raw
  have rawWeights (v : Fin n) : atCell a.data (S.base + v.val) (weight v) := by
    have lo := S.above
    have dictLo : 6 ≤ dictBase n 0 := by
      unfold dictBase candSndBBase candFstBBase candSndABase candFstABase predBufBase rowEndBase
        rowStartBase ranksBase orderBase stampsBase indegBase csrArenaWords
      omega
    unfold atCell
    rw [memA _ (by omega) (by omega)]
    exact weights v
  obtain ⟨b, wb, cb, rb, ctl, fix, rows, memB⟩ :=
    run_loop reverse input a S root bound weight controls stable index rawWeights bounded
  have ready : Ready root reverse bound weight b := by
    refine ⟨fix.1, fix.2.1, fix.2.2, ctl.first, ctl.second, ?_, ?_, ?_⟩
    · unfold atCell at *
      rw [memB _ (Or.inl (by decide))]
      exact first
    · unfold atCell at *
      rw [memB _ (Or.inl (by decide))]
      exact second
    · intro i
      have read : (WeightedOrder.keys root reverse bound weight)[i.val]'(by
          rw [WeightedOrder.length_keys]; exact i.isLt) =
          WeightedOrder.key reverse bound weight (WeightedOrder.skip root i) := by
        exact List.getElem_ofFn _
      dsimp only
      rw [read]
      exact rows i
  obtain ⟨c, wc, _, cc, rc, _, _, output, len, sorted, memC⟩ := run_encoded wide input b room ready
  have phases : PhasesRun input
      [setup wide, loopPhase reverse, RamForestProgram.DictSort.sortPhase hi hw wide] s
      (Phase.initial c) (9 + (wb + (wc + 1))) := .cons ra (.cons rb (.cons rc .nil))
  obtain ⟨t, states, regs, mem, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  refine ⟨t, _, states, by omega, ran, trace, peak, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Fin.val (MicroTableBuild.linked_register_eq regs 1)).trans output
  · exact (congrArg Fin.val (MicroTableBuild.linked_register_eq regs 10)).trans len
  · rw [mem, Phase.initial_data]
    exact sorted
  · intro j preserved
    have dictLo : 6 ≤ dictBase n 0 := by
      unfold dictBase candSndBBase candFstBBase candSndABase candFstABase predBufBase rowEndBase
        rowStartBase ranksBase orderBase stampsBase indegBase csrArenaWords
      omega
    rw [mem, Phase.initial_data, memC j (by omega), memB j (by omega),
      memA j (by omega) (by omega)]

end PaperB.StaticLookup.Reconstruction.WeightedSort.Prepare
