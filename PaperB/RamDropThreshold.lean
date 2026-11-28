module

public import PaperB.RamWeightedCall
public import PaperB.RamCompare
public import PaperB.StaticDropChildren

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamDropThreshold

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout Slot sliceWords WeightedAt)
open RamWeightedWindow (retainedWords retainedSlot Scratch callProgram run_call CallDirectory)
open RamLadder (atCell)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Fits eval)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def clear : Phase M := opsPhase [.constant 0 0]

private theorem run_clear (input : Input M) (s : State M) :
    ∃ t, run (clear (hi := hi) (hw := hw)).code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      (reg t (liftReg 0)).val = 0 ∧ t.data = s.data := by
  obtain ⟨t, ran, eq⟩ := run_ops input s [.constant 0 0] ⟨trivial, trivial⟩
  refine ⟨t, ran, congrArg (fun I : RamLayoutStraight.Image => I.reg 0) eq, ?_⟩
  apply Array.ext_getElem?
  intro j
  apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
  exact congrArg (fun I : RamLayoutStraight.Image => I.cell j) eq

private def readCut (cutoff : Word bits) : Phase M :=
  opsPhase [.constant 8 cutoff, .read 8 8]

private theorem run_readCut (input : Input M) (s : State M) (cutoff : Word bits)
    (fit : cutoff.val < workCap) {threshold : Nat} (value : atCell s.data cutoff.val threshold) :
    ∃ t, run (readCut (hi := hi) (hw := hw) cutoff).code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      (reg t (liftReg 8)).val = threshold ∧
      (reg t (liftReg 0)).val = (reg s (liftReg 0)).val ∧
      (reg t (liftReg 1)).val = (reg s (liftReg 1)).val ∧ t.data = s.data := by
  have read : (image s).cell cutoff.val = some threshold := value
  have safe : Fits workCap [.constant 8 cutoff, .read 8 8] (image s) := by
    simp [Fits, Op.fits, Op.eval, RamLayoutStraight.Image.setReg, fit, read]
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  have out (r : Fin 15) := congrArg (fun I : RamLayoutStraight.Image => I.reg r) eq
  refine ⟨t, ran, ?_, out 0, out 1, ?_⟩
  · change (image t).reg 8 = _
    rw [out 8]
    simp [eval, Op.eval, RamLayoutStraight.Image.setReg, read]
  · apply Array.ext_getElem?
    intro j
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    exact congrArg (fun I : RamLayoutStraight.Image => I.cell j) eq

private def keep : Program M := #[.halt]

private theorem run_keep (input : Input M) (s : State M) :
    run keep input 1 (Phase.initial s) = some ⟨Phase.initial s, 1⟩ := by
  exact (Steps.zero (Phase.initial s)).halts (step_halt_at rfl)

private def compareCut (cutoff : Word bits) : Phase M :=
  (readCut (hi := hi) (hw := hw) cutoff).link (Compare.branch (liftReg 8) (liftReg 1) clear.code keep)

private theorem run_compareCut (input : Input M) (s : State M) (cutoff : Word bits)
    (fit : cutoff.val < workCap) {threshold : Nat} (value : atCell s.data cutoff.val threshold) :
    ∃ t work, work ≤ 7 ∧ run (compareCut (hi := hi) (hw := hw) cutoff).code input work (Phase.initial s) =
      some ⟨t, work⟩ ∧ (reg t (liftReg 0)).val =
        (if (reg s (liftReg 1)).val ≤ threshold then (reg s (liftReg 0)).val else 0) ∧ t.data = s.data := by
  obtain ⟨a, ra, limit, edge, weight, mem⟩ := run_readCut input s cutoff fit value
  obtain ⟨b, work, small, rb, result, memB⟩ :
      ∃ b work, work ≤ 2 ∧
        run (if (reg a (liftReg 8)).val < (reg a (liftReg 1)).val then clear.code else keep)
          input work (Phase.initial a) = some ⟨b, work⟩ ∧
        (reg b (liftReg 0)).val = (if (reg s (liftReg 1)).val ≤ threshold then
          (reg s (liftReg 0)).val else 0) ∧ b.data = s.data := by
    by_cases passes : (reg s (liftReg 1)).val ≤ threshold
    · have no : ¬ (reg a (liftReg 8)).val < (reg a (liftReg 1)).val := by rw [limit, weight]; omega
      refine ⟨Phase.initial a, 1, by decide, ?_, ?_, mem⟩
      · rw [ite_eq_right no]; exact run_keep input a
      · rw [ite_eq_left passes]; exact edge
    · have yes : (reg a (liftReg 8)).val < (reg a (liftReg 1)).val := by rw [limit, weight]; omega
      obtain ⟨b, rb, got, frame⟩ := run_clear input a
      refine ⟨b, 2, by decide, ?_, ?_, frame.trans mem⟩
      · rw [ite_eq_left yes]; exact rb
      · rw [ite_eq_right passes]; exact got
  obtain ⟨b', branch, regsB, dataB⟩ := Compare.run_branch input a (liftReg 8) (liftReg 1) clear.code keep rb
  let branchPhase : Phase M := Compare.branch (liftReg 8) (liftReg 1) clear.code keep
  obtain ⟨c, _, regsC, dataC, ran, _, _⟩ :=
    run_linked_pair (readCut cutoff) branchPhase.code (Nat.zero_lt_of_lt branchPhase.haltFits) ra branch
  refine ⟨c, 3+(work+2), by omega, ran, ?_, dataC.trans (dataB.trans memB)⟩
  change (c.regs[0]'_).val = _
  simp only [regsC, regsB]
  exact result

def phase (wide : 3 < 2^bits) (S : Slot workCap) (room : retainedWords n ≤ S.words)
    (scratch : Scratch workCap) (pin ptr cutoff : Word bits) : Phase M :=
  let query : Phase M := Compare.normalize (callProgram (hi := hi) (hw := hw) wide S room scratch pin ptr)
  Compare.branch (liftReg 10) (liftReg 11) (query.link (compareCut cutoff)).code clear.code

/-- Zero denotes no qualifying edge. A positive answer names a minimum
edge within the range, together with its threshold guarantee. -/
def Answer {parent : Fin n → Fin n} (weight : Fin n → Nat)
    (a c : Fin n) (threshold result : Nat) : Prop :=
  (result = 0 ∧ ∀ e, OnDownPath parent a c e → threshold < weight e) ∨
  (∃ e, result = e.val ∧ 0 < result ∧ OnDownPath parent a c e ∧ weight e ≤ threshold ∧
    ∀ j, OnDownPath parent a c j → weight e ≤ weight j)

private theorem ordered {F : JumpForest} (valid : ValidJumpForest F) {a c : Fin F.size}
    (anc : IsForestAncestor (_root_.EX24.PreStep.boundedJumpParent valid) a c) : a.val ≤ c.val := by
  obtain ⟨_, inv⟩ := valid.exists_forestInvariant
  induction anc with
  | refl => exact Nat.le_refl _
  | step u _ ih =>
    change a.val ≤ F.parentOf u.val at ih
    by_cases zero : u.val = 0
    · rw [zero, inv.root_parent] at ih
      omega
    · have smaller := (inv.nodes u.val u.isLt).pos_parent_lt (by omega)
      omega

theorem run_phase {F : JumpForest} (valid : ValidJumpForest F) (pos : 0 < F.size)
    (wide : 16 < 2^bits) (word : workCap < 2^bits) (fit : sliceWords F.size < 2^bits)
    (input : Input M) (s : State M) (S : Slot workCap) (room : retainedWords F.size ≤ S.words)
    (scratch : Scratch workCap) (pin ptr cutoff : Word bits)
    (place : RamReadWindow.Placement (retainedSlot S F.size room) scratch.slot pin ptr s)
    {threshold : Nat} (cutFit : cutoff.val < workCap)
    (cutOutside : cutoff.val < scratch.base ∨ scratch.base+4 ≤ cutoff.val)
    (cutAt : atCell s.data cutoff.val threshold)
    {weight : Fin F.size → Nat} {top : Nat} (bounded : ∀ e, weight e ≤ top)
    (resident : WeightedAt wide fit (RamDropWeightInputs.validTree valid pos) true top weight (S.view s.data))
    (a c : Fin F.size) (anc : IsForestAncestor (_root_.EX24.PreStep.boundedJumpParent valid) a c)
    {dir : Nat} (dirFit : dir+9 ≤ workCap) (atDir : (reg s (liftReg 9)).val = dir)
    (directory : CallDirectory F.size dir s.data)
    (left : (reg s (liftReg 10)).val = a.val) (right : (reg s (liftReg 11)).val = c.val) :
    ∃ t work, work ≤ 702 ∧
      run (phase (hi := hi) (hw := hw) (by omega) S room scratch pin ptr cutoff).code
        input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Answer (parent := _root_.EX24.PreStep.boundedJumpParent valid) weight a c threshold (reg t (liftReg 0)).val ∧
      (∀ j, j < scratch.base ∨ scratch.base+4 ≤ j → t.data[j]? = s.data[j]?) := by
  let parent := _root_.EX24.PreStep.boundedJumpParent valid
  let narrow : 3 < 2^bits := by omega
  let query : Phase M := Compare.normalize (callProgram (hi := hi) (hw := hw) narrow S room scratch pin ptr)
  let yes := (query.link (compareCut cutoff)).code
  obtain ⟨b, cost, bound, rb, result, frame⟩ :
      ∃ b cost, cost ≤ 700 ∧
        run (if (reg s (liftReg 10)).val < (reg s (liftReg 11)).val then yes else clear.code)
          input cost (Phase.initial s) = some ⟨b, cost⟩ ∧
        Answer (parent := parent) weight a c threshold (reg b (liftReg 0)).val ∧
        (∀ j, j < scratch.base ∨ scratch.base+4 ≤ j → b.data[j]? = s.data[j]?) := by
    by_cases same : a = c
    · subst c
      obtain ⟨b, rb, absent, dataB⟩ := run_clear input s
      have guard : ¬ (reg s (liftReg 10)).val < (reg s (liftReg 11)).val := by rw [left, right]; omega
      refine ⟨b, 2, by decide, ?_, Or.inl ⟨absent, ?_⟩, fun j _ => congrArg (·[j]?) dataB⟩
      · rw [ite_eq_right guard]; exact rb
      · intro e path
        exact (path.2 path.1).elim
    · have before : a.val < c.val := by
        have le := ordered valid anc
        have ne : a.val ≠ c.val := fun e => same (Fin.ext e)
        omega
      obtain ⟨u, used, edge, cost, ru, got, w, real, separates, best, frameU⟩ :=
        run_call wide word fit input s S room scratch pin ptr place
          (RamDropWeightInputs.validTree valid pos) bounded resident a c same dirFit atDir directory left right
      have rootOutside (e : Fin F.size) (p : OnDownPath parent a c e) : e ≠ ⟨0, pos⟩ :=
        fun e0 => p.2 (e0 ▸ (RamDropWeightInputs.validTree valid pos).isForestAncestor_root _)
      have minPath (j : Fin F.size) (p : OnDownPath parent a c j) : weight edge ≤ weight j :=
        best j (rootOutside j p) ((separates_iff_downPath anc).mpr p)
      obtain ⟨u', ru', regsU, dataU⟩ := Compare.run_normalize input ru
      have read : atCell u'.data cutoff.val threshold := by
        unfold atCell
        rw [dataU, frameU _ cutOutside]
        exact cutAt
      have edgeId : (reg u' (liftReg 0)).val = edge.val := by
        change (u'.regs[0]'_).val = _
        simp only [regsU]; exact got
      have weightU : (reg u' (liftReg 1)).val = weight edge := by
        change (u'.regs[1]'_).val = _
        simp only [regsU]; exact w
      obtain ⟨v, tail, vBound, rv, filtered, dataV⟩ := run_compareCut input u' cutoff cutFit read
      have nonempty := Nat.zero_lt_of_lt (compareCut (hi := hi) (hw := hw) cutoff).haltFits
      obtain ⟨b, _, regsB, dataB, runYes, _, _⟩ :=
        run_linked_pair query (compareCut cutoff).code nonempty ru' rv
      have guard : (reg s (liftReg 10)).val < (reg s (liftReg 11)).val := by rw [left, right]; exact before
      have encoded : (reg b (liftReg 0)).val = (if weight edge ≤ threshold then edge.val else 0) := by
        change (b.regs[0]'_).val = _
        simp only [regsB]
        rw [← weightU, ← edgeId]
        exact filtered
      refine ⟨b, used+1+tail, by omega, ?_, ?_, ?_⟩
      · rw [ite_eq_left guard]; exact runYes
      · by_cases passes : weight edge ≤ threshold
        · rw [ite_eq_left passes] at encoded
          have realId : 0 < edge.val := by
            have nonzero : edge.val ≠ 0 := fun zero => real (Fin.ext zero)
            omega
          exact Or.inr ⟨edge, encoded, encoded.symm ▸ realId, (separates_iff_downPath anc).mp separates, passes, minPath⟩
        · rw [ite_eq_right passes] at encoded
          exact Or.inl ⟨encoded, fun j p => Nat.lt_of_lt_of_le (by omega) (minPath j p)⟩
      · intro j outside
        rw [dataB, dataV, dataU, frameU j outside]
  obtain ⟨t, ran, regs, data⟩ := Compare.run_branch input s (liftReg 10) (liftReg 11) yes clear.code rb
  refine ⟨t, cost+2, by omega, ran, ?_, ?_⟩
  · change Answer weight a c threshold (t.regs[0]'_).val
    simp only [regs]
    exact result
  · intro j outside
    rw [data, frame j outside]

end PaperB.StaticLookup.RamDropThreshold
