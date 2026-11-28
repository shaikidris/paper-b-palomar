module

public import PaperB.OccurrencePathExtrema
public import PaperB.RamWeightedCall
public import PaperB.RamCompare

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Occurrence.RamExtrema

open Machine (Word)
open LabelledQuotient
open ExitMap
open ExitMap.Retention (RankBound)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout Slot sliceWords WeightedAt)
open RamWeightedWindow (Scratch retainedWords retainedSlot CallDirectory callProgram run_call)
open RamQuotientSeed (image opsPhase run_ops)
open RamDataSliceAdapter (liftReg)

variable {n bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def empty (upper : Bool) : Phase M :=
  opsPhase [if upper then .constant 1 0 else .copy 1 8]

private theorem run_empty (input : Input M) (s : State M) (upper : Bool)
    {top : Nat} (topAt : (image s).reg 8 = top) :
    ∃ t, run (empty (hi := hi) (hw := hw) upper).code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      (image t).reg 1 = Weights.encode upper top .empty ∧ t.data = s.data := by
  let op : RamLayoutStraight.Op bits := if upper then .constant 1 0 else .copy 1 8
  have fit : RamLayoutStraight.Fits workCap [op] (image s) := by cases upper <;> trivial
  obtain ⟨t, ran, state⟩ := run_ops input s [op] fit
  refine ⟨t, ran, ?_, ?_⟩
  · rw [congrArg (fun I : RamLayoutStraight.Image => I.reg 1) state]
    cases upper
    · exact topAt
    · rfl
  · apply Array.ext_getElem?
    intro i
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    have exactCell := congrArg (fun I : RamLayoutStraight.Image => I.cell i) state
    cases upper <;> exact exactCell

/-- Query one occurrence extremum. A same-site query supplies the neutral
encoding directly and reads no weighted table. -/
def phase (upper : Bool) (wide : 3 < 2^bits) (S : Slot workCap)
    (room : retainedWords n ≤ S.words) (scratch : Scratch workCap) (pin ptr : Word bits) : Phase M :=
  Compare.branch (liftReg 10) (liftReg 11)
    (callProgram (hi := hi) (hw := hw) wide S room scratch pin ptr) (empty upper).code

theorem run_phase {O : Forest n} (upper : Bool) (top : Nat)
    (bounds : ∀ z, RankBound top (O.entering z).2)
    (wide : 16 < 2^bits) (word : workCap < 2^bits) (fit : sliceWords (4*n+1) < 2^bits)
    (input : Input M) (s : State M) (S : Slot workCap)
    (room : retainedWords (4*n+1) ≤ S.words) (scratch : Scratch workCap) (pin ptr : Word bits)
    (place : RamReadWindow.Placement (retainedSlot S (4*n+1) room) scratch.slot pin ptr s)
    (resident : WeightedAt wide fit (Weights.validTree O) (!upper) top
      (Weights.weight upper top O) (S.view s.data))
    {x z : Site n} {I : Interval} (path : Path O x z I)
    {dir : Nat} (dirFit : dir+9 ≤ workCap) (atDir : (reg s (liftReg 9)).val = dir)
    (directory : CallDirectory (4*n+1) dir s.data)
    (leftAt : (reg s (liftReg 10)).val = x.id.val) (rightAt : (reg s (liftReg 11)).val = z.id.val)
    (neutral : (image s).reg 8 = top) :
    ∃ t work, work ≤ 694 ∧
      run (phase (hi := hi) (hw := hw) upper (by omega) S room scratch pin ptr).code
        input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (image t).reg 1 = Weights.encode upper top I ∧
      (∀ j, j < scratch.base ∨ scratch.base+4 ≤ j → t.data[j]? = s.data[j]?) := by
  let yes : Program M := callProgram (hi := hi) (hw := hw) (by omega) S room scratch pin ptr
  let no : Program M := (empty upper).code
  have result :
      ∃ t work, work ≤ 692 ∧
        run (if (reg s (liftReg 10)).val < (reg s (liftReg 11)).val then yes else no)
          input work (Phase.initial s) = some ⟨t, work⟩ ∧
        (image t).reg 1 = Weights.encode upper top I ∧
        (∀ j, j < scratch.base ∨ scratch.base+4 ≤ j → t.data[j]? = s.data[j]?) := by
    by_cases same : x = z
    · subst z
      obtain ⟨t, ran, answer, kept⟩ := run_empty input s upper neutral
      have val := path.weight_unique (.empty x)
      have guard : ¬ (reg s (liftReg 10)).val < (reg s (liftReg 11)).val := by rw [leftAt, rightAt]; omega
      exact ⟨t, 2, by decide, by rw [ite_eq_right guard]; exact ran,
        by rw [val]; exact answer, fun j _ => congrArg (·[j]?) kept⟩
    · have distinct : x.id ≠ z.id := fun eq => same (Site.id_injective eq)
      have before : x.id.val < z.id.val := by
        have le := path.id_le
        have ne : x.id.val ≠ z.id.val := fun eq => distinct (Fin.ext eq)
        omega
      have guard : (reg s (liftReg 10)).val < (reg s (liftReg 11)).val := by rw [leftAt, rightAt]; exact before
      let w := Weights.weight upper top O
      let tree := Weights.validTree O
      obtain ⟨t, cost, edge, bound, ran, _, result, real, separate, optimum, frame⟩ :=
        run_call wide word fit input s S room scratch pin ptr place tree
          (Weights.weightFits upper top O bounds) resident x.id z.id distinct dirFit atDir directory leftAt rightAt
      have on := (separates_iff_downPath path.ancestor).mp separate
      obtain ⟨limits, hits⟩ := path.extrema upper top bounds
      obtain ⟨pick, atPick, value⟩ := hits same
      have pickReal : pick ≠ 0 := fun eq => atPick.2 (eq ▸ tree.isForestAncestor_root _)
      have reached := optimum pick pickReal ((separates_iff_downPath path.ancestor).mpr atPick)
      have cannot := limits edge on
      have answer : w edge = Weights.encode upper top I := by
        change (if (!upper) then w edge ≤ w pick else w pick ≤ w edge) at reached
        change w pick = Weights.encode upper top I at value
        rw [value] at reached
        change (if upper then w edge ≤ Weights.encode upper top I else Weights.encode upper top I ≤ w edge)
          at cannot
        cases upper <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at reached cannot <;> omega
      refine ⟨t, cost, bound, ?_, result.trans answer, frame⟩
      rw [ite_eq_left guard]
      exact ran
  obtain ⟨b, cost, bound, rb, answer, frame⟩ := result
  obtain ⟨t, ran, regs, data⟩ := Compare.run_branch input s (liftReg 10) (liftReg 11) yes no rb
  refine ⟨t, cost+2, by omega, ran, ?_, ?_⟩
  · change (t.regs[1]'_).val = _
    simp only [regs]
    exact answer
  · intro j outside
    rw [data, frame j outside]

end PaperB.StaticLookup.Occurrence.RamExtrema
