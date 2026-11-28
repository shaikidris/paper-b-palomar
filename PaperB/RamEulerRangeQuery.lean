module

public import PaperB.RamEulerEndpoints
public import PaperB.RamEulerMiddleGuard
public import PaperB.RamStaticEulerSeal

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerRangeQuery

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamBlockMetadata (blockLast)

section Partition

variable {n width : Nat} (positive : 0 < width) (nonempty : 0 < n)

local notation "P" => uniformPartition n width positive nonempty

private theorem startEq (a : Fin (blockCount n width)) : (P).start a = a.val * width := by
  simp only [uniformPartition, Array.getElem_ofFn]

private theorem stopEq (a : Fin (blockCount n width)) : (P).stop a = blockLast a + 1 := by
  have pos := (P).nonempty a
  simp only [uniformPartition, Array.getElem_ofFn, Nat.succ_mul, blockLast] at pos ⊢
  omega

private theorem leftRange {values : Fin n → Nat} {lo hiPos l : Fin n}
    (diff : ((P).owner lo).val < ((P).owner hiPos).val)
    (clipped : IsMinimum values (max lo.val (((P).owner lo).val * width))
      (min hiPos.val (blockLast ((P).owner lo)) + 1) l) :
    IsMinimum values lo.val ((P).stop ((P).owner lo)) l := by
  have lower := ((P).contains lo).1
  have upper := Nat.le_trans ((P).before _ _ diff) ((P).contains hiPos).1
  rw [← startEq positive nonempty, Nat.max_eq_left lower] at clipped
  have endEq := stopEq positive nonempty ((P).owner lo)
  have lastLe : blockLast ((P).owner lo) ≤ hiPos.val := by omega
  rw [Nat.min_eq_right lastLe, ← endEq] at clipped
  exact clipped

private theorem rightRange {values : Fin n → Nat} {lo hiPos r : Fin n}
    (diff : ((P).owner lo).val < ((P).owner hiPos).val)
    (clipped : IsMinimum values (max lo.val (((P).owner hiPos).val * width))
      (min hiPos.val (blockLast ((P).owner hiPos)) + 1) r) :
    IsMinimum values ((P).start ((P).owner hiPos)) (hiPos.val + 1) r := by
  have left := ((P).contains lo).2
  have gap := (P).before _ _ diff
  have lastPos := ((P).contains hiPos).2
  have endEq := stopEq positive nonempty ((P).owner hiPos)
  have lower : lo.val ≤ (P).start ((P).owner hiPos) := by omega
  have upper : hiPos.val ≤ blockLast ((P).owner hiPos) := by omega
  rw [← startEq positive nonempty, Nat.max_eq_right lower, Nat.min_eq_left upper] at clipped
  exact clipped

private theorem sameRanges {values : Fin n → Nat} {lo hiPos l r : Fin n}
    (same : (P).owner lo = (P).owner hiPos)
    (left : IsMinimum values (max lo.val (((P).owner lo).val * width))
      (min hiPos.val (blockLast ((P).owner lo)) + 1) l)
    (right : IsMinimum values (max lo.val (((P).owner hiPos).val * width))
      (min hiPos.val (blockLast ((P).owner hiPos)) + 1) r) :
    IsMinimum values lo.val (hiPos.val + 1) (smallerIndex values l r) := by
  have leftAt := ((P).contains lo).1
  have rightAt := ((P).contains hiPos).2
  have stop := stopEq positive nonempty ((P).owner hiPos)
  have bound : hiPos.val ≤ blockLast ((P).owner hiPos) := by omega
  rw [same] at left leftAt
  rw [← startEq positive nonempty, Nat.max_eq_left leftAt, Nat.min_eq_left bound] at left right
  exact minimum_of_cover left right (by have := left.1; have := left.2.1; omega)
    ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem withoutMiddle {values : Fin n → Nat} {lo hiPos l r : Fin n}
    (ordered : lo.val ≤ hiPos.val)
    (empty : ((P).owner hiPos).val ≤ ((P).owner lo).val + 1)
    (left : IsMinimum values (max lo.val (((P).owner lo).val * width))
      (min hiPos.val (blockLast ((P).owner lo)) + 1) l)
    (right : IsMinimum values (max lo.val (((P).owner hiPos).val * width))
      (min hiPos.val (blockLast ((P).owner hiPos)) + 1) r) :
    IsMinimum values lo.val (hiPos.val + 1) (smallerIndex values l r) := by
  by_cases same : (P).owner lo = (P).owner hiPos
  · exact sameRanges positive nonempty same left right
  · have ne : ((P).owner lo).val ≠ ((P).owner hiPos).val := fun h => same (Fin.ext h)
    have order := (P).owner_mono ordered
    have diff : ((P).owner lo).val < ((P).owner hiPos).val := by omega
    have join := (P).adjacent ((P).owner lo) ((P).owner hiPos) (by omega)
    have leftMin := leftRange positive nonempty diff left
    have rightMin := rightRange positive nonempty diff right
    have leftInside := ((P).contains lo).2
    have rightInside := ((P).contains hiPos).1
    exact minimum_of_cover leftMin rightMin (Nat.le_of_eq join.symm) ⟨by omega, by omega⟩

private theorem smallerValue (values : Fin n → Nat) (a b : Fin n) :
    values (smallerIndex values a b) = min (values a) (values b) := by
  unfold smallerIndex
  split
  · rename_i left
    rw [Nat.min_eq_left left]
  · rename_i right
    rw [Nat.min_eq_right ((show values b ≤ values a by omega))]

private theorem smallerMember (values : Fin n → Nat) (a b : Fin n) :
    smallerIndex values a b = a ∨ smallerIndex values a b = b := by
  unfold smallerIndex
  split <;> simp

private theorem withMiddle {values : Fin n → Nat} {lo hiPos l r m : Fin n}
    (middle : ((P).owner lo).val + 1 < ((P).owner hiPos).val)
    (left : IsMinimum values (max lo.val (((P).owner lo).val * width))
      (min hiPos.val (blockLast ((P).owner lo)) + 1) l)
    (right : IsMinimum values (max lo.val (((P).owner hiPos).val * width))
      (min hiPos.val (blockLast ((P).owner hiPos)) + 1) r)
    (center : IsMinimum values
      ((P).start ⟨((P).owner lo).val + 1, by have := ((P).owner hiPos).isLt; omega⟩)
      ((P).stop ⟨((P).owner hiPos).val - 1, by have := ((P).owner hiPos).isLt; omega⟩) m) :
    IsMinimum values lo.val (hiPos.val + 1) (smallerIndex values (smallerIndex values l r) m) := by
  let a := (P).owner lo
  let b := (P).owner hiPos
  have diff : a.val < b.val := by omega
  let f : Fin (blockCount n width) := ⟨a.val + 1, by have := b.isLt; omega⟩
  let g : Fin (blockCount n width) := ⟨b.val - 1, by have := b.isLt; omega⟩
  have leftJoin := (P).adjacent a f rfl
  have rightAddress : g.val + 1 = b.val := by dsimp only [g]; omega
  have rightJoin := (P).adjacent g b rightAddress
  have leftMin := leftRange positive nonempty diff left
  have rightMin := rightRange positive nonempty diff right
  have center' : IsMinimum values ((P).start f) ((P).stop g) m := center
  have ⟨ml, mr, mb⟩ := center'
  have ⟨ll, lr, lb⟩ := leftMin
  have ⟨rl, rr, rb⟩ := rightMin
  have aStop : lo.val < (P).stop a := ((P).contains lo).2
  have bStart : (P).start b ≤ hiPos.val := ((P).contains hiPos).1
  change l.val < (P).stop a at lr
  change (P).start b ≤ r.val at rl
  let e := smallerIndex values l r
  let p := smallerIndex values e m
  have eVal : values e = min (values l) (values r) := smallerValue _ _ _
  have pVal : values p = min (values e) (values m) := smallerValue _ _ _
  have eBounds : lo.val ≤ e.val ∧ e.val < hiPos.val + 1 := by
    have separated := (P).before a b diff
    rcases smallerMember values l r with h | h
    · change e = l at h
      rw [h]
      omega
    · change e = r at h
      rw [h]
      omega
  have pBounds : lo.val ≤ p.val ∧ p.val < hiPos.val + 1 := by
    rcases smallerMember values e m with h | h
    · change p = e at h
      rwa [h]
    · change p = m at h
      rw [h]
      omega
  refine ⟨pBounds.1, pBounds.2, ?_⟩
  intro j low high
  by_cases before : j.val < (P).stop a
  · have le : values p ≤ values l := by rw [pVal, eVal]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    exact Nat.le_trans le (lb j low before)
  · by_cases after : (P).start b ≤ j.val
    · have le : values p ≤ values r := by rw [pVal, eVal]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      exact Nat.le_trans le (rb j after high)
    · have le : values p ≤ values m := by rw [pVal]; exact Nat.min_le_right _ _
      exact Nat.le_trans le (mb j (by omega) (by omega))

end Partition

variable {bits inputCap workCap extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def guardTail (wide : 1 < 2 ^ bits) : Phase M :=
  (RamEulerMiddleGuard.scratchPhase (hi := hi) (hw := hw) wide).link (RamEulerMiddleGuard.guardPhase wide)

private def selectionTail (wide : 1 < 2 ^ bits) : Phase M :=
  (RamEulerSelectMinimum.selectPhase (hi := hi) (hw := hw)).link (guardTail wide)

/-- Resolve any nonempty Euler interval using two endpoint probes and
at most one lookup on whole intervening blocks. -/
def queryPhase (wide : 1 < 2 ^ bits) : Phase M :=
  (RamEulerEndpoints.endpointsPhase (hi := hi) (hw := hw) wide).link (selectionTail wide)

/-- The full fixed Euler range query, from the immutable index alone and
one writable scratch word. This includes both endpoint probes, the empty
middle branch, and the optional interior probe and value comparison. -/
theorem run_queryPhase (wide : 1 < 2 ^ bits) (input : Input M)
    {length width arenaCap : Nat}
    (B : RamStaticEulerTables.Banks length width (extra + 1) arenaCap)
    (values : Fin length → Nat) (positive : 0 < width) (nonempty : 0 < length)
    (unit : UnitSteps values) (fitsWord : length ≤ 2 ^ bits)
    (sealed : RamStaticEulerTables.QueryPayload B input values positive nonempty)
    (lo hiPos : Fin length) (ordered : lo.val ≤ hiPos.val) (s : State M) (scratch : 0 < workCap)
    (owner : (reg s 0).val = B.euler.metadata.source + length)
    (leftReg : (reg s 10).val = lo.val) (rightReg : (reg s 11).val = hiPos.val)
    (microBase : (reg s 12).val = B.micro.base) (controlReg : (reg s 13).val = B.euler.control)
    (depthBase : (reg s 14).val = B.euler.metadata.source) :
    ∃ t states work, ∃ p : Fin length, work ≤ 132 ∧
      run (queryPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (queryPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (reg t 0).val = p.val ∧ IsMinimum values lo.val (hiPos.val + 1) p ∧
      (∀ j, j ≠ 0 → t.data[j]? = s.data[j]?) := by
  let P := uniformPartition length width positive nonempty
  let a := P.owner lo
  let b := P.owner hiPos
  obtain ⟨Q, minAt, macroBase, minima, macroPayload⟩ := sealed.macroReady
  have positionBase : B.euler.metadata.positionMinimum = Q.positionBase := by
    rw [B.euler.positions]
    simp only [RamMacroMinimum.Banks.positionBase, RamMacroMinimum.Banks.depthBase,
      RamMacroMinimum.Banks.directoryBase, RamMacroMinimum.Banks.powerBase, macroBase]
  have controlFits : B.euler.control + 3 ≤ inputCap := by
    have before : B.euler.control + 3 ≤ B.euler.macroBank.base := B.euler.controlBefore
    rw [← macroBase] at before
    exact Nat.le_trans before (Nat.le_trans (Nat.le_add_right _ _) Q.fits)
  have control := sealed.macroControl
  have ctrlQ : RamMacroPrepare.Control B.euler.control Q input.words :=
    ⟨by rw [macroBase]; exact control.logBase, control.logCount, control.levels⟩
  obtain ⟨u, endpointWork, l, r, endpointCost, ranEndpoints, left, right, leftMin, rightMin,
    leftCell, rightCell, keepU, dataU⟩ :=
    RamEulerEndpoints.run_endpointsPhase wide input B values positive nonempty unit fitsWord sealed
      lo hiPos ordered s scratch owner leftReg rightReg microBase
  obtain ⟨v, selectWork, selectCost, compare, bestValue, dataV, keepV⟩ :=
    RamEulerSelectMinimum.run_selectPhase input values l r B.euler.metadata.source u
      (by rw [keepU 14 (by decide), depthBase]) left right sealed.depths
  let incumbent := smallerIndex values l r
  have preservedLeft : (v.data[0]?).map Fin.val = some (Q.positionBase + a.val) := by
    rw [dataV, leftCell, positionBase]
  have firstFits : Q.positionBase + a.val + 1 < 2 ^ bits := by
    have fit := Q.cell_fits (⟨0, by omega⟩ : Fin (extra + 1)) a
    change Q.rowsBase + 0 * blockCount length width + a.val < inputCap at fit
    unfold RamMacroMinimum.Banks.rowsBase at fit
    omega
  obtain ⟨w, advance, firstAddress, dataW, keepW⟩ :=
    RamEulerMiddleGuard.run_scratchPhase wide input v (Q.positionBase + a.val) scratch preservedLeft firstFits
  have lastAddress : (reg w 6).val = Q.positionBase + b.val := by
    rw [keepW 6 (by decide) (by decide), keepV 6 (by decide), rightCell, positionBase]
  have firstAddress' : (reg w 7).val = Q.positionBase + (a.val + 1) := by rw [firstAddress, Nat.add_assoc]
  have bestW : (reg w 0).val = incumbent.val := by rw [keepW 0 (by decide) (by decide), bestValue]
  obtain ⟨z, guardWork, p, guardCost, guarded, out, best, frameZ⟩ :
      ∃ z guardWork, ∃ p : Fin length, guardWork ≤ 50 ∧
        run (RamEulerMiddleGuard.guardPhase (hi := hi) (hw := hw) wide).code input guardWork (Phase.initial w)
          = some ⟨z, guardWork⟩ ∧
        (reg z 0).val = p.val ∧ IsMinimum values lo.val (hiPos.val + 1) p ∧ z.data = w.data := by
    by_cases hasMiddle : a.val + 1 < b.val
    · let first : Fin (blockCount length width) := ⟨a.val + 1, by have := b.isLt; omega⟩
      have positiveMiddle : (reg w 7).val < (reg w 6).val := by rw [firstAddress', lastAddress]; omega
      obtain ⟨mState, middleWork, mid, middleCost, ranMiddle, middleMin, outMiddle, dataMid⟩ :=
        RamEulerMiddleQuery.run_middlePhase wide input Q P values minAt minima
          (SparseMinimumTable.build (fun k => values (minAt k)) extra) macroPayload
          B.euler.control B.euler.metadata.source w
          (by rw [keepW 13 (by decide) (by decide), keepV 13 (by decide), keepU 13 (by decide), controlReg])
          controlFits ctrlQ first b hasMiddle firstAddress' lastAddress
          incumbent bestW
          (by rw [keepW 14 (by decide) (by decide), keepV 14 (by decide), keepU 14 (by decide), depthBase])
          sealed.depths
      obtain ⟨z, guard, regs, frame⟩ :=
        RamEulerMiddleGuard.run_nonempty wide input positiveMiddle ranMiddle
      have valueEq : reg z 0 = reg mState 0 := by
        change z.regs[0]'(by rw [z.regs_size]; change 0 < 15; decide) =
          mState.regs[0]'(by rw [mState.regs_size]; change 0 < 15; decide)
        simp only [regs]
      exact ⟨z, middleWork + 2, smallerIndex values incumbent mid, by omega, guard,
        by rw [valueEq, outMiddle], withMiddle positive nonempty hasMiddle leftMin rightMin middleMin,
        frame.trans dataMid⟩
    · have empty : b.val ≤ a.val + 1 := Nat.le_of_not_gt hasMiddle
      have no : (reg w 6).val ≤ (reg w 7).val := by rw [lastAddress, firstAddress']; omega
      obtain ⟨z, guard, keep, frame⟩ := RamEulerMiddleGuard.run_empty wide input w no
      exact ⟨z, 2, incumbent, by decide, guard, by rw [keep 0, bestW],
        withoutMiddle positive nonempty ordered empty leftMin rightMin, frame⟩
  let guard := RamEulerMiddleGuard.guardPhase (hi := hi) (hw := hw) wide
  obtain ⟨e, _, regsE, dataE, ranGuardTail, _, _⟩ :=
    run_linked_pair (RamEulerMiddleGuard.scratchPhase (hi := hi) (hw := hw) wide) guard.code
      (Nat.zero_lt_of_lt guard.haltFits) advance guarded
  let tail := guardTail (hi := hi) (hw := hw) wide
  obtain ⟨f, _, regsF, dataF, ranSelectionTail, _, _⟩ :=
    run_linked_pair (RamEulerSelectMinimum.selectPhase (hi := hi) (hw := hw)) tail.code
      (Nat.zero_lt_of_lt tail.haltFits) compare ranGuardTail
  let suffix := selectionTail (hi := hi) (hw := hw) wide
  obtain ⟨t, states, regsT, dataT, ran, trace, peak⟩ :=
    run_linked_pair (RamEulerEndpoints.endpointsPhase (hi := hi) (hw := hw) wide) suffix.code
      (Nat.zero_lt_of_lt suffix.haltFits) ranEndpoints ranSelectionTail
  have sameRegs := regsT.trans (regsF.trans regsE)
  have resultEq : reg t 0 = reg z 0 := by
    change t.regs[0]'(by rw [t.regs_size]; change 0 < 15; decide) =
      z.regs[0]'(by rw [z.regs_size]; change 0 < 15; decide)
    simp only [sameRegs]
  have sameData := dataT.trans (dataF.trans (dataE.trans (frameZ.trans (dataW.trans dataV))))
  exact ⟨t, states, endpointWork + (selectWork + (5 + guardWork)), p, by omega, ran, trace, peak,
    by rw [resultEq, out], best, fun j hj => by rw [sameData, dataU j hj]⟩

end PaperB.StaticLookup.RamEulerRangeQuery
