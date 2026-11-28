module

public import PaperB.RamEulerMicroQuery

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerEndpoints

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open RamBlockMetadata (blockLast)

variable {bits inputCap workCap extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def headCode : Program M := #[.mov 9 0, .mov 1 10, .halt]

private def headPhase : Phase M :=
  Phase.ofLast (headCode (hi := hi) (hw := hw)) 2 rfl rfl rfl

private theorem run_head (input : Input M) (s : State M) :
    ∃ t, run (headPhase (hi := hi) (hw := hw)).code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      reg t 9 = reg s 0 ∧ reg t 1 = reg s 10 ∧
      (∀ r : Fin 15, r ≠ 1 → r ≠ 9 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := headCode (hi := hi) (hw := hw)
  obtain ⟨a, save, apc, bkp, keepA, dataA⟩ := step_mov_at (input := input)
    (code := code) (s := Phase.initial s) (d := 9) (src := 0) rfl (by change 1 < 3; decide)
  obtain ⟨t, anchor, tpc, left, keepT, dataT⟩ := step_mov_at (input := input)
    (code := code) (s := a) (d := 1) (src := 10) (by rw [apc]; rfl) (by rw [apc]; change 2 < 3; decide)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc, apc]; rfl)
  exact ⟨t, (Steps.cons save (.cons anchor (.zero t))).halts halt, by rw [keepT 9 (by decide), bkp]; rfl,
    by rw [left, keepA 10 (by decide)]; rfl,
    fun r h₁ h₉ => (keepT r h₁).trans (keepA r h₉), dataT.trans dataA⟩

/-- Save the first block's position-cell address in the only scratch
word. Keep its minimum in register 9 and prepare the right anchor. -/
private def betweenCode : Program M :=
  #[.imm 7 0, .storeData 7 6, .mov 7 0, .mov 0 9, .mov 9 7, .mov 1 11, .halt]

private def betweenPhase : Phase M :=
  Phase.ofLast (betweenCode (hi := hi) (hw := hw)) 6 rfl rfl rfl

private theorem run_between (input : Input M) (s : State M) (scratch : 0 < workCap) :
    ∃ t, run (betweenPhase (hi := hi) (hw := hw)).code input 7 (Phase.initial s) = some ⟨t, 7⟩ ∧
      reg t 0 = reg s 9 ∧ reg t 1 = reg s 11 ∧ reg t 9 = reg s 0 ∧
      (t.data[0]?).map Fin.val = some (reg s 6).val ∧
      (∀ r : Fin 15, 10 ≤ r.val → reg t r = reg s r) ∧
      (∀ a, a ≠ 0 → t.data[a]? = s.data[a]?) := by
  let code := betweenCode (hi := hi) (hw := hw)
  obtain ⟨a, init, apc, zero, keepA, dataA⟩ := step_imm_at (input := input)
    (code := code) (s := Phase.initial s) (d := 7) (w := 0) rfl (by change 1 < 7; decide)
  have address : (reg a 7).val = 0 := by rw [zero]; rfl
  obtain ⟨b, store, bpc, write, frame, keepB⟩ := step_storeData_val (input := input)
    (code := code) (s := a) (addrReg := 7) (src := 6)
    (by rw [apc]; rfl) (by rw [apc]; change 2 < 7; decide) (by rw [address]; exact scratch)
  obtain ⟨c, save, cpc, left, keepC, dataC⟩ := step_mov_at (input := input)
    (code := code) (s := b) (d := 7) (src := 0)
    (by rw [bpc, apc]; rfl) (by rw [bpc, apc]; change 3 < 7; decide)
  obtain ⟨d, restore, dpc, owner, keepD, dataD⟩ := step_mov_at (input := input)
    (code := code) (s := c) (d := 0) (src := 9)
    (by rw [cpc, bpc, apc]; rfl) (by rw [cpc, bpc, apc]; change 4 < 7; decide)
  obtain ⟨e, keepLeft, epc, leftE, keepE, dataE⟩ := step_mov_at (input := input)
    (code := code) (s := d) (d := 9) (src := 7)
    (by rw [dpc, cpc, bpc, apc]; rfl) (by rw [dpc, cpc, bpc, apc]; change 5 < 7; decide)
  obtain ⟨t, anchor, tpc, right, keepT, dataT⟩ := step_mov_at (input := input)
    (code := code) (s := e) (d := 1) (src := 11)
    (by rw [epc, dpc, cpc, bpc, apc]; rfl) (by rw [epc, dpc, cpc, bpc, apc]; change 6 < 7; decide)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc, epc, dpc, cpc, bpc, apc]; rfl)
  have path : Steps code input 6 (Phase.initial s) t :=
    .cons init (.cons store (.cons save (.cons restore (.cons keepLeft (.cons anchor (.zero t))))))
  have data : t.data = b.data := dataT.trans (dataE.trans (dataD.trans dataC))
  refine ⟨t, path.halts halt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keepT 0 (by decide), keepE 0 (by decide), owner, keepC 9 (by decide), keepB 9, keepA 9 (by decide)]; rfl
  · rw [right, keepE 11 (by decide), keepD 11 (by decide), keepC 11 (by decide), keepB 11, keepA 11 (by decide)]; rfl
  · rw [keepT 9 (by decide), leftE, keepD 7 (by decide), left, keepB 0, keepA 0 (by decide)]; rfl
  · rw [data, ← address, write, keepA 6 (by decide)]; rfl
  · intro r caller
    have notWritten (d : Fin 15) (bound : d.val < 10) : r ≠ d := by intro same; subst r; omega
    calc
      reg t r = reg e r := keepT r (notWritten 1 (by decide))
      _ = reg d r := keepE r (notWritten 9 (by decide))
      _ = reg c r := keepD r (notWritten 0 (by decide))
      _ = reg b r := keepC r (notWritten 7 (by decide))
      _ = reg a r := keepB r
      _ = reg s r := keepA r (notWritten 7 (by decide))
  · intro a nonzero
    rw [data, frame a (by rwa [address]), dataA]
    rfl

private def rightTail (wide : 1 < 2 ^ bits) : Phase M :=
  (betweenPhase (hi := hi) (hw := hw)).link (RamEulerMicroQuery.queryPhase wide)

private def bothTail (wide : 1 < 2 ^ bits) : Phase M :=
  (RamEulerMicroQuery.queryPhase (hi := hi) (hw := hw) wide).link (rightTail wide)

/-- Run the same bounded endpoint worker at the left and right query
positions. The two minima and block identities both survive. -/
def endpointsPhase (wide : 1 < 2 ^ bits) : Phase M :=
  (headPhase (hi := hi) (hw := hw)).link (bothTail wide)

theorem run_endpointsPhase (wide : 1 < 2 ^ bits) (input : Input M)
    {length width arenaCap : Nat}
    (B : RamStaticEulerTables.Banks length width (extra + 1) arenaCap)
    (values : Fin length → Nat) (positive : 0 < width) (nonempty : 0 < length)
    (unit : UnitSteps values) (fitsWord : length ≤ 2 ^ bits)
    (sealed : RamStaticEulerTables.QueryPayload B input values positive nonempty)
    (lo hiPos : Fin length) (ordered : lo.val ≤ hiPos.val) (s : State M) (scratch : 0 < workCap)
    (owner : (reg s 0).val = B.euler.metadata.source + length)
    (leftReg : (reg s 10).val = lo.val) (rightReg : (reg s 11).val = hiPos.val)
    (microBase : (reg s 12).val = B.micro.base) :
    let P := uniformPartition length width positive nonempty
    let leftBlock := P.owner lo
    let rightBlock := P.owner hiPos
    ∃ t work, ∃ l r : Fin length, work ≤ 70 ∧
      run (endpointsPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t 9).val = l.val ∧ (reg t 0).val = r.val ∧
      IsMinimum values (max lo.val (leftBlock.val * width)) (min hiPos.val (blockLast leftBlock) + 1) l ∧
      IsMinimum values (max lo.val (rightBlock.val * width)) (min hiPos.val (blockLast rightBlock) + 1) r ∧
      (t.data[0]?).map Fin.val = some (B.euler.metadata.positionMinimum + leftBlock.val) ∧
      (reg t 6).val = B.euler.metadata.positionMinimum + rightBlock.val ∧
      (∀ x : Fin 15, 10 ≤ x.val → reg t x = reg s x) ∧
      (∀ a, a ≠ 0 → t.data[a]? = s.data[a]?) := by
  obtain ⟨a, ranHead, holdOwner, anchor, keepA, dataA⟩ := run_head input s
  obtain ⟨b, lwork, left, lcost, ranLeft, leftValue, leftMin, dataB, keepB, lcell⟩ :=
    RamEulerMicroQuery.run_queryPhase wide input B values positive nonempty unit fitsWord sealed
      lo hiPos lo (Nat.le_refl _) ordered a
      (by rw [keepA 0 (by decide) (by decide), owner]) (by rw [anchor, leftReg])
      (by rw [keepA 10 (by decide) (by decide), leftReg]) (by rw [keepA 11 (by decide) (by decide), rightReg])
      (by rw [keepA 12 (by decide) (by decide), microBase])
  obtain ⟨c, saved, ownerC, anchorC, leftC, store, keepC, frameC⟩ := run_between input b scratch
  have callerC (r : Fin 15) (live : 10 ≤ r.val) : reg c r = reg s r :=
    (keepC r live).trans ((keepB r (by omega)).trans (keepA r
      (by intro eq; subst r; change 10 ≤ 1 at live; omega)
      (by intro eq; subst r; change 10 ≤ 9 at live; omega)))
  obtain ⟨d, rwork, right, rcost, ranRight, rightValue, rightMin, dataD, keepD, rcell⟩ :=
    RamEulerMicroQuery.run_queryPhase wide input B values positive nonempty unit fitsWord sealed
      lo hiPos hiPos ordered (Nat.le_refl _) c
      (by rw [ownerC, keepB 9 (by decide), holdOwner, owner]) (by rw [anchorC, keepB 11 (by decide), keepA 11 (by decide) (by decide), rightReg])
      (by rw [callerC 10 (by decide), leftReg]) (by rw [callerC 11 (by decide), rightReg])
      (by rw [callerC 12 (by decide), microBase])
  let probe := RamEulerMicroQuery.queryPhase (hi := hi) (hw := hw) wide
  obtain ⟨v, _, regsV, dataV, ranRightTail, _, _⟩ :=
    run_linked_pair (betweenPhase (hi := hi) (hw := hw)) probe.code
      (Nat.zero_lt_of_lt probe.haltFits) saved ranRight
  let tail := rightTail (hi := hi) (hw := hw) wide
  obtain ⟨w, _, regsW, dataW, ranBoth, _, _⟩ :=
    run_linked_pair probe tail.code (Nat.zero_lt_of_lt tail.haltFits) ranLeft ranRightTail
  let suffix := bothTail (hi := hi) (hw := hw) wide
  obtain ⟨t, _, regsT, dataT, ran, _, _⟩ :=
    run_linked_pair (headPhase (hi := hi) (hw := hw)) suffix.code (Nat.zero_lt_of_lt suffix.haltFits) ranHead ranBoth
  have same := regsT.trans (regsW.trans regsV)
  have regs (r : Fin 15) : reg t r = reg d r := by
    change t.regs[r.val]'(by rw [t.regs_size]; exact r.isLt) =
      d.regs[r.val]'(by rw [d.regs_size]; exact r.isLt)
    simp only [same]
  have data := dataT.trans (dataW.trans (dataV.trans dataD))
  refine ⟨t, 3 + (lwork + (7 + rwork)), left, right, by omega, ran, ?_, ?_, leftMin, rightMin,
    ?_, ?_, ?_, ?_⟩
  · rw [regs 9, keepD 9 (by decide), leftC, leftValue]
  · rw [regs 0, rightValue]
  · rw [data, store, lcell]
  · rw [regs 6, rcell]
  · intro r live
    exact (regs r).trans ((keepD r (by omega)).trans (callerC r live))
  · intro addr other
    rw [data, frameC addr other, dataB, dataA]

end PaperB.StaticLookup.RamEulerEndpoints
