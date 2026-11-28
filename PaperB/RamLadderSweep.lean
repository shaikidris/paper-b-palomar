module

public import PaperB.RamLadderOffer
public import PaperB.RamForestPhaseLink

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamLadder

open LabelledQuotient LadderHeights
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_branchLt_true step_branchLt_false sub_val_exact)
open Machine (Word)

variable {bits inputCap workCap N : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Directly scan the stored inverse preorder in reverse. Register 6 is
    the number of ranks left. Registers 5 and 7 carry zero and one. -/
def sweepCode : Program M :=
  (([.branchLt 5 6 1 20, .sub 6 6 7, .add 8 0 6, .loadData 8 8] : List (Instr bits 15)) ++
    offerBody 4 ++ ([.goto 0, .halt] : List (Instr bits 15))).toArray

def sweepPhase : Phase M :=
  Phase.ofLast (sweepCode (hi := hi) (hw := hw)) 20 rfl rfl
    rfl

private theorem sweepBodyPlaced : Placed (sweepCode (hi := hi) (hw := hw)) 4 (offerBody 4) := by
  intro i op read
  have lt : i < 15 := (List.getElem?_eq_some_iff.mp read).1
  unfold sweepCode
  rw [List.getElem?_toArray, List.getElem?_append_left (show 4 + i < 19 by omega),
    List.getElem?_append_right (show 4 ≤ 4 + i by omega)]
  change (offerBody (bits := bits) 4)[4 + i - 4]? = some op
  rwa [show 4 + i - 4 = i by omega]

/-- A loop invariant over the state at the reverse scan's branch. -/
structure AtCursor (B : Banks N workCap) (root : Fin N) (parent : Fin N → Fin N)
    (depth : Fin N → Nat) (order : Order root parent) (left : Nat)
    (rows : Rows N) (s : State M) : Prop where
  pc : s.pc = 0
  bases : BasesAt B s
  zero : (reg s 5).val = 0
  one : (reg s 7).val = 1
  cursor : (reg s 6).val = left
  source : TreeAt B root parent depth order s.data
  table : RowsAt B root rows s.data

def OutsideRows (B : Banks N workCap) (address : Nat) : Prop :=
  (address < B.bottomBase ∨ B.bottomBase + N ≤ address) ∧
    (address < B.childBase ∨ B.childBase + N ≤ address)

private theorem iteration (input : Input M) {B : Banks N workCap} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} {order : Order root parent}
    (tree : ValidDepthTree root parent depth) (k : Fin N) {s : State M} {rows : Rows N}
    (cursor : AtCursor B root parent depth order (k.val + 1) rows s) :
    ∃ t ticks, ticks ≤ 20 ∧ Steps sweepCode input ticks s t ∧
      AtCursor B root parent depth order k.val (offer root parent depth rows (order.atRank k)) t ∧
      (∀ address, OutsideRows B address → t.data[address]? = s.data[address]?) ∧
      (∀ r : Fin 15, r.val < 8 ∨ r = 14 → r ≠ 6 → reg t r = reg s r) := by
  let code := sweepCode (hi := hi) (hw := hw)
  have size : code.size = 21 := rfl
  obtain ⟨a, choose, apc, keepA, dataA⟩ := step_branchLt_true
    (input := input) (code := code) (s := s)
    (by rw [cursor.pc]; rfl) (by rw [cursor.zero, cursor.cursor]; omega) (by rw [size]; decide)
  obtain ⟨b, decrement, bpc, indexB, keepB, dataB⟩ := step_sub_at
    (input := input) (code := code) (s := a) (dst := 6) (lhs := 6) (rhs := 7)
    (by rw [apc]; rfl) (by rw [apc, size]; decide)
  have index : (reg b 6).val = k.val := by
    have le : (reg a 7).val ≤ (reg a 6).val := by rw [keepA 7, keepA 6, cursor.one, cursor.cursor]; omega
    rw [indexB, sub_val_exact le, keepA 6, keepA 7, cursor.cursor, cursor.one]
    omega
  have loadPlace : Placed code 2 (indexedDataRead 8 0 6) :=
    placedTwo rfl rfl
  have inputFit : B.rankBase + k.val < workCap := by
    have := B.rankBefore
    have := B.bottomBefore
    have := B.childFits
    have := k.isLt
    omega
  have dataBR := dataB.trans dataA
  obtain ⟨c, loadVertex, cpc, vertex, keepC, dataC⟩ := readOfCells input loadPlace
    (by rw [bpc, apc]) (by rw [size]; decide)
    (by rw [keepB 0 (by decide : (0 : Fin 15) ≠ 6), keepA 0, cursor.bases.rankBase]) index inputFit
    (by rw [dataBR]; exact cursor.source.atRank k)
  have keepUnder (r : Fin 15) (live : r.val < 8 ∨ r = 14) (notIndex : r ≠ 6) :
      reg c r = reg s r := by
    have notVertex : r ≠ 8 := by
      intro eq
      subst r
      exact (by decide : ¬((8 : Nat) < 8 ∨ (8 : Fin 15) = 14)) live
    rw [keepC r notVertex, keepB r notIndex, keepA r]
  have basesC : BasesAt B c := {
    rankBase := by rw [keepUnder 0 (by decide) (by decide), cursor.bases.rankBase]
    parentBase := by rw [keepUnder 1 (by decide) (by decide), cursor.bases.parentBase]
    depthBase := by rw [keepUnder 2 (by decide) (by decide), cursor.bases.depthBase]
    bottomBase := by rw [keepUnder 3 (by decide) (by decide), cursor.bases.bottomBase]
    childBase := by rw [keepUnder 4 (by decide) (by decide), cursor.bases.childBase] }
  have sourceC : c.data = s.data := dataC.trans dataBR
  obtain ⟨d, cost, bound, offerSteps, dpc, tableD, keepD, frameD⟩ :=
    run_offer input tree sweepBodyPlaced (by exact cpc) (by rw [size]; decide)
      basesC vertex (by rw [sourceC]; exact cursor.source) (by rw [sourceC]; exact cursor.table)
  let t : State M := { d with pc := 0 }
  have goto : step code input d = some (.next t) :=
    step_goto_at (by rw [dpc]; rfl) (by rw [size]; decide)
  have steps : Steps code input (4 + cost + 1) s t :=
    (((Steps.cons choose (Steps.cons decrement (.zero b))).append loadVertex).append offerSteps).append
      (.cons goto (.zero t))
  let v := order.atRank k
  have upBound := (parent v).isLt
  have bSep := B.bottomBefore
  have sourceD : TreeAt B root parent depth order d.data := by
    apply TreeAt.keep cursor.source
    intro addr lt
    rw [frameD addr (by omega) (by omega), sourceC]
  refine ⟨t, 4 + cost + 1, by omega, steps, ?_, ?_, ?_⟩
  · change AtCursor B root parent depth order k.val (offer root parent depth rows (order.atRank k)) t
    refine ⟨rfl, ?_, ?_, ?_, ?_, sourceD, tableD⟩
    · exact (basesC.keep (fun r h => keepD r (.inl h))).keep (fun _ _ => rfl)
    · change (reg d 5).val = 0
      rw [keepD 5 (by decide), keepUnder 5 (by decide) (by decide), cursor.zero]
    · change (reg d 7).val = 1
      rw [keepD 7 (by decide), keepUnder 7 (by decide) (by decide), cursor.one]
    · change (reg d 6).val = k.val
      rw [keepD 6 (by decide), keepC 6 (by decide : (6 : Fin 15) ≠ 8), index]
  · intro addr h
    change d.data[addr]? = s.data[addr]?
    have noB : addr ≠ B.bottomBase + (parent v).val := by
      rcases h.1 with bound | bound <;> omega
    have noC : addr ≠ B.childBase + (parent v).val := by
      rcases h.2 with bound | bound <;> omega
    rw [frameD addr noB noC, sourceC]

  · intro r live index
    change reg d r = reg s r
    rw [keepD r live, keepUnder r live index]

/-- The actual reverse-rank program refines every residual pure sweep.
    It uses the existing five banks and does not allocate scratch cells. -/
theorem sweep_remaining (input : Input M) {B : Banks N workCap} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} {order : Order root parent}
    (tree : ValidDepthTree root parent depth) (left : Nat) (fit : left ≤ N)
    {s : State M} {rows : Rows N} (cursor : AtCursor B root parent depth order left rows s) :
    ∃ t work, work ≤ 20 * left + 2 ∧ run sweepCode input work s = some ⟨t, work⟩ ∧
      RowsAt B root (sweep order depth left fit rows) t.data ∧
      TreeAt B root parent depth order t.data ∧
      (∀ a, OutsideRows B a → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, r.val < 8 ∨ r = 14 → r ≠ 6 → reg t r = reg s r) := by
  induction left generalizing s rows with
  | zero =>
    let code := sweepCode (hi := hi) (hw := hw)
    have size : code.size = 21 := rfl
    obtain ⟨t, branch, pc, keep, same⟩ := step_branchLt_false
      (input := input) (code := code) (s := s) (by rw [cursor.pc]; rfl)
      (by rw [cursor.zero, cursor.cursor]; exact Nat.le_refl _) (by rw [size]; decide)
    have halt : step code input t = some (.halted t) := step_halt_at (by rw [pc]; rfl)
    refine ⟨t, 2, by decide, (Steps.cons branch (.zero t)).halts halt, ?_, ?_, ?_, fun r _ _ => keep r⟩
    · rw [same, sweep]
      exact cursor.table
    · rw [same]
      exact cursor.source
    · intro a _
      rw [same]
  | succ k ih =>
    let v : Fin N := ⟨k, by omega⟩
    obtain ⟨a, cost, bound, trace, next, frame, preserve⟩ := iteration input tree v cursor
    obtain ⟨t, work, steps, run, output, unchanged, outside, keep⟩ := ih (by omega) next
    refine ⟨t, cost + work, by omega, ?_, ?_, unchanged, ?_, ?_⟩
    · exact trace.thenRun run
    · rw [sweep]
      exact output
    · intro addr keep
      rw [outside addr keep, frame addr keep]
    · intro r alive index
      exact (keep r alive index).trans (preserve r alive index)

end PaperB.StaticLookup.RamLadder
