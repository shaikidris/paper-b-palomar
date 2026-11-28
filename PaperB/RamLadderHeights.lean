module

public import PaperB.RamLadderSweep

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
open RamForestProgram.Sweep (step_branchLt_true step_branchLt_false)
open WordOps (add_no_wrap)
open Machine (Word)

variable {bits inputCap workCap N : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Initialize each bottom to its vertex and each selected-child cell
    to the root ID (the encoding of an empty choice). -/
def initCode : Program M :=
  #[.branchLt 8 6 1 7, .add 9 3 8, .storeData 9 8, .add 9 4 8, .storeData 9 14,
    .add 8 8 7, .goto 0, .halt]

def initPhase : Phase M :=
  Phase.ofLast (initCode (hi := hi) (hw := hw)) 7 rfl rfl rfl

def Initialized (B : Banks N workCap) (root : Fin N) (done : Nat)
    (data : Array (Word bits)) : Prop :=
  ∀ v : Fin N, v.val < done →
    atCell data (B.bottomBase + v.val) v.val ∧ atCell data (B.childBase + v.val) root.val

private structure AtInit (B : Banks N workCap) (root : Fin N) (done : Nat)
    (s : State M) : Prop where
  pc : s.pc = 0
  bases : BasesAt B s
  count : (reg s 6).val = N
  one : (reg s 7).val = 1
  rootReg : (reg s 14).val = root.val
  cursor : (reg s 8).val = done
  written : Initialized B root done s.data

private theorem initIteration (input : Input M) {B : Banks N workCap} {root v : Fin N}
    {s : State M} (old : AtInit B root v.val s) :
    ∃ t, Steps initCode input 7 s t ∧ AtInit B root (v.val + 1) t ∧
      (∀ r : Fin 15, r ≠ 8 → r ≠ 9 → reg t r = reg s r) ∧
      (∀ a, OutsideRows B a → t.data[a]? = s.data[a]?) := by
  let code := initCode (hi := hi) (hw := hw)
  have len : code.size = 8 := rfl
  have vFit := v.isLt
  have mid := B.bottomBefore
  have stop := B.childFits
  obtain ⟨a, branch, apc, keepA, dataA⟩ := step_branchLt_true
    (input := input) (code := code) (s := s) (by rw [old.pc]; rfl)
    (by rw [old.cursor, old.count]; exact vFit) (by rw [len]; decide)
  have bottomPlace : Placed code 1 (indexedDataWrite 9 3 8 8) := placedTwo rfl rfl
  obtain ⟨b, setBottom, bpc, bottomB, keepB, dataB⟩ := writeToCells input bottomPlace
    apc (by rw [len]; decide) (by decide : (8 : Fin 15) ≠ 9)
    (by rw [keepA 3, old.bases.bottomBase]) (by rw [keepA 8, old.cursor])
    (by rw [keepA 8, old.cursor]) (by omega)
  have childPlace : Placed code 3 (indexedDataWrite 9 4 8 14) := placedTwo rfl rfl
  obtain ⟨c, setChild, cpc, childC, keepC, dataC⟩ := writeToCells input childPlace
    bpc (by rw [len]; decide) (by decide : (14 : Fin 15) ≠ 9)
    (by rw [keepB 4 (by decide : (4 : Fin 15) ≠ 9), keepA 4, old.bases.childBase])
    (by rw [keepB 8 (by decide : (8 : Fin 15) ≠ 9), keepA 8, old.cursor])
    (by rw [keepB 14 (by decide : (14 : Fin 15) ≠ 9), keepA 14, old.rootReg]) (by omega)
  obtain ⟨d, advance, dpc, indexD, keepD, dataD⟩ := step_add_at
    (input := input) (code := code) (s := c) (dst := 8) (lhs := 8) (rhs := 7)
    (by rw [cpc]; rfl) (by rw [cpc, len]; decide)
  let t : State M := {d with pc := 0}
  have goto : step code input d = some (.next t) :=
    step_goto_at (by rw [dpc, cpc]; rfl) (by rw [len]; decide)
  have steps : Steps code input 7 s t :=
    ((Steps.cons branch (.zero a)).append setBottom |>.append setChild).append
      (.cons advance (.cons goto (.zero t)))
  have frame (r : Fin 15) (not8 : r ≠ 8) (not9 : r ≠ 9) : reg t r = reg s r := by
    change reg d r = reg s r
    rw [keepD r not8, keepC r not9, keepB r not9, keepA r]
  have lower (r : Fin 15) (live : r.val < 8) : reg t r = reg s r := by
    apply frame
    · intro eq
      subst r
      exact (by decide : ¬(8 : Nat) < 8) live
    · intro eq
      subst r
      exact (by decide : ¬(9 : Nat) < 8) live
  have dataFrame (j : Nat) (notBottom : j ≠ B.bottomBase + v.val)
      (notChild : j ≠ B.childBase + v.val) : t.data[j]? = s.data[j]? := by
    change d.data[j]? = s.data[j]?
    rw [dataD, dataC _ notChild, dataB _ notBottom, dataA]
  refine ⟨t, steps, ?_, frame, ?_⟩
  · refine ⟨rfl, old.bases.keep lower, ?_, ?_, ?_, ?_, ?_⟩
    · rw [frame 6 (by decide) (by decide), old.count]
    · rw [frame 7 (by decide) (by decide), old.one]
    · rw [frame 14 (by decide) (by decide), old.rootReg]
    · change (reg d 8).val = v.val + 1
      have prev : (reg c 8).val = v.val := by
        rw [keepC 8 (by decide : (8 : Fin 15) ≠ 9), keepB 8 (by decide : (8 : Fin 15) ≠ 9), keepA 8, old.cursor]
      have one : (reg c 7).val = 1 := by
        rw [keepC 7 (by decide : (7 : Fin 15) ≠ 9), keepB 7 (by decide : (7 : Fin 15) ≠ 9), keepA 7, old.one]
      have countFits : N < 2 ^ bits := by rw [← old.count]; exact (reg s 6).isLt
      rw [indexD, add_no_wrap _ _ (by rw [prev, one]; omega), prev, one]
    · intro x before
      by_cases now : x = v
      · subst x
        change atCell d.data (B.bottomBase + v.val) v.val ∧
          atCell d.data (B.childBase + v.val) root.val
        unfold atCell
        rw [dataD, dataC (B.bottomBase + v.val) (by omega)]
        exact ⟨bottomB, childC⟩
      · have strict : x.val < v.val := by
          have different : x.val ≠ v.val := fun eq => now (Fin.ext eq)
          omega
        obtain ⟨bottom, child⟩ := old.written x strict
        unfold atCell
        have ltX := x.isLt
        rw [dataFrame (B.bottomBase + x.val) (by omega) (by omega),
          dataFrame (B.childBase + x.val) (by omega) (by omega)]
        exact ⟨bottom, child⟩
  · intro j keep
    have noB : j ≠ B.bottomBase + v.val := by
      rcases keep.1 with before | after <;> omega
    have noC : j ≠ B.childBase + v.val := by
      rcases keep.2 with before | after <;> omega
    exact dataFrame j noB noC

private theorem initRemaining (input : Input M) {B : Banks N workCap} {root : Fin N}
    (left : Nat) {done : Nat} (count : done + left = N)
    {s : State M} (old : AtInit B root done s) :
    ∃ t, run initCode input (7 * left + 2) s = some ⟨t, 7 * left + 2⟩ ∧
      Initialized B root N t.data ∧
      (∀ r : Fin 15, r ≠ 8 → r ≠ 9 → reg t r = reg s r) ∧
      (∀ a, OutsideRows B a → t.data[a]? = s.data[a]?) := by
  induction left generalizing done s with
  | zero =>
    let code := initCode (hi := hi) (hw := hw)
    have len : code.size = 8 := rfl
    obtain ⟨t, branch, pc, keep, data⟩ := step_branchLt_false
      (input := input) (code := code) (s := s) (by rw [old.pc]; rfl)
      (by rw [old.count, old.cursor]; omega) (by rw [len]; decide)
    have halt : step code input t = some (.halted t) := step_halt_at (by rw [pc]; rfl)
    exact ⟨t, (Steps.cons branch (.zero t)).halts halt, by
      rw [data]
      intro v fit
      exact old.written v (by omega),
      fun r _ _ => keep r, fun j _ => by rw [data]⟩
  | succ k ih =>
    let v : Fin N := ⟨done, by omega⟩
    obtain ⟨a, loop, next, live, frame⟩ := initIteration input (v := v) old
    have left : (v.val + 1) + k = N := by change (done + 1) + k = N; omega
    obtain ⟨t, finish, filled, liveT, frameT⟩ := ih left next
    have whole := loop.thenRun finish
    have cost : 7 + (7 * k + 2) = 7 * (k + 1) + 2 := by omega
    rw [cost] at whole
    exact ⟨t, whole, filled, fun r h8 h9 => (liveT r h8 h9).trans (live r h8 h9),
      fun x h => (frameT x h).trans (frame x h)⟩

/-- Produce both ladder columns directly from the packed tree. The
    initial cursor in register 8 is zero and register 14 holds the root. -/
def heightPhase : Phase M :=
  (initPhase (hi := hi) (hw := hw)).link (sweepPhase (hi := hi) (hw := hw))

theorem run_heightPhase (input : Input M) {B : Banks N workCap} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} {order : Order root parent}
    (tree : ValidDepthTree root parent depth) (s : State M)
    (bases : BasesAt B s) (count : (reg s 6).val = N) (zero : (reg s 5).val = 0)
    (one : (reg s 7).val = 1) (rootWord : (reg s 14).val = root.val)
    (start : (reg s 8).val = 0) (source : TreeAt B root parent depth order s.data) :
    ∃ t work states, work ≤ 27 * N + 4 ∧
      run (heightPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (heightPhase (hi := hi) (hw := hw)).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      RowsAt B root (build order depth) t.data ∧ TreeAt B root parent depth order t.data ∧
      (∀ a, OutsideRows B a → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, r.val < 8 ∨ r = 14 → r ≠ 6 → reg t r = reg s r) := by
  have init : AtInit B root 0 (Phase.initial s) :=
    ⟨rfl, bases.keep (fun _ _ => rfl), count, one, rootWord, start, fun _ absurd => False.elim (Nat.not_lt_zero _ absurd)⟩
  obtain ⟨a, initialized, filled, live, frame⟩ := initRemaining input N (by omega) init
  have preserved (r : Fin 15) (small : r.val < 8) : reg a r = reg s r := by
    apply live
    · intro eq
      subst r
      exact (by decide : ¬(8 : Nat) < 8) small
    · intro eq
      subst r
      exact (by decide : ¬(9 : Nat) < 8) small
  have rows : RowsAt B root (initial N) a.data := {
    bottom := fun x => by simpa only [initial, Vector.getElem_ofFn] using (filled x x.isLt).1
    child := fun x => by simpa only [initial, Vector.getElem_ofFn, encodeChild, Option.getD_none] using (filled x x.isLt).2 }
  have treeAt : TreeAt B root parent depth order a.data := by
    apply TreeAt.keep source
    intro addr before
    have := B.bottomBefore
    apply frame
    exact ⟨Or.inl before, Or.inl (by omega)⟩
  have startSweep : AtCursor B root parent depth order N (initial N) (Phase.initial a) :=
    ⟨rfl, bases.keep preserved, by rw [show reg (Phase.initial a) 5 = reg a 5 by rfl,
      preserved 5 (by decide), zero], by rw [show reg (Phase.initial a) 7 = reg a 7 by rfl,
      preserved 7 (by decide), one], by rw [show reg (Phase.initial a) 6 = reg a 6 by rfl,
      preserved 6 (by decide), count], treeAt, rows⟩
  obtain ⟨b, work, bound, swept, target, treeB, outside, tallKeep⟩ :=
    sweep_remaining input tree N (Nat.le_refl _) startSweep
  let suffix := sweepPhase (hi := hi) (hw := hw)
  obtain ⟨t, states, regsT, data, run, trace, peak⟩ := run_linked_pair
    (initPhase (hi := hi) (hw := hw)) suffix.code
    (Nat.zero_lt_of_lt suffix.haltFits) initialized swept
  refine ⟨t, 7 * N + 2 + work, states, by omega, run, trace, peak, ?_, ?_, ?_, ?_⟩
  · rw [data]
    exact target
  · rw [data]
    exact treeB
  · intro addr stable
    rw [data, outside addr stable]
    exact frame addr stable
  · intro r used cursor
    have linked : reg t r = reg b r := by
      change t.regs[r.val]'(by rw [t.regs_size]; exact r.isLt) =
        b.regs[r.val]'(by rw [b.regs_size]; exact r.isLt)
      simp only [regsT]
    rw [linked, tallKeep r used cursor]
    rcases used with small | last
    · exact preserved r small
    · subst r
      exact live 14 (by decide) (by decide)

end PaperB.StaticLookup.RamLadder
