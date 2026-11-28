module

public import PaperB.RamStaticTreePacked

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEndpointSelect

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_branchLt_true step_branchLt_false step_mov_at)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- One bounded comparison and a move. The selected input may share the
    destination because all branch operands are read before the move. -/
private def code (equality : Bool) (x y dst yes no : Fin 15) : Program M :=
  #[.branchLt x y (if equality then 4 else 2) (if equality then 1 else 4),
    .branchLt y x 4 2, .mov dst yes, .goto 5, .mov dst no, .halt]

def phase (equality : Bool) (x y dst yes no : Fin 15) : Phase M :=
  Phase.ofLast (code equality x y dst yes no) 5 rfl rfl rfl

private theorem finish_pick (input : Input M) (equality : Bool) (x y dst yes no : Fin 15)
    (s : State M) (hit : Bool) (pc : s.pc = if hit then 2 else 4) :
    ∃ t work, work ≤ 3 ∧ run (code equality x y dst yes no) input work s = some ⟨t, work⟩ ∧
      reg t dst = reg s (if hit then yes else no) ∧ t.data = s.data ∧
      (∀ r, r ≠ dst → reg t r = reg s r) := by
  cases hit
  · obtain ⟨a, move, pcA, visible, keep, data⟩ := step_mov_at (input := input)
      (code := code equality x y dst yes no) (s := s) (d := dst) (src := no)
      (by rw [pc]; rfl) (by rw [pc]; change 5 < 6; decide)
    have halt : step (code equality x y dst yes no) input a = some (.halted a) :=
      step_halt_at (by rw [pcA, pc]; rfl)
    exact ⟨a, 2, by decide, (Steps.cons move (.zero a)).halts halt, visible, data, keep⟩
  · obtain ⟨a, move, pcA, visible, keep, data⟩ := step_mov_at (input := input)
      (code := code equality x y dst yes no) (s := s) (d := dst) (src := yes)
      (by rw [pc]; rfl) (by rw [pc]; change 3 < 6; decide)
    let t : State M := {a with pc := 5}
    have jump : step (code equality x y dst yes no) input a = some (.next t) :=
      step_goto_at (by rw [pcA, pc]; rfl) (by change 5 < 6; decide)
    have halt : step (code equality x y dst yes no) input t = some (.halted t) := step_halt_at rfl
    exact ⟨t, 3, by decide, (Steps.cons move (.cons jump (.zero t))).halts halt, visible, data, keep⟩

private theorem run_choose (input : Input M) (s : State M) (equal : Bool) (x y dst yes no : Fin 15)
    (hit : Bool) (walk : ∃ a ticks, ticks ≤ 2 ∧
      Steps (code equal x y dst yes no) input ticks (Phase.initial s) a ∧
      a.pc = (if hit then 2 else 4) ∧ (∀ r, reg a r = reg s r) ∧ a.data = s.data) :
    ∃ t work, work ≤ 5 ∧ run (phase equal x y dst yes no).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      reg t dst = reg s (if hit then yes else no) ∧ t.data = s.data ∧
      (∀ r, r ≠ dst → reg t r = reg s r) := by
  obtain ⟨a, ticks, bound, path, pc, regs, mem⟩ := walk
  obtain ⟨t, work, cost, ran, value, same, frame⟩ := finish_pick input equal x y dst yes no a hit pc
  exact ⟨t, ticks + work, by omega, path.thenRun ran, value.trans (regs _), same.trans mem,
    fun r other => (frame r other).trans (regs r)⟩

theorem run_equal (input : Input M) (s : State M) (x y dst yes no : Fin 15) :
    ∃ t work, work ≤ 5 ∧ run (phase true x y dst yes no).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      reg t dst = reg s (if (reg s x).val = (reg s y).val then yes else no) ∧ t.data = s.data ∧
      (∀ r, r ≠ dst → reg t r = reg s r) := by
  have asBool : (if (reg s x).val = (reg s y).val then yes else no) =
      (if decide ((reg s x).val = (reg s y).val) then yes else no) := by simp
  rw [asBool]
  apply run_choose input s true x y dst yes no (decide ((reg s x).val = (reg s y).val))
  let rom := code (hi := hi) (hw := hw) true x y dst yes no
  by_cases lt : (reg s x).val < (reg s y).val
  · obtain ⟨a, took, pc, keep, unchanged⟩ := step_branchLt_true (input := input) (code := rom)
      (s := Phase.initial s) (x := x) (y := y) (yesPC := 4) (noPC := 1) rfl lt (by change 4 < 6; decide)
    exact ⟨a, 1, by decide, .cons took (.zero a), by rw [pc, decide_eq_false (by omega)]; rfl, keep, unchanged⟩
  · obtain ⟨a, took, pc, keep, unchanged⟩ := step_branchLt_false (input := input) (code := rom)
      (s := Phase.initial s) (x := x) (y := y) (yesPC := 4) (noPC := 1) rfl (by change (reg s y).val ≤ (reg s x).val; omega) (by change 1 < 6; decide)
    by_cases gt : (reg s y).val < (reg s x).val
    · obtain ⟨b, back, pos, regs, mem⟩ := step_branchLt_true (input := input) (code := rom)
        (x := y) (y := x) (yesPC := 4) (noPC := 2) (by rw [pc]; rfl) (by rw [keep, keep]; exact gt) (by change 4 < 6; decide)
      exact ⟨b, 2, by decide, .cons took (.cons back (.zero b)), by rw [pos, decide_eq_false (by omega)]; rfl,
        fun r => (regs r).trans (keep r), mem.trans unchanged⟩
    · obtain ⟨b, back, pos, regs, mem⟩ := step_branchLt_false (input := input) (code := rom)
        (x := y) (y := x) (yesPC := 4) (noPC := 2) (by rw [pc]; rfl) (by rw [keep, keep]; change (reg s x).val ≤ (reg s y).val; omega) (by change 2 < 6; decide)
      exact ⟨b, 2, by decide, .cons took (.cons back (.zero b)), by rw [pos, decide_eq_true (by omega)]; rfl,
        fun r => (regs r).trans (keep r), mem.trans unchanged⟩

theorem run_less (input : Input M) (s : State M) (x y dst yes no : Fin 15) :
    ∃ t work, work ≤ 5 ∧ run (phase false x y dst yes no).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      reg t dst = reg s (if (reg s x).val < (reg s y).val then yes else no) ∧ t.data = s.data ∧
      (∀ r, r ≠ dst → reg t r = reg s r) := by
  have asBool : (if (reg s x).val < (reg s y).val then yes else no) =
      (if decide ((reg s x).val < (reg s y).val) then yes else no) := by simp
  rw [asBool]
  apply run_choose input s false x y dst yes no (decide ((reg s x).val < (reg s y).val))
  let rom := code (hi := hi) (hw := hw) false x y dst yes no
  by_cases lt : (reg s x).val < (reg s y).val
  · obtain ⟨a, took, pc, keep, same⟩ := step_branchLt_true (input := input) (code := rom)
      (s := Phase.initial s) (x := x) (y := y) (yesPC := 2) (noPC := 4) rfl lt (by change 2 < 6; decide)
    exact ⟨a, 1, by decide, .cons took (.zero a), by rw [pc, decide_eq_true lt]; rfl, keep, same⟩
  · obtain ⟨a, took, pc, keep, same⟩ := step_branchLt_false (input := input) (code := rom)
      (s := Phase.initial s) (x := x) (y := y) (yesPC := 2) (noPC := 4) rfl (by change (reg s y).val ≤ (reg s x).val; omega) (by change 4 < 6; decide)
    exact ⟨a, 1, by decide, .cons took (.zero a), by rw [pc, decide_eq_false lt]; rfl, keep, same⟩

structure Pick where
  equality : Bool
  left : Fin 15
  right : Fin 15
  dest : Fin 15
  yes : Fin 15
  no : Fin 15

def Pick.phase (p : Pick) : Phase M := RamEndpointSelect.phase p.equality p.left p.right p.dest p.yes p.no

def Pick.eval (regs : Fin 15 → Nat) (p : Pick) : Fin 15 → Nat :=
  fun r => if r = p.dest then regs (if (if p.equality then regs p.left = regs p.right
    else regs p.left < regs p.right) then p.yes else p.no) else regs r

/-- Refine a fixed sequence of selections. Each selection may read the
    register it replaces. The sequence leaves the whole arena untouched. -/
theorem run_picks (input : Input M) (s : State M) (picks : List Pick) :
    ∃ t work, work ≤ 5 * picks.length + 1 ∧
      PhasesRun input (picks.map (Pick.phase (hi := hi) (hw := hw))) s t work ∧
      (∀ r, (reg t r).val = (picks.foldl Pick.eval (fun r => (reg s r).val)) r) ∧ t.data = s.data := by
  induction picks generalizing s with
  | nil => exact ⟨Phase.initial s, 1, by decide, .nil, fun _ => rfl, rfl⟩
  | cons p rest ih =>
    have next : ∃ a cost, cost ≤ 5 ∧ run p.phase.code input cost (Phase.initial s) = some ⟨a, cost⟩ ∧
        (∀ r, (reg a r).val = Pick.eval (fun r => (reg s r).val) p r) ∧ a.data = s.data := by
      cases p with
      | mk eq l r d y n =>
        cases eq
        · obtain ⟨a, w, bound, runA, selected, data, frame⟩ := run_less input s l r d y n
          refine ⟨a, w, bound, runA, ?_, data⟩
          intro j
          by_cases same : j = d
          · subst j; simpa only [Pick.eval, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte] using congrArg Fin.val selected
          · simp only [Pick.eval, same, ite_false, frame j same]
        · obtain ⟨a, w, bound, runA, selected, data, frame⟩ := run_equal input s l r d y n
          refine ⟨a, w, bound, runA, ?_, data⟩
          intro j
          by_cases same : j = d
          · subst j; simpa only [Pick.eval, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte] using congrArg Fin.val selected
          · simp only [Pick.eval, same, ite_false, frame j same]
    obtain ⟨a, early, ca, ra, regs, dataA⟩ := next
    obtain ⟨t, later, cb, rb, res, dataB⟩ := ih a
    have eq : (fun r : Fin 15 => (reg a r).val) = Pick.eval (fun r => (reg s r).val) p := funext regs
    refine ⟨t, early + later, by simp only [List.length_cons]; omega, .cons ra rb, ?_, dataB.trans dataA⟩
    intro r
    simpa only [List.foldl_cons, eq] using res r

end PaperB.StaticLookup.RamEndpointSelect
