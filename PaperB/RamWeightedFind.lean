module

public import PaperB.WeightedUnionForest
public import PaperB.RamForestSweepBase
public import PaperB.RamForestPhaseLink
public import PaperB.RamLadderOffer

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Reconstruction.UnionForest

open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open PaperB.RamForestProgram.Sweep (step_add15_at step_loadData_at' step_mov_at
  step_branchLt_true step_branchLt_false)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Register 7 holds the vertex and then its representative. Register 11
holds the parent-column address. Register 13 is the only scratch word. -/
private def findCode : Program M :=
  #[.add 13 11 7, .loadData 13 13, .branchLt 7 13 4 3,
    .branchLt 13 7 4 6, .mov 7 13, .goto 0, .halt]

def findPhase : Phase M := Phase.ofLast findCode 6 rfl rfl rfl

def ParentWords {n : Nat} (F : Forest n) (base : Nat) (mem : Array (Word bits)) : Prop :=
  ∀ x : Fin n, atCell mem (base + x.val) (F.parent x).val

private theorem read_parent (input : Input M) {n base : Nat} {F : Forest n} {s : State M}
    (pc : s.pc = 0) (x : Fin n) (cursor : (reg s 7).val = x.val)
    (addr : (reg s 11).val = base) (cap : base + n ≤ workCap)
    (cells : ParentWords F base s.data) :
    ∃ t, Steps (findCode (hi := hi) (hw := hw)) input 2 s t ∧ t.pc = 2 ∧
      (reg t 13).val = (F.parent x).val ∧
      (∀ j, j ≠ 13 → reg t j = reg s j) ∧ t.data = s.data := by
  have fit : base + x.val < workCap := by have := x.isLt; omega
  obtain ⟨a, ranA, pcA, value, keep, dataA⟩ :=
    step_add15_at (code := findCode) (input := input) (s := s)
      (d := 13) (lhs := 11) (rhs := 7) (by rw [pc]; rfl) (by rw [pc]; simp [findCode])
  have cellAddr : (reg a 13).val = base + x.val := by
    rw [value, PaperB.WordOps.add_no_wrap _ _ (by rw [addr, cursor]; omega), addr, cursor]
  obtain ⟨w, cell, val⟩ := Option.map_eq_some_iff.mp (cells x)
  obtain ⟨t, ranB, pos, raw, keepB, dataB⟩ :=
    step_loadData_at' (code := findCode) (input := input) (s := a)
      (d := 13) (addr := 13) (w := w) (by rw [pcA, pc]; rfl)
      (by rw [pcA, pc]; simp [findCode]) (by rwa [cellAddr])
      (by rw [cellAddr, dataA]; exact cell)
  exact ⟨t, .cons ranA (.cons ranB (.zero _)), by omega,
    (congrArg Fin.val raw).trans val, fun j h => (keepB j h).trans (keep j h), dataB.trans dataA⟩

private theorem return_to_head (input : Input M) {s : State M} (pc : s.pc = 4) :
    ∃ t, Steps (findCode (hi := hi) (hw := hw)) input 2 s t ∧
      t.pc = 0 ∧ reg t 7 = reg s 13 ∧ (∀ j, j ≠ 7 → reg t j = reg s j) ∧
      t.data = s.data := by
  obtain ⟨a, moved, next, val, keep, data⟩ :=
    step_mov_at (code := findCode) (input := input) (s := s) (d := 7) (src := 13)
      (by rw [pc]; rfl) (by rw [pc]; simp [findCode])
  let t : State M := {a with pc := 0}
  have back : step findCode input a = some (.next t) :=
    step_goto_at (by rw [next, pc]; rfl) (by simp [findCode])
  exact ⟨t, .cons moved (.cons back (.zero _)), rfl, val, keep, data⟩

private theorem continue_find (input : Input M) {s : State M}
    (pc : s.pc = 2) (neq : (reg s 7).val ≠ (reg s 13).val) :
    ∃ t steps, steps ≤ 4 ∧
      Steps (findCode (hi := hi) (hw := hw)) input steps s t ∧ t.pc = 0 ∧
      reg t 7 = reg s 13 ∧ (∀ j, j ≠ 7 → reg t j = reg s j) ∧ t.data = s.data := by
  by_cases lt : (reg s 7).val < (reg s 13).val
  · obtain ⟨a, branch, atFour, kept, mem⟩ :=
      step_branchLt_true (input := input) (code := findCode) (s := s)
        (x := 7) (y := 13) (yesPC := 4) (noPC := 3) (by rw [pc]; rfl) lt (by simp [findCode])
    obtain ⟨t, ran, rt, val, same, data⟩ := return_to_head input atFour
    exact ⟨t, 3, by decide, .cons branch ran, rt, val.trans (kept 13),
      fun j ne => (same j ne).trans (kept j), data.trans mem⟩
  · obtain ⟨a, branch, atThree, kept, mem⟩ :=
      step_branchLt_false (input := input) (code := findCode) (s := s)
        (x := 7) (y := 13) (yesPC := 4) (noPC := 3) (by rw [pc]; rfl) (by omega) (by simp [findCode])
    obtain ⟨b, again, atFour, keptB, memB⟩ :=
      step_branchLt_true (input := input) (code := findCode) (s := a)
        (x := 13) (y := 7) (yesPC := 4) (noPC := 6) (by rw [atThree]; rfl)
        (by rw [kept, kept]; omega) (by simp [findCode])
    obtain ⟨t, ran, rt, val, same, data⟩ := return_to_head input atFour
    exact ⟨t, 4, by decide, .cons branch (.cons again ran), rt, (val.trans (keptB 13)).trans (kept 13),
      fun j ne => (same j ne).trans ((keptB j).trans (kept j)), (data.trans memB).trans mem⟩

private theorem finish_find (input : Input M) {s : State M}
    (pc : s.pc = 2) (eq : (reg s 7).val = (reg s 13).val) :
    ∃ t, run (findCode (hi := hi) (hw := hw)) input 3 s = some ⟨t, 3⟩ ∧
      (∀ j, reg t j = reg s j) ∧ t.data = s.data := by
  obtain ⟨a, first, atThree, kept, mem⟩ :=
    step_branchLt_false (input := input) (code := findCode) (s := s)
      (x := 7) (y := 13) (yesPC := 4) (noPC := 3) (by rw [pc]; rfl) (by omega) (by simp [findCode])
  obtain ⟨t, second, atSix, keptT, memT⟩ :=
    step_branchLt_false (input := input) (code := findCode) (s := a)
      (x := 13) (y := 7) (yesPC := 4) (noPC := 6) (by rw [atThree]; rfl)
      (by rw [kept, kept]; omega) (by simp [findCode])
  have halt : step findCode input t = some (.halted t) :=
    step_halt_at (by rw [atSix]; rfl)
  exact ⟨t, (Steps.cons first (.cons second (.zero t))).halts halt,
    fun j => (keptT j).trans (kept j), memT.trans mem⟩

private theorem run_walk (input : Input M) {n base : Nat} {F : Forest n}
    {x r : Fin n} {reads : Nat} (walk : Walk F x r reads) {s : State M}
    (pc : s.pc = 0) (cursor : (reg s 7).val = x.val)
    (addr : (reg s 11).val = base) (cap : base + n ≤ workCap)
    (cells : ParentWords F base s.data) :
    ∃ t work, work ≤ 6 * reads ∧
      run (findCode (hi := hi) (hw := hw)) input work s = some ⟨t, work⟩ ∧
      (reg t 7).val = r.val ∧ (∀ j, j ≠ 7 → j ≠ 13 → reg t j = reg s j) ∧ t.data = s.data := by
  induction walk generalizing s with
  | @stop x atRoot =>
    obtain ⟨a, load, atTwo, found, kept, mem⟩ := read_parent input pc x cursor addr cap cells
    obtain ⟨t, ran, same, data⟩ := finish_find input atTwo
      (by rw [kept 7 (by change (7 : Fin 15) ≠ 13; decide), cursor, found, atRoot])
    refine ⟨t, 5, by decide, load.thenRun ran, ?_, ?_, data.trans mem⟩
    · rwa [same, kept 7 (by change (7 : Fin 15) ≠ 13; decide)]
    · intro j n7 n13
      exact (same j).trans (kept j n13)
  | @step x r reads linked tail ih =>
    obtain ⟨a, load, atTwo, found, kept, mem⟩ := read_parent input pc x cursor addr cap cells
    have different : (reg a 7).val ≠ (reg a 13).val := by
      rw [kept 7 (by change (7 : Fin 15) ≠ 13; decide), cursor, found]
      exact fun eq => linked (Fin.ext eq.symm)
    obtain ⟨b, wb, costB, next, atZero, cur, frame, data⟩ :=
      continue_find input atTwo different
    obtain ⟨t, wc, costC, ran, rep, frameT, dataT⟩ := ih atZero
      (by rw [cur]; exact found)
      (by rw [frame 11 (by change (11 : Fin 15) ≠ 7; decide), kept 11 (by change (11 : Fin 15) ≠ 13; decide)]; exact addr)
      (by rw [data, mem]; exact cells)
    exact ⟨t, 2 + wb + wc, by omega, (load.append next).thenRun ran, rep,
      fun j n7 n13 => (frameT j n7 n13).trans ((frame j n7).trans (kept j n13)),
      (dataT.trans data).trans mem⟩

/-- The actual RAM find returns the proved representative in logarithmic
work and leaves the arena and all unrelated registers unchanged. -/
theorem run_find (input : Input M) (s : State M) {n base : Nat} {F : Forest n}
    (ok : F.Valid) (x : Fin n) (cursor : (reg s 7).val = x.val)
    (addr : (reg s 11).val = base) (cap : base + n ≤ workCap)
    (cells : ParentWords F base s.data) :
    ∃ t work states, work ≤ 6 * (n.log2 + 1) ∧
      run (findPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (findPhase (hi := hi) (hw := hw)).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (reg t 7).val = (F.find x).1.val ∧
      (∀ j, j ≠ 7 → j ≠ 13 → reg t j = reg s j) ∧ t.data = s.data := by
  obtain ⟨t, work, cost, ran, out, frame, mem⟩ := run_walk input
    (F.find_walk ok x) (s := Phase.initial s) rfl cursor addr cap cells
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  have bound := F.find_reads_le ok x
  exact ⟨t, work, states, by omega, ran, trace, trace.peak_eq, out, frame, mem⟩

end PaperB.StaticLookup.Reconstruction.UnionForest
