module

public import PaperB.RamProgram

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamProgram.WorkPrefix

open PaperB.Machine (Word)

variable {bits : Nat} {L : Layout bits} {cap : Nat}

/-- The same instruction set and input, with a smaller accessible work arena. -/
abbrev layout (L : Layout bits) (cap : Nat) (fit : cap ≤ L.workCap) : Layout bits :=
  { L with workCap := cap, workFits := Nat.le_trans fit L.workFits }

def input (i : Input L) (fit : cap ≤ L.workCap) : Input (layout L cap fit) :=
  ⟨i.words, i.size_eq⟩

def restrict (s : State L) (fit : cap ≤ L.workCap) : State (layout L cap fit) :=
  ⟨s.regs, s.data.extract 0 cap, s.pc, s.regs_size,
    by rw [Array.size_extract, s.data_size, Nat.min_eq_left fit, Nat.sub_zero]⟩

def extend {fit : cap ≤ L.workCap} (suffix : Array (Word bits))
    (size : cap + suffix.size = L.workCap) (s : State (layout L cap fit)) : State L :=
  ⟨s.regs, s.data ++ suffix, s.pc, s.regs_size, by rw [Array.size_append, s.data_size]; exact size⟩

theorem suffix_size (s : State L) (fit : cap ≤ L.workCap) :
    cap + (s.data.extract cap s.data.size).size = L.workCap := by
  rw [Array.size_extract, Nat.min_self, s.data_size]
  omega

theorem extend_restrict (s : State L) (fit : cap ≤ L.workCap) :
    extend (s.data.extract cap s.data.size) (suffix_size s fit) (restrict s fit) = s := by
  have mem : s.data.extract 0 cap ++ s.data.extract cap s.data.size = s.data := by
    rw [Array.extract_append_extract, Nat.zero_min, Nat.max_eq_right (s.data_size ▸ fit)]
    exact Array.extract_size
  cases s
  simp only [restrict, extend, State.mk.injEq, true_and, and_true]
  exact mem

private def extendStep {fit : cap ≤ L.workCap} (suffix : Array (Word bits))
    (size : cap + suffix.size = L.workCap) : Transition (layout L cap fit) → Transition L
  | .next s => .next (extend suffix size s)
  | .halted s => .halted (extend suffix size s)

private theorem extend_advance {fit : cap ≤ L.workCap}
    (suffix : Array (Word bits)) (size : cap + suffix.size = L.workCap)
    (C : Program L) (s : State (layout L cap fit)) (pc : Nat) :
    (advance (L := layout L cap fit) C s pc).map (extendStep suffix size) =
      advance C (extend suffix size s) pc := by
  unfold advance
  by_cases h : pc < C.size
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

private theorem step_extend {fit : cap ≤ L.workCap}
    (suffix : Array (Word bits)) (size : cap + suffix.size = L.workCap)
    (C : Program L) (i : Input L) (s : State (layout L cap fit))
    {q : Transition (layout L cap fit)}
    (h : step (L := layout L cap fit) C (input i fit) s = some q) :
    step C i (extend suffix size s) = some (extendStep suffix size q) := by
  have read (r : Fin L.registerCount) : readReg (extend suffix size s) r = readReg s r := rfl
  have put (r : Fin L.registerCount) (w : Word bits) :
      (advance (L := layout L cap fit) C (writeReg s r w) (s.pc + 1)).map
        (extendStep suffix size) =
      advance C (writeReg (extend suffix size s) r w) ((extend suffix size s).pc + 1) :=
    extend_advance suffix size C _ _
  cases op : C[s.pc]? with
  | none => simp only [step, Option.bind_eq_bind, op, Option.bind] at h; contradiction
  | some instr =>
    have wide : C[(extend suffix size s).pc]? = some instr := op
    cases instr <;> (simp only [step, Option.bind_eq_bind, op, Option.bind] at h) <;>
      simp only [step, Option.bind_eq_bind, wide, Option.bind, read]
    case loadInput r a =>
      rw [show (input i fit).words = i.words from rfl] at h
      cases v : i.words[(readReg s a).val]? with
      | none => rw [v] at h; contradiction
      | some w =>
        rw [v] at h
        exact (put r w).symm.trans (congrArg (Option.map (extendStep suffix size)) h)
    case loadData r a =>
      cases v : s.data[(readReg s a).val]? with
      | none => rw [v] at h; contradiction
      | some w =>
        have addr := (Array.getElem?_eq_some_iff.mp v).1
        rw [show (extend suffix size s).data[(readReg s a).val]? = some w by
          change (s.data ++ suffix)[(readReg s a).val]? = some w
          rwa [Array.getElem?_append_left addr]]
        rw [v] at h
        exact (put r w).symm.trans (congrArg (Option.map (extendStep suffix size)) h)
    case storeData a r =>
      by_cases addr : (readReg s a).val < s.data.size
      · have big : (readReg s a).val < (extend suffix size s).data.size := by
          change _ < (s.data ++ suffix).size
          rw [Array.size_append]
          omega
        rw [dite_eq_left addr] at h
        rw [dite_eq_left big]
        have agree : extend suffix size
            {s with data := s.data.set (readReg s a).val (readReg s r) addr,
                    data_size := by rw [Array.size_set, s.data_size]} =
            {extend suffix size s with
             data := (extend suffix size s).data.set (readReg s a).val (readReg s r) big,
             data_size := by rw [Array.size_set, (extend suffix size s).data_size]} := by
          simp only [extend, State.mk.injEq, true_and, and_true]
          exact (Array.set_append_left addr).symm
        rw [← agree]
        exact (extend_advance suffix size C _ _).symm.trans
          (congrArg (Option.map (extendStep suffix size)) h)
      · rw [dite_eq_right addr] at h; contradiction
    case halt =>
      cases h
      rfl
    all_goals first
      | exact (put _ _).symm.trans (congrArg (Option.map (extendStep suffix size)) h)
      | exact (extend_advance suffix size C _ _).symm.trans
          (congrArg (Option.map (extendStep suffix size)) h)

/-- Replay a successful run in a larger arena, at the same instruction count.
The untouched suffix is attached only in the proof model. -/
theorem run_extend {fit : cap ≤ L.workCap}
    (suffix : Array (Word bits)) (size : cap + suffix.size = L.workCap)
    (C : Program L) (i : Input L) {fuel : Nat} {s : State (layout L cap fit)}
    {out : Result (layout L cap fit)}
    (ran : run (L := layout L cap fit) C (input i fit) fuel s = some out) :
    run C i fuel (extend suffix size s) = some ⟨extend suffix size out.finalState, out.executed⟩ := by
  induction fuel generalizing s out with
  | zero => simp only [run] at ran; contradiction
  | succ fuel ih =>
    cases result : step (L := layout L cap fit) C (input i fit) s with
    | none => simp only [run, result] at ran; contradiction
    | some q =>
      have wide := step_extend suffix size C i s result
      cases q with
      | halted t =>
        simp only [run, result, Option.some.injEq] at ran
        subst out
        simp only [run, wide, extendStep]
      | next t =>
        cases endRun : run (L := layout L cap fit) C (input i fit) fuel t with
        | none => simp only [run, result, endRun] at ran; contradiction
        | some r =>
          simp only [run, result, endRun, Option.some.injEq] at ran
          subst out
          simp only [run, wide, extendStep, ih endRun]

end PaperB.RamProgram.WorkPrefix
