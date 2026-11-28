module

public import PaperB.RamForestPhaseLink

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamProgram.FixedROM

variable {bits : Nat} {L : Layout bits}
open WordOps (add sub band ltb)

private theorem advance_larger {old new : Program L} {s t : State L} {pc : Nat}
    (larger : old.size ≤ new.size)
    (next : advance old s pc = some (.next t)) :
    advance new s pc = some (.next t) := by
  unfold advance at *
  split at next
  · rename_i valid
    rw [ite_eq_left (Nat.lt_of_lt_of_le valid larger)]
    exact next
  · cases next

private theorem step_larger {old new : Program L} {input : Input L} {s t : State L}
    (larger : old.size ≤ new.size)
    (fetch : ∀ op, old[s.pc]? = some op → op ≠ .halt → new[s.pc]? = some op)
    (next : step old input s = some (.next t)) :
    step new input s = some (.next t) := by
  have load (dst : Fin L.registerCount) (read : Option (Machine.Word bits))
      (valid : read.bind (fun v => advance old (writeReg s dst v) (s.pc+1)) = some (.next t)) :
      read.bind (fun v => advance new (writeReg s dst v) (s.pc+1)) = some (.next t) := by
    cases read with
    | none => cases valid
    | some v => exact advance_larger larger valid
  cases h : old[s.pc]? with
  | none => simp [step, h] at next
  | some op =>
    have real : op ≠ .halt := by
      intro eq
      subst op
      simp [step, h] at next
    have target := fetch op h real
    unfold step at next ⊢
    rw [h] at next
    rw [target]
    cases op with
    | loadInput dst addr => exact load dst _ next
    | loadData dst addr => exact load dst _ next
    | storeData addr src =>
      let i := (readReg s addr).val
      let updated (room : i < s.data.size) : State L :=
        { s with data := s.data.set i (readReg s src) room, data_size := by simp only [Array.size_set, s.data_size] }
      change (if room : i < s.data.size then advance old (updated room) (s.pc+1) else none) =
        some (.next t) at next
      change (if room : i < s.data.size then advance new (updated room) (s.pc+1) else none) =
        some (.next t)
      by_cases room : i < s.data.size
      · rw [dite_eq_left room] at next ⊢
        exact advance_larger larger next
      · rw [dite_eq_right room] at next
        cases next
    | halt => exact False.elim (real rfl)
    | _ => exact advance_larger larger next

private theorem steps_join_prefix {left right : Program L} {input : Input L} {s t : State L}
    {work exit : Nat} (inside : exit < left.size) (stops : left[exit]? = some .halt)
    (ran : Steps left input work s t) :
    Steps (join left right exit inside) input work s t := by
  induction ran with
  | zero => exact .zero _
  | @cons n a b c entry rest ih =>
    apply Steps.cons ?_ ih
    apply step_larger (old := left) ?_ ?_ entry
    · unfold join
      rw [Array.size_append, Array.size_set, Array.size_map]
      omega
    · intro op f safe
      have other : a.pc ≠ exit := by
        intro eq
        rw [eq, stops] at f
        exact safe (Option.some.inj f.symm)
      exact fetch_left left right inside other f

/-- Link at the exit actually reached by the first execution. Other
halt instructions are allowed in padding that the trace never visits. -/
theorem run_join_at {left right : Program L} {input : Input L}
    {exit a b : Nat} (inside : exit < left.size) (stops : left[exit]? = some .halt)
    (nonempty : 0 < right.size) {start middle finish : State L}
    (first : run left input a (Phase.initial start) = some ⟨middle, a⟩)
    (atExit : middle.pc = exit)
    (second : run right input b (Phase.initial middle) = some ⟨finish, b⟩) :
    let code := join left right exit inside
    ∃ out states, out.pc = left.size+finish.pc ∧ out.regs = finish.regs ∧ out.data = finish.data ∧
      run code input (a+b) (Phase.initial start) = some ⟨out, a+b⟩ ∧
      SuccessfulTrace code input (Phase.initial start) states ⟨out, a+b⟩ ∧
      tracePeakWords input states = footprint L := by
  intro code
  obtain ⟨k, last, route, halt, cost⟩ := run_has_steps_then_halt first
  obtain ⟨_, sameLast⟩ := halted_fetch_and_state halt
  change middle = last at sameLast
  subst last
  have before := steps_join_prefix (right := right) inside stops route
  let mid : State L := {middle with pc := left.size}
  have jmp : step code input middle = some (.next mid) := by
    apply step_goto_at
    · rw [atExit]
      exact (fetch_halt left right inside).1
    · exact (fetch_halt left right inside).2 nonempty
  have pre : Steps code input a (Phase.initial start) mid := by
    change a = k+1 at cost
    rw [cost]
    exact before.append (.cons jmp (.zero mid))
  obtain ⟨q, fin, rest, done, fCost⟩ := run_has_steps_then_halt second
  have place : RelocatedSlice right code left.size := relocated_right left right inside
  have after := rest.relocate place
  have entry : relocateStatePC left.size (Phase.initial middle) = mid := by
    simp only [relocateStatePC, Phase.initial, Nat.add_zero, mid]
  rw [entry] at after
  obtain ⟨fetch, eq⟩ := halted_fetch_and_state done
  change finish = fin at eq
  subst fin
  have stop : step code input (relocateStatePC left.size finish) =
      some (.halted (relocateStatePC left.size finish)) :=
    step_halt_at (place finish.pc .halt fetch)
  have ran := (pre.append after).halts stop
  change b = q+1 at fCost
  rw [Nat.add_assoc, ← fCost] at ran
  obtain ⟨trace, cert⟩ := run_has_successfulTrace ran
  exact ⟨relocateStatePC left.size finish, trace, rfl, rfl, rfl, ran, cert, cert.peak_eq⟩

end PaperB.RamProgram.FixedROM
