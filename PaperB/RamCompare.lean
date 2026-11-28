module

public import PaperB.RamForestSweepBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamProgram.FixedROM.Compare

variable {bits : Nat} {M : Layout bits}

private def relocated (p : Program M) (entry done : Nat) : List (Instr bits M.registerCount) :=
  p.toList.map fun op => match op with
    | .halt => .goto done
    | other => relocateInstr entry other

private def returnInstr (entry done : Nat) (op : Instr bits M.registerCount) : Instr bits M.registerCount :=
  match op with
  | .halt => .goto done
  | other => relocateInstr entry other

private theorem steps_to_return {prg linked : Program M} {input : Input M}
    {entry exit work : Nat} {s t : State M}
    (ran : run prg input work s = some ⟨t, work⟩)
    (placed : ∀ j op, prg[j]? = some op → linked[entry+j]? = some (returnInstr entry exit op))
    (fits : exit < linked.size) :
    Steps linked input work (relocateStatePC entry s) {t with pc := exit} := by
  apply linked_return_of_run_multi (ret := fun _ => exit) ran
  · intro j op old safe
    have got := placed j op old
    cases op <;> first | exact (safe rfl).elim | exact got
  · intro j old
    exact ⟨placed j .halt old, fits⟩

private theorem relocated_length (p : Program M) (entry done : Nat) :
    (relocated p entry done).length = p.size := by simp [relocated]

private theorem relocated_noHalt (p : Program M) (entry done : Nat) :
    (relocated p entry done).all (@nonHalt bits M) = true := by
  rw [List.all_eq_true]
  intro op mem
  obtain ⟨old, _, eq⟩ := List.mem_map.mp mem
  subst op
  cases old <;> rfl

private def done (yes no : Program M) : Nat := 1 + yes.size + no.size

private def body (x y : Fin M.registerCount) (yes no : Program M) : List (Instr bits M.registerCount) :=
  [.branchLt x y 1 (1+yes.size)] ++
  (relocated yes 1 (done yes no) ++ relocated no (1+yes.size) (done yes no))

private theorem body_noHalt (x y : Fin M.registerCount) (yes no : Program M) :
    (body x y yes no).all (@nonHalt bits M) = true := by
  simp [body, nonHalt, List.all_append, relocated_noHalt]

/-- Execute exactly the selected program, returning to a common halt.
Both branches may contain unused halt instructions in their padding. -/
def branch (x y : Fin M.registerCount) (yes no : Program M) : Phase M :=
  let xs := body x y yes no
  Phase.ofLast (xs ++ [Instr.halt]).toArray xs.length
    (by simp) (by simp) (by simpa [List.take_left] using body_noHalt x y yes no)

private theorem last (x y : Fin M.registerCount) (yes no : Program M) :
    (branch x y yes no).haltPC = done yes no := by
  change (body x y yes no).length = _
  simp [body, done, relocated_length, Nat.add_comm, Nat.add_left_comm]

private theorem placed (x y : Fin M.registerCount) (yes no : Program M) :
    Placed (branch x y yes no).code 0 (body x y yes no) := by
  intro i k entry
  change ((body x y yes no ++ [Instr.halt]).toArray)[0+i]? = some k
  rw [Nat.zero_add, List.getElem?_toArray, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp entry).1)]
  exact entry

private theorem fetch_branch (x y : Fin M.registerCount) (yes no : Program M) :
    (branch x y yes no).code[0]? = some (.branchLt x y 1 (1+yes.size)) := rfl

private theorem fetch_worker (x y : Fin M.registerCount) (yes no : Program M)
    (selected : Bool) (j : Nat) (op : Instr bits M.registerCount)
    (fetch : (if selected then yes else no)[j]? = some op) :
    let entry := if selected then 1 else 1+yes.size
    (branch x y yes no).code[entry+j]? =
      some (returnInstr entry (done yes no) op) := by
  open PaperB.RamForestProgram.Sweep (placed_append_right placed_append_left) in
  have both : Placed (branch x y yes no).code 1
      (relocated yes 1 (done yes no) ++ relocated no (1+yes.size) (done yes no)) :=
    placed_append_right (placed x y yes no)
  cases selected
  · have right := placed_append_right both
    rw [relocated_length] at right
    apply right
    unfold relocated
    rw [List.getElem?_map, Array.getElem?_toList]
    change no[j]? = _ at fetch
    rw [fetch]
    cases op <;> rfl
  · apply placed_append_left both
    unfold relocated
    rw [List.getElem?_map, Array.getElem?_toList]
    change yes[j]? = _ at fetch
    rw [fetch]
    cases op <;> rfl

theorem run_branch (input : Input M) (s : State M) (x y : Fin M.registerCount)
    (yes no : Program M) {cost : Nat} {t : State M}
    (runSelected : run (if (reg s x).val < (reg s y).val then yes else no) input cost (Phase.initial s) =
      some ⟨t, cost⟩) :
    ∃ out, run (branch x y yes no).code input (cost+2) (Phase.initial s) = some ⟨out, cost+2⟩ ∧
      out.regs = t.regs ∧ out.data = t.data := by
  let p := branch x y yes no
  let selected := WordOps.ltb (reg s x) (reg s y)
  let entry := if selected then 1 else 1+yes.size
  have finish : done yes no < p.code.size := by rw [← last x y]; exact p.haltFits
  have fit : entry < p.code.size := by
    unfold entry
    unfold done at finish
    split <;> omega
  let start := Phase.initial s
  have enter : step p.code input start = some (.next (relocateStatePC entry start)) := by
    exact step_branchLt_at (fetch_branch x y yes no) fit
  have selectEq : (if selected then yes else no) =
      (if (reg s x).val < (reg s y).val then yes else no) := by
    by_cases less : (reg s x).val < (reg s y).val
    · have h := (WordOps.ltb_eq_true _ _).mpr less
      simp [selected, h, less]
    · have h : selected = false := Bool.eq_false_iff.mpr (fun e => less ((WordOps.ltb_eq_true _ _).mp e))
      simp [h, less]
  let out : State M := {t with pc := done yes no}
  have ran : run (if selected then yes else no) input cost start = some ⟨t, cost⟩ := by
    rw [selectEq]
    exact runSelected
  have tail : Steps p.code input cost (relocateStatePC entry start) out :=
    steps_to_return ran (fetch_worker x y yes no selected) finish
  have stop : step p.code input out = some (.halted out) :=
    step_halt_at (by change p.code[done yes no]? = _; rw [← last x y]; exact p.haltAt)
  exact ⟨out, (Steps.cons enter tail).halts stop, rfl, rfl⟩

/-- Give an executable with padding halts a single return address. -/
def normalize (p : Program M) : Phase M :=
  let xs := relocated p 0 p.size
  Phase.ofLast (xs ++ [Instr.halt]).toArray xs.length
    (by simp) (by simp) (by simpa [List.take_left] using relocated_noHalt p 0 p.size)

theorem run_normalize (input : Input M) {p : Program M} {s t : State M} {work : Nat}
    (ran : run p input work (Phase.initial s) = some ⟨t, work⟩) :
    ∃ out, run (normalize p).code input (work+1) (Phase.initial s) = some ⟨out, work+1⟩ ∧
      out.regs = t.regs ∧ out.data = t.data := by
  let code := (normalize p).code
  have terminal : (normalize p).haltPC = p.size := relocated_length _ _ _
  have fits : p.size < code.size := by rw [← terminal]; exact (normalize p).haltFits
  have placed (j : Nat) (op : Instr bits M.registerCount) (old : p[j]? = some op) :
      code[0+j]? = some (returnInstr 0 p.size op) := by
    change ((relocated p 0 p.size ++ [Instr.halt]).toArray)[0+j]? = _
    rw [Nat.zero_add, List.getElem?_toArray, List.getElem?_append_left
      (by rw [relocated_length]; exact (Array.getElem?_eq_some_iff.mp old).1)]
    unfold relocated
    rw [List.getElem?_map, Array.getElem?_toList, old]
    cases op <;> rfl
  have steps := steps_to_return ran placed fits
  have start : relocateStatePC 0 (Phase.initial s) = Phase.initial s := rfl
  rw [start] at steps
  have fetch : code[p.size]? = some .halt := by rw [← terminal]; exact (normalize p).haltAt
  exact ⟨_, steps.halts (step_halt_at fetch), rfl, rfl⟩

end PaperB.RamProgram.FixedROM.Compare
