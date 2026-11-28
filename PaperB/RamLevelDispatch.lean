module

public import PaperB.RamForestSweepBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamLevelDispatch

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (mkPhase placed_of_phase_body placed_append_right placed_append_left
    relocatedSubroutine relocatedSubroutine_nonHalt mapHaltToGoto linked_return_of_halt_map
    step_imm_at step_branchLt_true step_branchLt_false)
open Machine (Word)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def donePC (hit miss : Phase M) : Nat := 2 + hit.code.size + miss.code.size

private def entryCode (hit : Phase M) : List (Instr bits 15) :=
  [.imm 8 0, .branchLt 8 0 2 (2 + hit.code.size)]

private def hitCode (hit miss : Phase M) : List (Instr bits 15) :=
  relocatedSubroutine hit.code 2 (donePC hit miss)

private def missCode (hit miss : Phase M) : List (Instr bits 15) :=
  relocatedSubroutine miss.code (2 + hit.code.size) (donePC hit miss)

private def body (hit miss : Phase M) : List (Instr bits 15) :=
  entryCode hit ++ (hitCode hit miss ++ missCode hit miss)

private theorem nonhalt_body (hit miss : Phase M) : (body hit miss).all (@nonHalt bits M) = true := by
  unfold body
  rw [List.all_append, List.all_append]
  have yes : (hitCode hit miss).all (@nonHalt bits M) = true := relocatedSubroutine_nonHalt _ _ _
  have no : (missCode hit miss).all (@nonHalt bits M) = true := relocatedSubroutine_nonHalt _ _ _
  rw [yes, no]
  rfl

/-- Run one of two already verified phases. Local branch targets are
    relocated and both halts lead to the same final halt. -/
def phase (hit miss : Phase M) : Phase M := mkPhase (body hit miss) (nonhalt_body hit miss)

private theorem phase_halt (hit miss : Phase M) : (phase hit miss).haltPC = donePC hit miss := by
  change (body hit miss).length = _
  simp only [body, List.length_append, hitCode, missCode, relocatedSubroutine, List.length_map,
    Array.length_toList, entryCode, List.length_cons, List.length_nil, donePC]
  omega

private theorem fetch0 (hit miss : Phase M) : (phase hit miss).code[0]? = some (.imm 8 0) := rfl

private theorem fetch1 (hit miss : Phase M) :
    (phase hit miss).code[1]? = some (.branchLt 8 0 2 (2 + hit.code.size)) := rfl

private theorem fetch_hit (hit miss : Phase M) (i : Nat) (op : Instr bits 15)
    (old : hit.code[i]? = some op) :
    (phase hit miss).code[2 + i]? = some (mapHaltToGoto 2 (donePC hit miss) op) := by
  have placed := placed_of_phase_body (body hit miss) (nonhalt_body hit miss)
  have allAfter := placed_append_right placed
  change Placed (phase hit miss).code 2 (hitCode hit miss ++ missCode hit miss) at allAfter
  apply placed_append_left allAfter i
  unfold hitCode relocatedSubroutine
  rw [List.getElem?_map, Array.getElem?_toList, old]
  rfl

private theorem fetch_miss (hit miss : Phase M) (i : Nat) (op : Instr bits 15)
    (old : miss.code[i]? = some op) :
    (phase hit miss).code[(2 + hit.code.size) + i]? =
      some (mapHaltToGoto (2 + hit.code.size) (donePC hit miss) op) := by
  have placed := placed_of_phase_body (body hit miss) (nonhalt_body hit miss)
  have allAfter := placed_append_right placed
  change Placed (phase hit miss).code 2 (hitCode hit miss ++ missCode hit miss) at allAfter
  have here := placed_append_right allAfter
  have len : (hitCode hit miss).length = hit.code.size := by
    simp only [hitCode, relocatedSubroutine, List.length_map, Array.length_toList]
  rw [len] at here
  apply here i
  unfold missCode relocatedSubroutine
  rw [List.getElem?_map, Array.getElem?_toList, old]
  rfl

/-- The selection depends only on register 0. Register 8 is the single
    scratch register before the selected code runs. -/
theorem run_selected (input : Input M) (s : State M) (hit miss : Phase M)
    (budget : Nat) (Post : Array (Word bits) → Array (Word bits) → Prop)
    (ifHit : 0 < (reg s 0).val → ∀ u : State M,
      (∀ r : Fin 15, r ≠ 8 → reg u r = reg s r) → u.data = s.data →
      ∃ t work, work ≤ budget ∧ run hit.code input work (Phase.initial u) = some ⟨t, work⟩ ∧
        Post t.regs t.data)
    (ifMiss : (reg s 0).val = 0 → ∀ u : State M,
      (∀ r : Fin 15, r ≠ 8 → reg u r = reg s r) → u.data = s.data →
      ∃ t work, work ≤ budget ∧ run miss.code input work (Phase.initial u) = some ⟨t, work⟩ ∧
        Post t.regs t.data) :
    ∃ t work, work ≤ budget + 3 ∧
      run (phase hit miss).code input work (Phase.initial s) = some ⟨t, work⟩ ∧ Post t.regs t.data := by
  let code := (phase hit miss).code
  have finish : donePC hit miss < code.size :=
    (phase_halt hit miss) ▸ (phase hit miss).haltFits
  have haltAt : ∀ t : State M, t.pc = donePC hit miss → step code input t = some (.halted t) := by
    intro t atEnd
    apply step_halt_at
    rw [atEnd, ← phase_halt]
    exact (phase hit miss).haltAt
  obtain ⟨a, zeroInstr, apc, zero, keepA, dataA⟩ := step_imm_at (input := input)
    (s := Phase.initial s) (code := code) (d := 8) (w := 0) (fetch0 hit miss)
    (by change 1 < code.size; unfold donePC at finish; omega)
  change a.pc = 1 at apc
  have aZero : (reg a 8).val = 0 := by rw [zero]; rfl
  have sAnswer : (reg a 0).val = (reg s 0).val := by rw [keepA 0 (by decide)]; rfl
  have test : code[a.pc]? = some (.branchLt 8 0 2 (2 + hit.code.size)) := by
    rw [apc]; exact fetch1 hit miss
  by_cases positive : 0 < (reg s 0).val
  · obtain ⟨u, select, upc, keepU, dataU⟩ := step_branchLt_true (input := input) test
      (by rw [aZero, sAnswer]; exact positive) (by unfold donePC at finish; omega)
    obtain ⟨v, cost, bound, ran, result⟩ := ifHit positive u
      (fun r other => (keepU r).trans (keepA r other)) (dataU.trans dataA)
    let t : State M := {v with pc := donePC hit miss}
    have route : relocateStatePC 2 (Phase.initial u) = u := by
      cases u
      simp only [relocateStatePC, Phase.initial] at *
      simp [upc]
    have tail : Steps code input cost u t := by
      rw [← route]
      exact linked_return_of_halt_map ran (fetch_hit hit miss) finish
    have path : Steps code input (cost + 2) (Phase.initial s) t := .cons zeroInstr (.cons select tail)
    exact ⟨t, cost + 3, by omega, path.halts (haltAt t rfl), result⟩
  · have no : (reg s 0).val = 0 := by omega
    obtain ⟨u, select, upc, keepU, dataU⟩ := step_branchLt_false (input := input) test
      (by rw [aZero, sAnswer, no]; exact Nat.le_refl _) (by unfold donePC at finish; omega)
    obtain ⟨v, cost, bound, ran, result⟩ := ifMiss no u
      (fun r other => (keepU r).trans (keepA r other)) (dataU.trans dataA)
    let t : State M := {v with pc := donePC hit miss}
    have route : relocateStatePC (2 + hit.code.size) (Phase.initial u) = u := by
      cases u
      simp only [relocateStatePC, Phase.initial] at *
      simp [upc]
    have tail : Steps code input cost u t := by
      rw [← route]
      exact linked_return_of_halt_map ran (fetch_miss hit miss) finish
    have path : Steps code input (cost + 2) (Phase.initial s) t := .cons zeroInstr (.cons select tail)
    exact ⟨t, cost + 3, by omega, path.halts (haltAt t rfl), result⟩

end PaperB.StaticLookup.RamLevelDispatch
