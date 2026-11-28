module

public import PaperB.RamForestDepthSeek

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! An explicit register frame for the packed depth seek used in v1.4.
The frame follows from the ROM's instruction destinations and the machine
semantics, so callers can leave the other cursor in a register. -/

namespace PaperB.RamProgram

open PaperB.Machine (Word)

variable {bits : Nat} {L : Layout bits}

/-- The register written by an instruction, if it writes one. -/
def registerDestination : Instr bits L.registerCount → Option (Fin L.registerCount)
  | .imm x _ | .mov x _ | .add x _ _ | .sub x _ _ | .band x _ _
  | .loadInput x _ | .loadData x _ | .shr1 x _ => some x
  | _ => none

private theorem advance_frame {code : Program L} {s t : State L} {pc : Nat}
    (h : advance code s pc = some (.next t)) (r : Fin L.registerCount) :
    reg t r = reg s r := by
  unfold advance at h
  split at h
  · cases h
    rfl
  · cases h

private theorem put_frame {code : Program L} {s t : State L}
    {dst r : Fin L.registerCount} {value : Word bits} (ne : r ≠ dst)
    (h : advance code (writeReg s dst value) (s.pc + 1) = some (.next t)) :
    reg t r = reg s r := by
  rw [advance_frame h r]
  have hne : r.val ≠ dst.val := fun he => ne (Fin.ext he)
  simp [reg, readReg, writeReg, Array.getElem_set, Ne.symm hne]

private theorem step_frame {code : Program L} {input : Input L} {s t : State L}
    (h : step code input s = some (.next t)) (r : Fin L.registerCount)
    (frame : ∀ op, code[s.pc]? = some op → registerDestination (L := L) op ≠ some r) :
    reg t r = reg s r := by
  cases fetch : code[s.pc]? with
  | none => simp [step, fetch] at h
  | some op =>
    have saved := frame op fetch
    cases op <;> simp only [step, fetch, Option.bind_eq_bind, Option.bind, registerDestination] at h saved
    all_goals try exact put_frame (by
      intro e
      exact saved (congrArg some e.symm)) h
    case loadInput dst addr =>
      cases cell : input.words[(readReg s addr).val]? with
      | none => simp [cell] at h
      | some value =>
        apply put_frame (dst := dst) (value := value) (fun e => saved (congrArg some e.symm))
        simpa only [cell, Option.bind] using h
    case loadData dst addr =>
      cases cell : s.data[(readReg s addr).val]? with
      | none => simp [cell] at h
      | some value =>
        apply put_frame (dst := dst) (value := value) (fun e => saved (congrArg some e.symm))
        simpa only [cell, Option.bind] using h
    case storeData addr src =>
      split at h
      · exact advance_frame h r
      · cases h
    case branchLt x y yes no => exact advance_frame h r
    case goto pc => exact advance_frame h r
    case halt => cases h

/-- An execution preserves registers that the instruction array never writes. -/
theorem run_register_frame {code : Program L} {input : Input L} {s t : State L}
    {work : Nat} (h : run code input work s = some ⟨t, work⟩)
    (r : Fin L.registerCount)
    (frame : (code.toList.all fun op => registerDestination (L := L) op != some r) = true) :
    reg t r = reg s r := by
  obtain ⟨k, last, path, stop, count⟩ := run_has_steps_then_halt h
  obtain ⟨fetch, same⟩ := halted_fetch_and_state stop
  change t = last at same
  subst t
  clear h stop count fetch
  induction path with
  | zero => rfl
  | cons head tail ih =>
    rw [ih]
    apply step_frame head
    intro op got
    have mem := List.mem_of_getElem? (by
      rw [Array.getElem?_toList]
      exact got)
    have checked := List.all_eq_true.mp frame op mem
    exact fun bad => by simp [bad] at checked

end PaperB.RamProgram

namespace PaperB.RamProgram.FixedROM

variable {bits : Nat} {L : Layout bits}

theorem link_register_frame {first second : Phase L} {r : Fin L.registerCount}
    (left : (first.code.toList.all fun op => registerDestination (L := L) op != some r) = true)
    (right : (second.code.toList.all fun op => registerDestination (L := L) op != some r) = true) :
    ((first.link second).code.toList.all fun op => registerDestination (L := L) op != some r) = true := by
  change ((join first.code second.code first.haltPC first.haltFits).toList.all
    fun op => registerDestination (L := L) op != some r) = true
  simp only [join, Array.toList_append, Array.toList_set, Array.toList_map,
    List.all_append, Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro op mem
    rcases List.mem_or_eq_of_mem_set mem with old | patched
    · exact List.all_eq_true.mp left op old
    · subst op
      rfl
  · rw [List.all_map]
    apply List.all_eq_true.mpr
    intro op mem
    have same : registerDestination (L := L) (relocateInstr first.code.size op) =
        registerDestination (L := L) op := by cases op <;> rfl
    change (registerDestination (L := L) (relocateInstr first.code.size op) != some r) = true
    rw [same]
    exact List.all_eq_true.mp right op mem

end PaperB.RamProgram.FixedROM

namespace PaperB.RamForestProgram.DepthSeek

open PaperB.RamProgram
variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

/-- Preserve the two saved cursor registers, zero, the target, and all
field bases across any successful packed depth lookup. -/
theorem depthLookup_register_frame (input : Input L) {s t : State L} {work : Nat}
    (exec : run depthLookupProgram input work (FixedROM.Phase.initial s) = some ⟨t, work⟩)
    (r : Fin 15) (live : r ∈ ([1, 6, 7, 8, 11, 12, 13] : List (Fin 15))) :
    reg t r = reg s r := by
  apply run_register_frame exec
  let destinations := depthLookupProgram.toList.map (fun op => (@registerDestination bits L op).map Fin.val)
  have writes : destinations =
      [some 10, some 10, some 10, some 10, none, none,
        some 2, some 2, some 2, some 2, some 3, some 3, some 3, some 3,
        some 4, some 4, some 4, some 4, none, some 0, some 10, none, some 0,
        some 10, some 10, some 10, some 10, none, none] := by
    rfl'
  have check : (destinations.all fun dst => dst != some r.val) = true := by
    rw [writes]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at live
    rcases live with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp only [destinations, List.all_map] at check
  apply List.all_eq_true.mpr
  intro op mem
  have h := List.all_eq_true.mp check op mem
  change ((@registerDestination bits L op).map Fin.val != some r.val) = true at h
  cases dst : @registerDestination bits L op with
  | none => rfl
  | some f =>
    simp only [dst, Option.map_some] at h
    cases e : (some f == some r) with
    | false => simp [bne, e]
    | true =>
      have same : some f = some r := eq_of_beq e
      rw [Option.some.inj same] at h
      simp at h

end PaperB.RamForestProgram.DepthSeek
