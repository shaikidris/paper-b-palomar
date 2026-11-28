module

public import PaperB.RamOwnerExitHandoff

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamOwnerPayload

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamProgram.ExitSummaryBuild (Placed_append_left Placed_append_right)

variable {bits outerIn outerCap : Nat}
variable {oi : outerIn ≤ 2^bits} {ow : outerCap ≤ 2^bits}
local notation "Outer" => (Layout.mk 17 outerIn outerCap oi ow)

private def accumCode (registers : List (Fin 17)) : List (Instr bits 17) :=
  registers.map (.add 2 2 ·)

private def accum (read : Fin 17 → Nat) : List (Fin 17) → Nat → Nat
  | [], value => value
  | src :: rest, value =>
      accum read rest (value + if src = 2 then value else read src)

private theorem accum_ge (read : Fin 17 → Nat) (registers : List (Fin 17)) (value : Nat) :
    value ≤ accum read registers value := by
  induction registers generalizing value with
  | nil => exact Nat.le_refl _
  | cons src rest ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

private theorem run_accum (input : Input Outer) {code : Program Outer}
    (registers : List (Fin 17)) (read : Fin 17 → Nat) {s : State Outer} {entry : Nat}
    (placed : Placed code entry (accumCode registers)) (pc : s.pc = entry)
    (room : entry+registers.length < code.size)
    (agree : ∀ r : Fin 17, r ≠ 2 → (reg s r).val = read r)
    (fits : accum read registers (reg s 2).val < 2^bits) :
    ∃ t, Steps code input registers.length s t ∧ t.pc = entry+registers.length ∧
      (reg t 2).val = accum read registers (reg s 2).val ∧ t.data = s.data ∧
      ∀ r : Fin 17, r ≠ 2 → reg t r = reg s r := by
  induction registers generalizing s entry with
  | nil => exact ⟨s,.zero s,by simpa using pc,rfl,rfl,fun _ _ => rfl⟩
  | cons src rest ih =>
    let value := (reg s 2).val + if src = 2 then (reg s 2).val else read src
    change accum read rest value < _ at fits
    have inWord : value < 2^bits := Nat.lt_of_le_of_lt (accum_ge read rest value) fits
    have source : (reg s src).val = (if src = 2 then (reg s 2).val else read src) := by
      by_cases same : src = 2
      · simp [same]
      · simpa [same] using agree src same
    change Placed code entry ([.add 2 2 src] ++ accumCode rest) at placed
    have fetched : code[s.pc]? = some (.add 2 2 src) := by
      rw [pc]; exact placed 0 _ rfl
    obtain ⟨u,head,next,result,keep,mem⟩ :=
      RamProgram.step_add_at (input := input) fetched (by rw [pc]; simp only [List.length_cons] at room; omega)
    have valueAt : (reg u 2).val = value := by
      rw [result,WordOps.add_no_wrap _ _ (by rw [source]; exact inWord),source]
    have moreRoom : entry+1+rest.length < code.size := by
      simp only [List.length_cons] at room
      omega
    have nextPC : u.pc = entry+1 := next.trans (congrArg (·+1) pc)
    obtain ⟨t,tail,exit,out,mem',keep'⟩ := ih (Placed_append_right placed)
      nextPC moreRoom (fun r nr => by rw [keep r nr]; exact agree r nr)
      (by rwa [valueAt])
    change t.pc = entry+1+rest.length at exit
    have outValue := out.trans (congrArg (accum read rest) valueAt)
    refine ⟨t,?_,by rw [exit,List.length_cons,Nat.add_assoc,Nat.add_comm 1],outValue,
      mem'.trans mem,fun r nr => (keep' r nr).trans (keep r nr)⟩
    rw [List.length_cons, Nat.add_comm]
    exact (Steps.cons head (.zero u)).append tail

private def scaleBits : List Bool :=
  [true,true,true,true,false,true,false,false,true,true,false,true,false]

private def scaleInputs (digit : Bool) : List (Fin 17) :=
  if digit then [2,6] else [2]

private def coefficient : List Bool → Nat → Nat
  | [], a => a
  | digit :: rest, a => coefficient rest (a+a+if digit then 1 else 0)

private theorem scaled (read : Fin 17 → Nat) (digits : List Bool) (a : Nat) :
    accum read (digits.flatMap scaleInputs) (a*read 6) = coefficient digits a * read 6 := by
  induction digits generalizing a with
  | nil => rfl
  | cons digit rest ih =>
    cases digit
    · change accum read (rest.flatMap scaleInputs)
        (a*read 6+(if (2 : Fin 17) = 2 then a*read 6 else read 2)) = _
      rw [ite_eq_left rfl,← Nat.add_mul,ih]
      rfl
    · change accum read (rest.flatMap scaleInputs)
        ((a*read 6+(if (2 : Fin 17) = 2 then a*read 6 else read 2))+
          if (6 : Fin 17) = 2 then _ else read 6) = _
      rw [ite_eq_left rfl,ite_eq_right (by decide : (6 : Fin 17) ≠ 2)]
      have sum : a*read 6+a*read 6+read 6 = (a+a+1)*read 6 := by
        simp only [Nat.add_mul,Nat.one_mul]
      rw [sum,ih]
      rfl

private def inputs : List (Fin 17) :=
  6 :: (scaleBits.flatMap scaleInputs ++ [4,4,4,4,4,4,4,4,16])

private theorem accum_append (read : Fin 17 → Nat) (xs ys : List (Fin 17)) (a : Nat) :
    accum read (xs ++ ys) a = accum read ys (accum read xs a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons src rest ih => exact ih _

private theorem value (read : Fin 17 → Nat) :
    accum read inputs 0 = 16026*read 6+8*read 4+read 16 := by
  unfold inputs
  change accum read (scaleBits.flatMap scaleInputs ++ [4,4,4,4,4,4,4,4,16])
    (0+if (6 : Fin 17) = 2 then 0 else read 6) = _
  have size := scaled read scaleBits 1
  rw [Nat.one_mul,show coefficient scaleBits 1 = 16026 by decide] at size
  rw [ite_eq_right (by decide : (6 : Fin 17) ≠ 2),Nat.zero_add,accum_append,size]
  simp only [accum,show (4 : Fin 17) ≠ 2 by decide,show (16 : Fin 17) ≠ 2 by decide,ite_false]
  omega

/-- Compute the retained payload size from the live quotient vertex and
forest node counts. Register 16 is the only scratch register. -/
def block (wide : 5969 < 2^bits) : List (Instr bits 17) :=
  [.imm 2 ⟨0,Nat.lt_trans (by decide : 0 < 5969) wide⟩,.imm 16 ⟨5969,wide⟩] ++ accumCode inputs

theorem run_block (input : Input Outer) {code : Program Outer} {s : State Outer} {entry : Nat}
    (wide : 5969 < 2^bits) (placed : Placed code entry (block wide)) (pc : s.pc = entry)
    (room : entry+33 < code.size) {graph : LabelledQuotient} {nodes : Nat}
    (count : (reg s 4).val = graph.vertexCount) (countNodes : (reg s 6).val = nodes)
    (fits : RamOwnerExitHandoff.payloadSize graph nodes < 2^bits) :
    ∃ t, Steps code input 33 s t ∧ t.pc = entry+33 ∧
      (reg t 2).val = RamOwnerExitHandoff.payloadSize graph nodes ∧ t.data = s.data ∧
      ∀ r : Fin 17, r ≠ 2 → r ≠ 16 → reg t r = reg s r := by
  let zero : Word bits := ⟨0,Nat.lt_trans (by decide : 0 < 5969) wide⟩
  let offset : Word bits := ⟨5969,wide⟩
  change Placed code entry ([.imm 2 zero,.imm 16 offset] ++ accumCode inputs) at placed
  have fetched : code[s.pc]? = some (.imm 2 zero) := by
    rw [pc]; exact placed 0 _ rfl
  obtain ⟨u,first,next,zeroAt,keep,mem⟩ := RamDagReach.step_imm_at (input := input) fetched (by omega)
  have fetched' : code[u.pc]? = some (.imm 16 offset) := by
    rw [next,pc]; exact placed 1 _ rfl
  obtain ⟨v,second,pcV,offsetAt,keep',mem'⟩ := RamDagReach.step_imm_at (input := input) fetched' (by omega)
  have start : (reg v 2).val = 0 := by rw [keep' 2 (show (2 : Fin 17) ≠ 16 by decide),zeroAt]
  have evaluated : accum (fun r => (reg v r).val) inputs (reg v 2).val =
      RamOwnerExitHandoff.payloadSize graph nodes := by
    rw [start,value,offsetAt,keep' 4 (show (4 : Fin 17) ≠ 16 by decide),
      keep 4 (show (4 : Fin 17) ≠ 2 by decide),count,
      keep' 6 (show (6 : Fin 17) ≠ 16 by decide),keep 6 (show (6 : Fin 17) ≠ 2 by decide),
      countNodes,RamOwnerExitHandoff.payloadSize_eq]
  have length : inputs.length = 31 := rfl
  have pcAt : v.pc = entry+2 := by rw [pcV,next,pc]
  obtain ⟨t,tail,pcT,out,unchanged,same⟩ := run_accum input inputs (fun r => (reg v r).val)
    (Placed_append_right placed) pcAt (by rw [length]; exact room) (fun _ _ => rfl) (by rwa [evaluated])
  rw [length] at tail pcT
  refine ⟨t,(Steps.cons first (Steps.cons second (.zero v))).append tail,by omega,
    out.trans evaluated,unchanged.trans (mem'.trans mem),?_⟩
  intro r neTwo neScratch
  exact (same r neTwo).trans ((keep' r neScratch).trans (keep r neTwo))

end PaperB.StaticLookup.RamOwnerPayload
