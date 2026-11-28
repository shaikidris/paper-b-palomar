module

public import PaperB.RamOwnerExitSlice

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamOwnerExitROM

open Machine (Word)
open RamProgram RamProgram.FixedROM RamProgram.ExitSummaryBuild
open RamDataSliceAdapter (BodyRelocated liftCode liftCode_size liftCode_exit)
open RamOwnerReturn (Installed returningBlock installed_append)
open RamOwnerExitPipeline (restoreBlock)
open RamOwnerExitSetup (stageFromRegisters)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "Owner" => (Layout.mk 16 inputCap workCap hi hw)

private def nativeBody (pin workPin : Word bits) (native : Array (Instr bits 15))
    (start : Nat) : Program Owner :=
  (liftCode pin workPin native).map (relocateInstr start)

private theorem nativeBody_size (pin workPin : Word bits)
    (native : Array (Instr bits 15)) (start : Nat) :
    (nativeBody (hi := hi) (hw := hw) pin workPin native start).size = 4*native.size+1 := by
  rw [nativeBody,Array.size_map,liftCode_size]

/-- Install the staging return, count restore, and native exit program at
their actual instruction offsets in the local workspace. -/
def assemble (stage : Program Owner) (restore : List (Instr bits 16))
    (pin workPin : Word bits) (native : Array (Instr bits 15)) : Program Owner :=
  (returningBlock stage 0 stage.size ++ restore.toArray) ++
    nativeBody pin workPin native (stage.size+restore.length)

theorem assemble_correct (stage : Program Owner) (restore : List (Instr bits 16))
    (pin workPin : Word bits) (native : Array (Instr bits 15)) :
    let code := assemble stage restore pin workPin native
    let entry := stage.size+restore.length
    Installed stage code 0 stage.size ∧
    Placed code stage.size restore ∧ BodyRelocated rfl pin workPin native code entry ∧
    entry+4*native.size < code.size ∧ code[entry+4*native.size]? = some .halt := by
  let code := assemble stage restore pin workPin native
  let front := returningBlock stage 0 stage.size
  let rest : Program Owner := restore.toArray
  let entry := stage.size+restore.length
  let body := nativeBody (hi := hi) (hw := hw) pin workPin native entry
  change Installed stage code 0 stage.size ∧
    Placed code stage.size restore ∧ BodyRelocated rfl pin workPin native code entry ∧
    entry+4*native.size < code.size ∧ code[entry+4*native.size]? = some .halt
  have codeEq : code = (front ++ rest) ++ body := rfl
  have frontSize : front.size = stage.size := by simp [front,returningBlock]
  have restSize : rest.size = restore.length := by simp [rest]
  have bodySize : body.size = 4*native.size+1 := nativeBody_size pin workPin native entry
  have splitAt : (front ++ rest).size = entry := by
    rw [Array.size_append,frontSize,restSize]
  have endSize : code.size = entry+4*native.size+1 := by rw [codeEq,Array.size_append,splitAt,bodySize]; omega
  have room : entry+4*native.size < code.size := by omega
  have fetchBody (i : Nat) : code[entry+i]? =
      ((liftCode pin workPin native)[i]?).map (relocateInstr entry) := by
    rw [codeEq,Array.getElem?_append_right (by rw [splitAt]; omega),splitAt,
      Nat.add_sub_cancel_left]
    change (nativeBody (hi := hi) (hw := hw) pin workPin native entry)[i]? = _
    rw [nativeBody,Array.getElem?_map]
  refine ⟨?_,?_,?_,room,?_⟩
  · have installed := installed_append (#[] : Program Owner) stage (rest ++ body) stage.size
      (by simp only [Array.size_empty, Nat.zero_add,Array.size_append]; omega)
    have images : ((#[] : Program Owner) ++ returningBlock stage (#[] : Program Owner).size stage.size) ++
        (rest ++ body) = code := by
      rw [codeEq]
      simp [front,Array.append_assoc]
    rw [images] at installed
    exact installed
  · intro i op atRestore
    have inside := (List.getElem?_eq_some_iff.mp atRestore).1
    rw [codeEq,Array.getElem?_append_left (by rw [splitAt]; dsimp [entry]; omega),
      Array.getElem?_append_right (by rw [frontSize]; omega),frontSize,Nat.add_sub_cancel_left]
    simpa [rest] using atRestore
  · intro i _ op fetched
    rw [fetchBody i,fetched]
    rfl
  · rw [fetchBody (4*native.size),liftCode_exit]
    rfl

/-- The concrete ROM for the exit producer used in one graph iteration. -/
def program {stagingCap nativeCap : Nat} (inFit : stagingCap ≤ 2^bits)
    (nativeFit : nativeCap ≤ 2^bits) (wide : 100 ≤ 2^bits) (pin workPin : Word bits) : Program Owner :=
  assemble (stageFromRegisters (hi := hi) (hw := hw) (Nat.lt_of_lt_of_le (by decide : 1 < 100) wide)).code
    (restoreBlock wide pin) pin workPin (exitSummaryBuildProgram (hi := inFit) (hw := nativeFit) wide)

theorem program_correct {stagingCap nativeCap : Nat} (inFit : stagingCap ≤ 2^bits)
    (nativeFit : nativeCap ≤ 2^bits) (wide : 100 ≤ 2^bits) (pin workPin : Word bits) :
    let stage := (stageFromRegisters (hi := hi) (hw := hw)
      (Nat.lt_of_lt_of_le (by decide : 1 < 100) wide)).code
    let native := exitSummaryBuildProgram (hi := inFit) (hw := nativeFit) wide
    let code := program (hi := hi) (hw := hw) inFit nativeFit wide pin workPin
    let entry := stage.size+6
    Installed stage code 0 stage.size ∧
      Placed code stage.size (restoreBlock wide pin) ∧
      BodyRelocated rfl pin workPin native code entry ∧
      entry+4*native.size < code.size ∧ code[entry+4*native.size]? = some .halt := by
  exact assemble_correct _ (restoreBlock wide pin) pin workPin _

end PaperB.StaticLookup.RamOwnerExitROM
