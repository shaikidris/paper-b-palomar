module

public import PaperB.RamStaticMacroTables
public import PaperB.RamMicroTableSetup

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamMicroPrepare

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open WordOps (add_no_wrap)
open MacroSparseBuild (ResultPointers)

variable {bits inputCap workCap blocks extra width : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The four cells just before the macro table carry the microtable
parameters. Its pointer is recovered from the macro worker's final
registers so it needs no globally reserved scratch register. -/
structure Control (addr : Nat) (T : MicroTableBuild.Banks width workCap)
    (data : Array (Machine.Word bits)) : Prop where
  base : (data[addr]?).map Fin.val = some T.base
  span : (data[addr + 1]?).map Fin.val = some width
  heights : (data[addr + 2]?).map Fin.val = some T.heights
  descriptor : (data[addr + 3]?).map Fin.val = some T.descriptor

private def setupCode (wide : 4 < 2 ^ bits) : Program M :=
  #[.sub 3 13 11, .sub 4 11 3, .imm 9 ⟨1, by omega⟩, .add 5 5 9, .sub 4 4 5,
    .imm 9 ⟨4, wide⟩, .sub 7 4 9, .imm 9 ⟨1, by omega⟩,
    .loadData 0 7, .add 7 7 9, .loadData 1 7, .add 7 7 9, .loadData 2 7, .add 7 7 9,
    .loadData 14 7, .halt]

def setupPhase (wide : 4 < 2 ^ bits) : Phase M :=
  Phase.ofLast (setupCode (hi := hi) (hw := hw) wide) 15 rfl rfl rfl

private theorem subSetup (wide : 4 < 2 ^ bits) (input : Input M) {s : State M}
    {pc x y : Nat} {d a b : Fin 15} (loc : s.pc = pc)
    (fetch : (setupCode (hi := hi) (hw := hw) wide)[pc]? = some (.sub d a b))
    (next : pc + 1 < 16) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (le : y ≤ x) :
    ∃ t, step (setupCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = pc + 1 ∧ (reg t d).val = x - y ∧
      (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, instr, pcT, diff, keep, data⟩ := step_sub15_at (input := input)
    (code := setupCode (hi := hi) (hw := hw) wide) (s := s) (d := d) (lhs := a) (rhs := b)
    (loc.symm ▸ fetch) (by rw [loc]; exact next)
  have cap : (reg s b).val ≤ (reg s a).val := by rwa [left, right]
  exact ⟨t, instr, pcT.trans (congrArg (· + 1) loc), by rw [diff, sub_val_exact cap, left, right], keep, data⟩

private theorem recover_control (wide : 4 < 2 ^ bits) (input : Input M)
    (B : RamMacroMinimum.Banks blocks (extra + 1) workCap) (s : State M)
    (P : ResultPointers B s) (reserved : 4 ≤ B.base) :
    ∃ t, Steps (setupCode (hi := hi) (hw := hw) wide) input 8 (Phase.initial s) t ∧
      t.pc = 8 ∧ (reg t 7).val = B.base - 4 ∧ (reg t 9).val = 1 ∧ t.data = s.data := by
  let code := setupCode (hi := hi) (hw := hw) wide
  obtain ⟨a, levels, apc, levelDiff, keepA, dataA⟩ :=
    subSetup wide input (s := Phase.initial s) (pc := 0) (d := 3) (a := 13) (b := 11)
      rfl rfl (by decide) P.depths P.directory (by unfold RamMacroMinimum.Banks.depthBase; omega)
  have level : (reg a 3).val = extra + 1 := by
    rw [levelDiff]
    unfold RamMacroMinimum.Banks.depthBase
    omega
  have dir : (reg a 11).val = B.directoryBase := by
    rw [keepA 11 (by decide)]
    exact P.directory
  obtain ⟨b, powers, bpc, powerDiff, keepB, dataB⟩ :=
    subSetup wide input (s := a) (pc := 1) (d := 4) (a := 11) (b := 3)
      apc rfl (by decide) dir level (by unfold RamMacroMinimum.Banks.directoryBase; omega)
  have power : (reg b 4).val = B.powerBase := by
    rw [powerDiff]
    unfold RamMacroMinimum.Banks.directoryBase
    omega
  obtain ⟨c, unit, cpc, one, keepC, dataC⟩ := step_imm_at (input := input)
    (code := code) (s := b) (d := 9) (w := ⟨1, by omega⟩)
    (by rw [bpc]; rfl) (by rw [bpc]; change 3 < 16; decide)
  have count : (reg c 5).val = blocks := by
    rw [keepC 5 (by decide), keepB 5 (by decide), keepA 5 (by decide)]
    exact P.count
  have blockFit : blocks + 1 < 2 ^ bits := by
    have fit := (reg b 4).isLt
    rw [power] at fit
    unfold RamMacroMinimum.Banks.powerBase at fit
    omega
  obtain ⟨d, bump, dpc, blockCount, keepD, dataD⟩ := step_add15_at (input := input)
    (code := code) (s := c) (d := 5) (lhs := 5) (rhs := 9) (by rw [cpc, bpc]; rfl)
    (by rw [cpc, bpc]; change 4 < 16; decide)
  have countD : (reg d 5).val = blocks + 1 := by
    have fit : (reg c 5).val + (reg c 9).val < 2 ^ bits := by rw [count, one]; exact blockFit
    rw [blockCount, add_no_wrap _ _ fit, count, one]
  have powerD : (reg d 4).val = B.powerBase := by rw [keepD 4 (by decide), keepC 4 (by decide), power]
  obtain ⟨e, base, epc, baseDiff, keepE, dataE⟩ :=
    subSetup wide input (s := d) (pc := 4) (d := 4) (a := 4) (b := 5)
      (by rw [dpc, cpc, bpc]) rfl (by decide) powerD countD
      (by unfold RamMacroMinimum.Banks.powerBase; omega)
  have macroBase : (reg e 4).val = B.base := by
    rw [baseDiff]
    unfold RamMacroMinimum.Banks.powerBase
    omega
  obtain ⟨f, four, fpc, offset, keepF, dataF⟩ := step_imm_at (input := input)
    (code := code) (s := e) (d := 9) (w := ⟨4, wide⟩)
    (by rw [epc]; rfl) (by rw [epc]; change 6 < 16; decide)
  obtain ⟨g, subtract, gpc, ptr, _, dataG⟩ :=
    subSetup wide input (s := f) (pc := 6) (d := 7) (a := 4) (b := 9)
      (by rw [fpc, epc]) rfl (by decide) (by rw [keepF 4 (by decide), macroBase])
      (by rw [offset]) reserved
  obtain ⟨t, reset, tpc, unitT, keepT, dataT⟩ := step_imm_at (input := input)
    (code := code) (s := g) (d := 9) (w := ⟨1, by omega⟩)
    (by rw [gpc]; rfl) (by rw [gpc]; change 8 < 16; decide)
  refine ⟨t, .cons levels (.cons powers (.cons unit (.cons bump (.cons base (.cons four
      (.cons subtract (.cons reset (.zero t)))))))), by rw [tpc, gpc], ?_, ?_,
    dataT.trans (dataG.trans (dataF.trans (dataE.trans (dataD.trans (dataC.trans (dataB.trans dataA))))))⟩
  · rw [keepT 7 (by decide), ptr]
  · rw [unitT]

private theorem read_next (wide : 4 < 2 ^ bits) (input : Input M)
    {pc addr value : Nat} {dst : Fin 15} {s : State M} (loc : s.pc = pc)
    (fetch : (setupCode (hi := hi) (hw := hw) wide)[pc]? = some (.loadData dst 7))
    (advance : (setupCode (hi := hi) (hw := hw) wide)[pc + 1]? = some (.add 7 7 9))
    (next : pc + 2 < 16) (ptr : (reg s 7).val = addr) (one : (reg s 9).val = 1)
    (fits : addr + 1 < workCap) (data : (s.data[addr]?).map Fin.val = some value)
    (outsidePtr : dst ≠ 7) (outsideOne : dst ≠ 9) :
    ∃ t, Steps (setupCode (hi := hi) (hw := hw) wide) input 2 s t ∧
      t.pc = pc + 2 ∧ (reg t dst).val = value ∧ (reg t 7).val = addr + 1 ∧
      (∀ r : Fin 15, r ≠ dst → r ≠ 7 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := setupCode (hi := hi) (hw := hw) wide
  have size : code.size = 16 := rfl
  obtain ⟨u, read, upc, cell, keep, memory⟩ := step_loadData_reg (input := input)
    (code := code) (s := s) (dst := dst) (addrReg := 7)
    (loc.symm ▸ fetch) (by rw [loc, size]; omega) (by rw [ptr]; omega) (by rw [ptr]; exact data)
  have here : u.pc = pc + 1 := upc.trans (congrArg (· + 1) loc)
  obtain ⟨t, add, tpc, ptrT, keepT, dataT⟩ := step_add15_at (input := input)
    (code := code) (s := u) (d := 7) (lhs := 7) (rhs := 9) (here.symm ▸ advance)
    (by rw [here, size]; exact next)
  have cap : (reg u 7).val + (reg u 9).val < 2 ^ bits := by
    rw [keep 7 outsidePtr.symm, keep 9 outsideOne.symm, ptr, one]
    omega
  refine ⟨t, .cons read (.cons add (.zero t)), by rw [tpc, here], ?_, ?_, ?_, dataT.trans memory⟩
  · rw [keepT dst outsidePtr, cell]
  · rw [ptrT, add_no_wrap _ _ cap, keep 7 outsidePtr.symm, keep 9 outsideOne.symm, ptr, one]
  · intro r h₁ h₂
    exact (keepT r h₂).trans (keep r h₁)

/-- Read the four microtable arguments from the already allocated
control record, including the cost of recovering its address. -/
theorem run_setupPhase (wide : 4 < 2 ^ bits) (input : Input M)
    (B : RamMacroMinimum.Banks blocks (extra + 1) workCap)
    (T : MicroTableBuild.Banks width workCap) (s : State M)
    (P : ResultPointers B s) (reserved : 4 ≤ B.base) (control : Control (B.base - 4) T s.data) :
    ∃ t, run (setupPhase (hi := hi) (hw := hw) wide).code input 16 (Phase.initial s) = some ⟨t, 16⟩ ∧
      (reg t 0).val = T.base ∧ (reg t 1).val = width ∧ (reg t 2).val = T.heights ∧
      (reg t 14).val = T.descriptor ∧ t.data = s.data := by
  let code := setupCode (hi := hi) (hw := hw) wide
  let addr := B.base - 4
  have room : addr + 4 ≤ workCap := by
    have fit := B.fits
    dsimp only [addr]
    omega
  obtain ⟨a, recover, apc, ptrA, oneA, frameA⟩ := recover_control wide input B s P reserved
  obtain ⟨b, readBase, bpc, base, ptrB, keepB, frameB⟩ :=
    read_next wide input (pc := 8) (addr := addr) (dst := 0) apc rfl rfl
      (by decide) ptrA oneA (by omega) (by rw [frameA]; exact control.base) (by decide) (by decide)
  have oneB : (reg b 9).val = 1 := by rw [keepB 9 (by decide) (by decide), oneA]
  obtain ⟨c, readWidth, cpc, span, ptrC, keepC, frameC⟩ :=
    read_next wide input (pc := 10) (addr := addr + 1) (dst := 1) bpc rfl rfl
      (by decide) ptrB oneB (by omega) (by rw [frameB, frameA]; exact control.span) (by decide) (by decide)
  have oneC : (reg c 9).val = 1 := by rw [keepC 9 (by decide) (by decide), oneB]
  obtain ⟨d, readHeights, dpc, heights, ptrD, keepD, frameD⟩ :=
    read_next wide input (pc := 12) (addr := addr + 2) (dst := 2) cpc rfl rfl
      (by decide) ptrC oneC (by omega) (by rw [frameC, frameB, frameA]; exact control.heights) (by decide) (by decide)
  obtain ⟨t, readDescriptor, tpc, descriptor, keepT, frameT⟩ :=
    step_loadData_reg (input := input) (code := code) (s := d) (dst := 14) (addrReg := 7)
      (by rw [dpc]; rfl) (by rw [dpc]; change 15 < 16; decide) (by rw [ptrD]; omega)
      (by rw [ptrD, frameD, frameC, frameB, frameA]; exact control.descriptor)
  have halted : step code input t = some (.halted t) := step_halt_at (by rw [tpc, dpc]; rfl)
  have execution : Steps code input 15 (Phase.initial s) t :=
    (((recover.append readBase).append readWidth).append readHeights).append (.cons readDescriptor (.zero t))
  refine ⟨t, execution.halts halted, ?_, ?_, ?_, descriptor,
    frameT.trans (frameD.trans (frameC.trans (frameB.trans frameA)))⟩
  · rw [keepT 0 (by decide), keepD 0 (by decide) (by decide), keepC 0 (by decide) (by decide), base]
  · rw [keepT 1 (by decide), keepD 1 (by decide) (by decide), span]
  · rw [keepT 2 (by decide), heights]

end PaperB.StaticLookup.RamMicroPrepare
