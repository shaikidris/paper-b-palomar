module

public import PaperB.RamMacroSparseLevels

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamMacroPrepare

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open WordOps (add_no_wrap)
open RamMacroMinimum

variable {bits inputCap workCap blocks extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The three cells following the block descriptors hold the base of
the macro table, the length of its log column, and its level count. -/
structure Control (addr : Nat) (B : Banks blocks (extra + 1) workCap)
    (data : Array (Machine.Word bits)) : Prop where
  logBase : (data[addr]?).map Fin.val = some B.base
  logCount : (data[addr + 1]?).map Fin.val = some (blocks + 1)
  levels : (data[addr + 2]?).map Fin.val = some (extra + 1)

private def logSetupCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.loadData 0 10, .imm 9 ⟨1, wide⟩, .add 1 10 9, .loadData 1 1, .halt]

def logSetupPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (logSetupCode (hi := hi) (hw := hw) wide) 4 rfl rfl rfl

/-- Read the control record without writing any data. Keep its pointer
and the unit word across the following floor-log construction. -/
theorem run_logSetup (wide : 1 < 2 ^ bits) (input : Input M)
    (addr : Nat) (B : Banks blocks (extra + 1) workCap) (s : State M)
    (ptr : (reg s 10).val = addr) (fits : addr + 3 ≤ workCap)
    (config : Control addr B s.data) :
    ∃ t, run (logSetupPhase (hi := hi) (hw := hw) wide).code input 5 (Phase.initial s) = some ⟨t, 5⟩ ∧
      (reg t 0).val = B.base ∧ (reg t 1).val = blocks + 1 ∧ (reg t 9).val = 1 ∧
      (reg t 10).val = addr ∧ t.data = s.data := by
  let code := logSetupCode (hi := hi) (hw := hw) wide
  obtain ⟨a, readBase, apc, base, keepA, dataA⟩ := step_loadData_reg (input := input)
    (code := code) (s := Phase.initial s) (dst := 0) (addrReg := 10)
    rfl (by change 1 < 5; decide) (by change (reg s 10).val < workCap; rw [ptr]; omega)
    (by change (s.data[(reg s 10).val]?).map Fin.val = some B.base; rw [ptr]; exact config.logBase)
  obtain ⟨b, setOne, bpc, one, keepB, dataB⟩ := step_imm_at (input := input)
    (code := code) (s := a) (d := 9) (w := ⟨1, wide⟩)
    (by rw [apc]; rfl) (by rw [apc]; change 2 < 5; decide)
  have ptrB : (reg b 10).val = addr := by
    rw [keepB 10 (by decide), keepA 10 (by decide)]
    exact ptr
  have placed : Placed code 2 (indexedDataRead 1 10 9) := by
    intro off op fetch
    have fit := (List.getElem?_eq_some_iff.mp fetch).1
    change off < 2 at fit
    have cases : off = 0 ∨ off = 1 := by omega
    rcases cases with rfl | rfl <;> exact fetch
  obtain ⟨t, readCount, tpc, loaded, keep, frame⟩ := indexedDataRead_steps (input := input)
    (dst := 1) (base := 10) (index := 9) placed
    (by rw [bpc, apc]; rfl) (by change 4 < 5; decide)
    (by change (reg b 10).val + (reg b 9).val < workCap; rw [ptrB, one]; change addr + 1 < workCap; omega)
  have count : (reg t 1).val = blocks + 1 := by
    have exactAddr : (reg b 10).val + (reg b 9).val = addr + 1 := by rw [ptrB, one]
    rw [exactAddr, dataB, dataA] at loaded
    exact Option.some.inj ((congrArg (Option.map Fin.val) loaded).trans config.logCount)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  refine ⟨t, ((Steps.cons readBase (.cons setOne (.zero b))).append readCount).halts halt,
    ?_, count, ?_, ?_, frame.trans (dataB.trans dataA)⟩
  · rw [keep 0 (show (0 : Fin 15) ≠ 1 by decide), keepB 0 (by decide), base]
  · rw [keep 9 (show (9 : Fin 15) ≠ 1 by decide), one]
  · rw [keep 10 (show (10 : Fin 15) ≠ 1 by decide), ptrB]

/-- After the log pass, derive the six sparse table arguments from its
preserved base and count and the level count in the control record. -/
private def sparseSetupCode : Program M :=
  #[.add 2 9 9, .add 2 10 2, .loadData 2 2, .sub 5 1 9,
    .add 11 0 1, .add 12 11 2, .add 13 12 2,
    .mov 0 13, .add 1 0 5, .add 1 1 5, .halt]

def sparseSetupPhase : Phase M :=
  Phase.ofLast (sparseSetupCode (hi := hi) (hw := hw)) 10 rfl rfl rfl

private theorem addSetup (input : Input M) {s : State M} {pc x y : Nat} {d a b : Fin 15}
    (loc : s.pc = pc)
    (fetch : (sparseSetupCode (hi := hi) (hw := hw))[pc]? = some (.add d a b))
    (next : pc + 1 < 11) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (fit : x + y < 2 ^ bits) :
    ∃ t, step (sparseSetupCode (hi := hi) (hw := hw)) input s = some (.next t) ∧
      t.pc = pc + 1 ∧ (reg t d).val = x + y ∧
      (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, instr, pcT, sum, keep, data⟩ := step_add15_at (input := input)
    (code := sparseSetupCode (hi := hi) (hw := hw)) (s := s)
    (d := d) (lhs := a) (rhs := b) (loc.symm ▸ fetch) (by rw [loc]; exact next)
  have cap : (reg s a).val + (reg s b).val < 2 ^ bits := by rwa [left, right]
  exact ⟨t, instr, pcT.trans (congrArg (· + 1) loc), by rw [sum, add_no_wrap _ _ cap, left, right],
    keep, data⟩

/-- All six sparse-table arguments are computed by the verified setup.
The offsets match the macro reader's existing packed-bank definitions. -/
theorem run_sparseSetup (wide : 2 < 2 ^ bits) (input : Input M)
    (addr : Nat) (B : Banks blocks (extra + 1) workCap) (s : State M)
    (ptr : (reg s 10).val = addr) (fits : addr + 3 ≤ workCap)
    (config : Control addr B s.data) (base : (reg s 0).val = B.base)
    (count : (reg s 1).val = blocks + 1) (one : (reg s 9).val = 1)
    (capacity : B.base + payloadWords blocks (extra + 1) < 2 ^ bits) :
    ∃ t, run (sparseSetupPhase (hi := hi) (hw := hw)).code input 11 (Phase.initial s) = some ⟨t, 11⟩ ∧
      (reg t 0).val = B.depthBase ∧ (reg t 1).val = B.rowsBase ∧ (reg t 5).val = blocks ∧
      (reg t 11).val = B.powerBase ∧ (reg t 12).val = B.directoryBase ∧
      (reg t 13).val = B.directoryBase + (extra + 1) ∧ t.data = s.data := by
  let code := sparseSetupCode (hi := hi) (hw := hw)
  let start := Phase.initial s
  have words : B.rowsBase < 2 ^ bits := by
    unfold Banks.rowsBase Banks.positionBase Banks.depthBase Banks.directoryBase Banks.powerBase payloadWords at *
    omega
  have depthFit : B.depthBase < 2 ^ bits := by
    unfold Banks.rowsBase Banks.positionBase at words
    omega
  have dirFit : B.directoryBase < 2 ^ bits := by
    unfold Banks.depthBase at depthFit
    omega
  have powerFit : B.powerBase < 2 ^ bits := by
    unfold Banks.directoryBase at dirFit
    omega
  have posFit : B.positionBase < 2 ^ bits := by
    unfold Banks.rowsBase at words
    omega
  obtain ⟨a, twoWord, apc, two, keepA, dataA⟩ :=
    addSetup input (s := start) (pc := 0) (d := 2) (a := 9) (b := 9) rfl rfl (by decide) one one wide
  have placed : Placed code 1 (indexedDataRead 2 10 2) := by
    intro off op fetch
    have fit := (List.getElem?_eq_some_iff.mp fetch).1
    change off < 2 at fit
    have cases : off = 0 ∨ off = 1 := by omega
    rcases cases with rfl | rfl <;> exact fetch
  have addrA : (reg a 10).val + (reg a 2).val = addr + 2 := by
    rw [keepA 10 (by decide), two]
    exact congrArg (· + 2) ptr
  obtain ⟨c, read, cpc, loaded, keepC, dataC⟩ := indexedDataRead_steps (input := input)
    (dst := 2) (base := 10) (index := 2) placed apc (by change 3 < 11; decide)
    (by change (reg a 10).val + (reg a 2).val < workCap; rw [addrA]; omega)
  have levels : (reg c 2).val = extra + 1 := by
    rw [addrA, dataA] at loaded
    exact Option.some.inj ((congrArg (Option.map Fin.val) loaded).trans config.levels)
  have caller (r : Fin 15) (h : r ≠ 2) : reg c r = reg s r :=
    (keepC r h).trans (keepA r h)
  obtain ⟨d, sub, dpc, diff, keepD, dataD⟩ :=
    step_sub15_at (input := input) (code := code) (s := c) (d := 5) (lhs := 1) (rhs := 9)
      (by rw [cpc]; rfl) (by rw [cpc]; change 4 < 11; decide)
  have countD : (reg d 5).val = blocks := by
    have nonneg : (reg c 9).val ≤ (reg c 1).val := by
      rw [caller 9 (by decide), caller 1 (by decide), one, count]
      omega
    rw [diff, sub_val_exact nonneg, caller 1 (by decide), caller 9 (by decide), count, one]
    omega
  obtain ⟨e, powers, epc, power, keepE, dataE⟩ :=
    addSetup input (s := d) (pc := 4) (d := 11) (a := 0) (b := 1) (x := B.base) (y := blocks + 1)
      (dpc.trans (congrArg (· + 1) cpc)) rfl (by decide) (by rw [keepD 0 (by decide), caller 0 (by decide), base])
      (by rw [keepD 1 (by decide), caller 1 (by decide), count]) powerFit
  have levelsE : (reg e 2).val = extra + 1 := by rw [keepE 2 (by decide), keepD 2 (by decide), levels]
  obtain ⟨f, directory, fpc, directoryBase, keepF, dataF⟩ :=
    addSetup input (s := e) (pc := 5) (d := 12) (a := 11) (b := 2)
      epc rfl (by decide) (show (reg e 11).val = B.powerBase from power) levelsE dirFit
  obtain ⟨g, depths, gpc, depthBase, keepG, dataG⟩ :=
    addSetup input (s := f) (pc := 6) (d := 13) (a := 12) (b := 2)
      fpc rfl (by decide) (show (reg f 12).val = B.directoryBase from directoryBase)
      (by rw [keepF 2 (by decide), levelsE]) depthFit
  obtain ⟨h, move, hpc, depth, keepH, dataH⟩ :=
    step_mov_at (input := input) (code := code) (s := g) (d := 0) (src := 13)
      (by rw [gpc]; rfl) (by rw [gpc]; change 8 < 11; decide)
  have depthH : (reg h 0).val = B.depthBase := by rw [depth]; exact depthBase
  have countH : (reg h 5).val = blocks := by
    rw [keepH 5 (by decide), keepG 5 (by decide), keepF 5 (by decide), keepE 5 (by decide), countD]
  obtain ⟨i, positions, ipc, positionBase, keepI, dataI⟩ :=
    addSetup input (s := h) (pc := 8) (d := 1) (a := 0) (b := 5)
      (hpc.trans (congrArg (· + 1) gpc)) rfl (by decide) depthH countH posFit
  obtain ⟨t, rows, tpc, rowBase, keepT, dataT⟩ :=
    addSetup input (s := i) (pc := 9) (d := 1) (a := 1) (b := 5)
      ipc rfl (by decide) (show (reg i 1).val = B.positionBase from positionBase)
      (by rw [keepI 5 (by decide), countH]) words
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  have path : Steps code input 10 start t :=
    (Steps.cons twoWord read).append
      (.cons sub (.cons powers (.cons directory (.cons depths (.cons move (.cons positions (.cons rows (.zero t))))))))
  refine ⟨t, path.halts halt, ?_, rowBase, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keepT 0 (by decide), keepI 0 (by decide), depthH]
  · rw [keepT 5 (by decide), keepI 5 (by decide), countH]
  · rw [keepT 11 (by decide), keepI 11 (by decide), keepH 11 (by decide), keepG 11 (by decide), keepF 11 (by decide)]
    exact power
  · rw [keepT 12 (by decide), keepI 12 (by decide), keepH 12 (by decide), keepG 12 (by decide)]
    exact directoryBase
  · rw [keepT 13 (by decide), keepI 13 (by decide), keepH 13 (by decide)]
    exact depthBase
  · exact dataT.trans (dataI.trans (dataH.trans (dataG.trans
      (dataF.trans (dataE.trans (dataD.trans (dataC.trans dataA)))))))

end PaperB.StaticLookup.RamMacroPrepare
