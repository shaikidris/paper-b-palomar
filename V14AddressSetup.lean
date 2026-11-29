module

public import PaperB.RamLayoutStraight
public import PaperB.RamV14GlobalPack
public import PaperB.RamV14Contract
public import PaperB.RamQuotientSources
public import V14ReadHeader

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14AddressSetup

open Machine (Word)
open RamProgram RamProgram.FixedROM
open StaticLookup.RamLayoutStraight
open OracleContractV14

-- This subroutine consumes the dimensions in r0 and r1 and produces the
-- graph-dependent address operands in r4 and r5.
abbrev nReg : Fin 15 := ⟨0, by decide⟩
abbrev mReg : Fin 15 := ⟨1, by decide⟩
abbrev oneReg : Fin 15 := ⟨2, by decide⟩
abbrev fourReg : Fin 15 := ⟨3, by decide⟩
abbrev filtReg : Fin 15 := ⟨4, by decide⟩
abbrev treeReg : Fin 15 := ⟨5, by decide⟩

/-- The only immediate is one. The instruction list and register choices
are independent of the graph and the word width. -/
def ops {bits : Nat} (oneFits : 1 < 2 ^ bits) : List (Op bits) :=
  [.constant oneReg ⟨1, oneFits⟩,
   .add fourReg nReg mReg, .add fourReg fourReg oneReg,
   .add fourReg fourReg fourReg, .add fourReg fourReg fourReg,
   .add filtReg fourReg fourReg,
   .add filtReg filtReg filtReg, .add filtReg filtReg filtReg,
   .add filtReg filtReg filtReg, .add filtReg filtReg filtReg,
   .add filtReg filtReg filtReg, .add filtReg filtReg filtReg,
   .add treeReg filtReg fourReg]

theorem one_fits (n m : Nat) :
    1 < 2 ^ OracleContract.wordBits oracleWordSlackV14 n m :=
  Nat.lt_of_lt_of_le (by decide : 1 < 64) (masterV14_h64 n m)

private theorem operands_fit (n m : Nat) :
    516 * (n + m + 1) < 2 ^ OracleContract.wordBits oracleWordSlackV14 n m :=
  oracle_v14_slack_linear_fits n m 516 _ (by decide) (Nat.le_refl _)

private theorem images (n m workCap : Nat) (I : Image)
    (hn : I.reg nReg = n) (hm : I.reg mReg = m) :
    Fits workCap (ops (one_fits n m)) I ∧
    (eval (ops (one_fits n m)) I).reg filtReg = RamV14GlobalPack.filtBaseV14 n m ∧
    (eval (ops (one_fits n m)) I).reg treeReg = RamV14GlobalPack.gtPtrSlotV14 n m := by
  have fit := operands_fit n m
  change I.reg (0 : Fin 15) = n at hn
  change I.reg (1 : Fin 15) = m at hm
  simp (config := { decide := true }) [ops, nReg, mReg, oneReg, fourReg, filtReg, treeReg, Fits, eval, Op.fits, Op.eval, Image.setReg, hn, hm,
    RamV14GlobalPack.filtBaseV14, RamV14GlobalPack.gtPtrSlotV14]
  omega

/-- The address calculation executes 14 word-RAM instructions including halt.
The theorem records the actual machine trace and the resulting register words. -/
theorem run_setup (n m inputCap workCap : Nat)
    {hi : inputCap ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 n m}
    {hw : workCap ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 n m}
    {I : Image} (hn : I.reg nReg = n) (hm : I.reg mReg = m)
    (input : Input (RamForestProgram.layout _ inputCap workCap hi hw))
    (s : State (RamForestProgram.layout _ inputCap workCap hi hw))
    (before : Represents s I) :
    let code := (phase (hi := hi) (hw := hw) (ops (one_fits n m))).code
    ∃ t states, run code input 14 (Phase.initial s) = some ⟨t, 14⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t, 14⟩ ∧
      tracePeakWords input states = footprint (RamForestProgram.layout _ inputCap workCap hi hw) ∧
      (reg t filtReg).val = RamV14GlobalPack.filtBaseV14 n m ∧
      (reg t treeReg).val = RamV14GlobalPack.gtPtrSlotV14 n m := by
  dsimp only
  obtain ⟨fits, outFilt, outTree⟩ := images n m workCap I hn hm
  obtain ⟨t, states, exec, trace, peak, after⟩ :=
    run_phase input s (ops (one_fits n m)) before fits
  exact ⟨t, states, exec, trace, peak, (after.1 filtReg).trans outFilt, (after.1 treeReg).trans outTree⟩

/-- The owner-stage bytecode also embeds this capacity operand. A fixed
addition chain for 3906 and two right shifts of the size suffice to
compute it before the builder starts. -/
theorem ownerStageCapacity (n m : Nat) :
    masterWorkCapV14 n m / 64 = 3906 * (n + m + 1) + (n + m + 1) / 4 := by
  unfold masterWorkCapV14
  omega

theorem ownerStageCapacity_fits (n m : Nat) :
    masterWorkCapV14 n m / 64 < 2 ^ OracleContract.wordBits oracleWordSlackV14 n m :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (masterWorkCapV14_lt n m)

abbrev capReg : Fin 15 := ⟨6, by decide⟩
abbrev tempReg : Fin 15 := ⟨7, by decide⟩

def timesFive {bits : Nat} : List (Op bits) :=
  [.add tempReg capReg capReg, .add tempReg tempReg tempReg, .add capReg capReg tempReg]

def fivePowers {bits : Nat} : Nat → List (Op bits)
  | 0 => []
  | k + 1 => timesFive ++ fivePowers k

/-- The required capacity is floor(15625 * (n + m + 1) / 4).
The multiplication by 5^6 uses six identical fixed three-instruction blocks. -/
def ownerMulOps {bits : Nat} (oneFits : 1 < 2 ^ bits) : List (Op bits) :=
  [.constant oneReg ⟨1, oneFits⟩, .add capReg nReg mReg, .add capReg capReg oneReg] ++
    fivePowers 6

private theorem fits_append {bits workCap : Nat} (a b : List (Op bits)) (I : Image)
    (front : Fits workCap a I) (tail : Fits workCap b (eval a I)) :
    Fits workCap (a ++ b) I := by
  induction a generalizing I with
  | nil => exact tail
  | cons op rest ih => exact ⟨front.1, ih _ front.2 tail⟩

private theorem timesFive_images {bits workCap : Nat} (I : Image)
    (room : 5 * I.reg capReg < 2 ^ bits) :
    Fits workCap (timesFive (bits := bits)) I ∧
      (eval (timesFive (bits := bits)) I).reg capReg = 5 * I.reg capReg := by
  change 5 * I.reg (6 : Fin 15) < 2 ^ bits at room
  simp (config := { decide := true }) [timesFive, capReg, tempReg, Fits, eval, Op.fits,
    Op.eval, Image.setReg]
  omega

private theorem fivePowers_images {bits workCap : Nat} (k : Nat) (I : Image)
    (room : 5 ^ k * I.reg capReg < 2 ^ bits) :
    Fits workCap (fivePowers (bits := bits) k) I ∧
      (eval (fivePowers (bits := bits) k) I).reg capReg = 5 ^ k * I.reg capReg := by
  induction k generalizing I with
  | zero => simp [fivePowers, eval, Fits]
  | succ k ih =>
    have room' : 5 ^ k * (5 * I.reg capReg) < 2 ^ bits := by
      simpa only [Nat.pow_succ, Nat.mul_assoc] using room
    have small := Nat.lt_of_le_of_lt
      (Nat.le_mul_of_pos_left (5 * I.reg capReg) (Nat.pow_pos (by decide : 0 < 5))) room'
    obtain ⟨fits, value⟩ := timesFive_images (workCap := workCap) I small
    obtain ⟨rest, result⟩ := ih (eval timesFive I) (by rw [value]; exact room')
    refine ⟨fits_append timesFive (fivePowers k) I fits rest, ?_⟩
    simp only [fivePowers, eval, List.foldl_append]
    change (eval (fivePowers k) (eval timesFive I)).reg capReg = _
    rw [result, value, Nat.pow_succ, Nat.mul_assoc]

private theorem ownerMul_images (n m workCap : Nat) (I : Image)
    (hn : I.reg nReg = n) (hm : I.reg mReg = m) :
    Fits workCap (ownerMulOps (one_fits n m)) I ∧
      (eval (ownerMulOps (one_fits n m)) I).reg capReg = 15625 * (n + m + 1) := by
  let front : List (Op (OracleContract.wordBits oracleWordSlackV14 n m)) :=
    [.constant oneReg ⟨1, one_fits n m⟩, .add capReg nReg mReg, .add capReg capReg oneReg]
  have fit := masterWorkCapV14_lt n m
  unfold masterWorkCapV14 at fit
  change I.reg (0 : Fin 15) = n at hn
  change I.reg (1 : Fin 15) = m at hm
  have frontOK : Fits workCap front I ∧ (eval front I).reg capReg = n + m + 1 := by
    simp (config := { decide := true }) [front, capReg, nReg, mReg, oneReg, Fits, eval,
      Op.fits, Op.eval, Image.setReg, hn, hm]
    omega
  have target : 5 ^ 6 * (eval front I).reg capReg <
      2 ^ OracleContract.wordBits oracleWordSlackV14 n m := by
    rw [frontOK.2]
    change 15625 * (n + m + 1) < _
    omega
  obtain ⟨tail, value⟩ := fivePowers_images (workCap := workCap) 6 (eval front I) target
  refine ⟨fits_append front (fivePowers 6) I frontOK.1 tail, ?_⟩
  change (eval (front ++ fivePowers 6) I).reg capReg = _
  simp only [eval, List.foldl_append]
  change (eval (fivePowers 6) (eval front I)).reg capReg = _
  rw [value, frontOK.2]

def ownerShifts {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} : Program (RamForestProgram.layout bits inputCap workCap hi hw) :=
  #[.shr1 capReg capReg, .shr1 capReg capReg, .halt]

private theorem run_ownerShifts {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits}
    (input : Input (RamForestProgram.layout bits inputCap workCap hi hw))
    (s : State (RamForestProgram.layout bits inputCap workCap hi hw)) :
    ∃ t, run ownerShifts input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      (reg t capReg).val = (reg s capReg).val / 4 ∧
      (∀ r : Fin 15, r ≠ capReg → reg t r = reg s r) ∧ t.data = s.data := by
  let code := ownerShifts (hi := hi) (hw := hw)
  obtain ⟨u, step1, pc1, val1, frame1, mem1⟩ := step_shr1_at (input := input)
    (s := Phase.initial s) (code := code) (dst := capReg) (src := capReg) rfl (by change 1 < 3; decide)
  change u.pc = 1 at pc1
  have fetch2 : code[u.pc]? = some (.shr1 capReg capReg) := by rw [pc1]; rfl
  obtain ⟨v, step2, pc2, val2, frame2, mem2⟩ := step_shr1_at (input := input)
    fetch2 (by rw [pc1]; change 2 < 3; decide)
  have stop : step code input v = some (.halted v) := by
    simp only [step, pc2, pc1]
    rfl
  refine ⟨v, ?_, ?_, fun r kept => (frame2 r kept).trans (frame1 r kept), mem2.trans mem1⟩
  · exact (Steps.cons step1 (Steps.cons step2 (Steps.zero v))).halts stop
  · change (reg u capReg).val = (reg s capReg).val / 2 at val1
    rw [val2, val1]
    omega

set_option maxHeartbeats 1300000 in
/-- A fixed 25-instruction subroutine computes the third template operand,
including both shifts, the link instruction and halt. -/
theorem run_owner_setup (n m inputCap workCap : Nat)
    {hi : inputCap ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 n m}
    {hw : workCap ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 n m}
    {I : Image} (hn : I.reg nReg = n) (hm : I.reg mReg = m)
    (input : Input (RamForestProgram.layout _ inputCap workCap hi hw))
    (s : State (RamForestProgram.layout _ inputCap workCap hi hw))
    (before : Represents s I) :
    let multiply := phase (hi := hi) (hw := hw) (ownerMulOps (one_fits n m))
    let code := join multiply.code ownerShifts multiply.haltPC multiply.haltFits
    ∃ t states, run code input 25 (Phase.initial s) = some ⟨t, 25⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t, 25⟩ ∧
      tracePeakWords input states = footprint (RamForestProgram.layout _ inputCap workCap hi hw) ∧
      (reg t capReg).val = masterWorkCapV14 n m / 64 := by
  dsimp only
  obtain ⟨fits, product⟩ := ownerMul_images n m workCap I hn hm
  obtain ⟨p, _, first, _, _, fields⟩ :=
    run_phase input s (ownerMulOps (one_fits n m)) before fits
  obtain ⟨q, last, quotient, _, _⟩ := run_ownerShifts input p
  obtain ⟨t, states, registers, _, ran, trace, peak⟩ :=
    run_linked_pair _ ownerShifts (by change 0 < 3; decide) first last
  refine ⟨t, states, ran, trace, peak, ?_⟩
  have same : reg t capReg = reg q capReg := by simp only [reg, readReg, registers]
  rw [same, quotient, (fields.1 capReg).trans product]
  unfold masterWorkCapV14
  omega

def ownerShiftPhase {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} : Phase (RamForestProgram.layout bits inputCap workCap hi hw) :=
  Phase.ofLast ownerShifts 2 rfl rfl rfl

/-- Three preparatory operands in one fixed phase with no access to code or
to mutable data. The input dimensions are in registers zero and one. -/
def prepareOperandsPhase {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 1 < 2 ^ bits) :
    Phase (RamForestProgram.layout bits inputCap workCap hi hw) :=
  (phase (ops wide)).link ((phase (ownerMulOps wide)).link ownerShiftPhase)

private theorem eval_memory_eq {bits : Nat} (code : List (Op bits)) (I : Image)
    (noStore : ∀ op ∈ code, ∀ a v, op ≠ .store a v) :
    (eval code I).cell = I.cell := by
  induction code generalizing I with
  | nil => rfl
  | cons op rest ih =>
    change (eval rest (op.eval I)).cell = I.cell
    rw [ih _ (fun x hx => noStore x (List.mem_cons_of_mem _ hx))]
    cases op with
    | store a v => exact (noStore _ (List.mem_cons_self ..) a v rfl).elim
    | constant | copy | add | subtract | read => rfl

private theorem fivePowers_destinations {bits : Nat} (k : Nat) (r : Fin 15)
    (hcap : r ≠ capReg) (htmp : r ≠ tempReg) :
    some r ∉ (fivePowers (bits := bits) k).map Op.destination := by
  induction k with
  | zero => simp [fivePowers]
  | succ k ih => simp [fivePowers, timesFive, Op.destination, hcap, htmp, ih]

private theorem ownerMul_keeps {bits : Nat} (wide : 1 < 2 ^ bits) (r : Fin 15)
    (hcap : r ≠ capReg) (htmp : r ≠ tempReg) (hone : r ≠ oneReg) (I : Image) :
    (eval (ownerMulOps wide) I).reg r = I.reg r := by
  apply eval_reg_eq
  simpa [ownerMulOps, Op.destination, hcap, hone] using fivePowers_destinations (bits := bits) 6 r hcap htmp

set_option maxRecDepth 2048 in
set_option maxHeartbeats 900000 in
theorem run_prepare_operands (n m inputCap workCap : Nat)
    {hi : inputCap ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 n m}
    {hw : workCap ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 n m}
    {I : Image} (hn : I.reg nReg = n) (hm : I.reg mReg = m)
    (input : Input (RamForestProgram.layout _ inputCap workCap hi hw))
    (s : State (RamForestProgram.layout _ inputCap workCap hi hw))
    (before : Represents s I) :
    let code := (prepareOperandsPhase (hi := hi) (hw := hw) (one_fits n m)).code
    ∃ t states, run code input 39 (Phase.initial s) = some ⟨t, 39⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t, 39⟩ ∧
      tracePeakWords input states = footprint (RamForestProgram.layout _ inputCap workCap hi hw) ∧
      (reg t filtReg).val = RamV14GlobalPack.filtBaseV14 n m ∧
      (reg t treeReg).val = RamV14GlobalPack.gtPtrSlotV14 n m ∧
      (reg t capReg).val = masterWorkCapV14 n m / 64 ∧ t.data = s.data := by
  dsimp only
  let addrs := ops (one_fits n m)
  let capacity := ownerMulOps (one_fits n m)
  obtain ⟨fitA, aFilt, aTree⟩ := images n m workCap I hn hm
  obtain ⟨a, _, runA, _, _, fieldsA⟩ := run_phase input s addrs before fitA
  have keepA (r : Fin 15) (h : some r ∉ addrs.map Op.destination) :
      (eval addrs I).reg r = I.reg r := eval_reg_eq _ _ _ h
  have nA := (keepA nReg (by simp [addrs, ops, Op.destination, nReg, oneReg, fourReg, filtReg, treeReg])).trans hn
  have mA := (keepA mReg (by simp [addrs, ops, Op.destination, mReg, oneReg, fourReg, filtReg, treeReg])).trans hm
  obtain ⟨fitB, prod⟩ := ownerMul_images n m workCap (eval addrs I) nA mA
  obtain ⟨b, _, runB, _, _, fieldsB⟩ := run_phase input a capacity fieldsA fitB
  obtain ⟨c, runC, div, frameC, memC⟩ := run_ownerShifts input b
  obtain ⟨d, _, regsD, memD, runD, _, _⟩ :=
    run_linked_pair _ ownerShifts (by change 0 < 3; decide) runB runC
  let tail := (phase (hi := hi) (hw := hw) capacity).link ownerShiftPhase
  obtain ⟨t, trace, regsT, memT, runT, checked, peak⟩ :=
    run_linked_pair _ tail.code (Nat.zero_lt_of_lt tail.haltFits) runA runD
  have atT (r : Fin 15) : reg t r = reg c r := by simp only [reg, readReg, regsT, regsD]
  have atB (r : Fin 15) (hcap : r ≠ capReg) (htmp : r ≠ tempReg) (hone : r ≠ oneReg) :
      (reg t r).val = (eval addrs I).reg r := by
    rw [atT, frameC r hcap, fieldsB.1 r, ownerMul_keeps _ r hcap htmp hone]
  refine ⟨t, trace, runT, checked, peak, (atB filtReg (by decide) (by decide) (by decide)).trans aFilt,
    (atB treeReg (by decide) (by decide) (by decide)).trans aTree, ?_, ?_⟩
  · rw [atT, div, (fieldsB.1 capReg).trans prod]
    unfold masterWorkCapV14
    omega
  · rw [memT, memD, memC]
    have holdA := eval_memory_eq addrs I (by
      intro op atOp a v
      intro h
      subst op
      simp [addrs, ops] at atOp)
    have holdB := eval_memory_eq capacity (eval addrs I) (by
      intro op atOp a v
      intro h
      subst op
      simp [capacity, ownerMulOps, fivePowers, timesFive] at atOp)
    apply Array.ext_getElem?
    intro i
    have eq : (b.data[i]?).map Fin.val = (s.data[i]?).map Fin.val := by
      calc
        _ = (eval capacity (eval addrs I)).cell i := fieldsB.2 i
        _ = I.cell i := by rw [holdB, holdA]
        _ = _ := (before.2 i).symm
    exact Option.map_injective (f := (Fin.val : Word _ → Nat)) (fun _ _ e => Fin.ext e) eq

open RamDagReach (layout16 RawDagInput)
open StaticLookup.RamQuotientSources (embedded smallInput smallState reg_small)
open RamDataSliceAdapter (liftReg liftReg_inj)

def headerPhase {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (wide : 1 < 2 ^ bits) : Phase (layout16 bits inputCap workCap hi hw) :=
  Phase.ofLast (RamV14ReadHeader.code wide) 4 rfl rfl rfl

/-- The fixed preparation executable consists of the two raw CSR loads
followed by the three operand calculations in the same mutable arena. -/
def fullPreparation {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 1 < 2 ^ bits) : Phase (layout16 bits inputCap workCap hi hw) :=
  (headerPhase wide).link (embedded (prepareOperandsPhase wide))

private theorem run_embedded_fields {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw))
    (p : Phase (RamForestProgram.layout bits inputCap workCap hi hw))
    {t : State (RamForestProgram.layout bits inputCap workCap hi hw)} {work : Nat}
    (localRun : run p.code (smallInput input) work (Phase.initial (smallState s)) = some ⟨t, work⟩) :
    ∃ u, run (embedded p).code input work (Phase.initial s) = some ⟨u, work⟩ ∧
      u.data = t.data ∧ ∀ r : Fin 15, reg u (liftReg r) = reg t r := by
  have agree : ArenaAgreement liftReg (Phase.initial s)
      (Phase.initial (smallState s)) (Phase.initial s) :=
    ⟨rfl, rfl, fun i => reg_small s i, fun _ _ => rfl⟩
  obtain ⟨_, _, path, halt, cost⟩ := run_has_steps_then_halt localRun
  obtain ⟨_, u, steps, stop, rels⟩ :=
    path.embedRegisterFramesWithStore_thenHalt (ρ := liftReg) (j := input) halt
      (fun eq => liftReg_inj eq) rfl agree
  have final := steps.halts stop
  rw [← cost] at final
  exact ⟨u, final, rels.data_eq.symm, fun r => (rels.reg_eq r).symm⟩

set_option maxHeartbeats 1300000 in
/-- All three dynamic operands are computed from the actual raw input in
44 instructions including both joins and halt. The input and work data
are untouched, and the trace records the complete mutable arena. -/
theorem run_full_preparation (g : Digraph) (r : Fin g.vertexCount) (inputCap workCap : Nat)
    {hi : inputCap ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 g.vertexCount g.arcCount}
    {hw : workCap ≤ 2 ^ OracleContract.wordBits oracleWordSlackV14 g.vertexCount g.arcCount}
    (input : Input (layout16 _ inputCap workCap hi hw)) (raw : RawDagInput input g r)
    (s : State (layout16 _ inputCap workCap hi hw)) :
    let n := g.vertexCount
    let m := g.arcCount
    let code := (fullPreparation (hi := hi) (hw := hw) (one_fits n m)).code
    ∃ t states, run code input 44 (Phase.initial s) = some ⟨t, 44⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t, 44⟩ ∧
      tracePeakWords input states = footprint (layout16 _ inputCap workCap hi hw) ∧
      (reg t (liftReg filtReg)).val = RamV14GlobalPack.filtBaseV14 n m ∧
      (reg t (liftReg treeReg)).val = RamV14GlobalPack.gtPtrSlotV14 n m ∧
      (reg t (liftReg capReg)).val = masterWorkCapV14 n m / 64 ∧ t.data = s.data := by
  dsimp only
  let wide := one_fits g.vertexCount g.arcCount
  obtain ⟨a, _, read, _, _, nRead, mRead, memory⟩ := RamV14ReadHeader.run_header wide input raw s
  let I : Image := ⟨fun i => (reg (smallState a) i).val, fun j => (a.data[j]?).map Fin.val⟩
  have hn : I.reg nReg = g.vertexCount := by
    change (reg (smallState a) nReg).val = _
    exact (congrArg Fin.val (reg_small (hi := hi) (hw := hw) a nReg)).trans nRead
  have hm : I.reg mReg = g.arcCount := by
    change (reg (smallState a) mReg).val = _
    exact (congrArg Fin.val (reg_small (hi := hi) (hw := hw) a mReg)).trans mRead
  have represents : Represents (smallState a) I := ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨b, _, localRun, _, _, filt, tree, cap, memB⟩ :=
    run_prepare_operands g.vertexCount g.arcCount inputCap workCap hn hm
      (smallInput input) (smallState a) represents
  let tail := embedded (prepareOperandsPhase (hi := hi) (hw := hw) wide)
  obtain ⟨c, ranTail, memC, regsC⟩ :=
    run_embedded_fields input a (prepareOperandsPhase wide) localRun
  obtain ⟨t, trace, regsT, memT, ran, checked, peak⟩ :=
    run_linked_pair (headerPhase wide) tail.code (Nat.zero_lt_of_lt tail.haltFits) read ranTail
  have readBack (j : Fin 15) : reg t (liftReg j) = reg b j := by
    have eq : reg t (liftReg j) = reg c (liftReg j) := by simp only [reg, readReg, regsT]
    exact eq.trans (regsC j)
  exact ⟨t, trace, ran, checked, peak, (congrArg Fin.val (readBack _)).trans filt,
    (congrArg Fin.val (readBack _)).trans tree, (congrArg Fin.val (readBack _)).trans cap,
    memT.trans (memC.trans (memB.trans memory))⟩

end PaperB.RamV14AddressSetup

#print axioms PaperB.RamV14AddressSetup.run_setup
#print axioms PaperB.RamV14AddressSetup.ownerStageCapacity

#print axioms PaperB.RamV14AddressSetup.run_owner_setup

#print axioms PaperB.RamV14AddressSetup.run_prepare_operands

#print axioms PaperB.RamV14AddressSetup.run_full_preparation
