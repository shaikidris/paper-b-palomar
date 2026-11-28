module

public import PaperB.RamDomEuler
public import PaperB.RamTreeRecordBuild
public import PaperB.RamStaticTreePacked
public import PaperB.RamTreeStaticBuild

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

/-!
# Global Dominator & Static Tree Phase for Paper B v1.4 (`M2a`)

Bridges `RamDomEuler.domThenEulerPhase` + `RamTreeRecords.Build` + 6-word source
directory preparation directly into `RamStaticTreePacked.packedBuildPhase`,
preserving the 11 packed dominator-tree columns `[0 .. 11*Q)` (including `parent`,
`depth`, `entry`, `stop`, `denseOfEntry`, `childStart`, `childEntries`, `childStops`,
`childIds`), the 16-word `RamTreeLayoutInit.AddressWords` directory at `21*Q + 6`,
and producing the `O(1)` `RamLevelQuery.Payload`, `RamStaticEulerTables.QueryPayload`,
and `RamEulerLCA.Columns` inside a retained prefix of at most `772 * (Q + 1)` words
using `O((Q + mReach) * L Q)` build operations.
-/

namespace PaperB.StaticLookup.RamGlobalStaticTree

open LabelledQuotient
open Machine (Word)
open OracleContract (L)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_imm_at step_loadInput_at)
open RamForestProgram.DepthSeek (Records)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval phase)
open RamDomBuild (DenseIncomingSpec denseDigraph)
open RamDomAndStaticTree
  (PackedTreeRun PhasesExec linkNonEmpty run_linkNonEmpty run_domSkewAndStaticTree
   staticInput staticInputOK)
open PaperB.StaticLookup.RamEulerScatter
  (domEulerBanks domEulerSetup run_domEulerSetup scatterPhase run_euler_scatter
   domThenEulerPhase PackedTree BanksAt)
open RamStaticTreeBanks (Source banks ladderBanks placement tourWords arena_le retained_le_arena)
open RamTreeLayoutInit (directoryWords AddressWords)

/-- Uniform global static tree arena capacity: `772 * (Q + 1)` words. -/
def globalTreeWorkCap (Q : Nat) : Nat :=
  772 * (Q + 1)

theorem globalTreeWorkCap_ge_17Q (Q : Nat) : 17 * Q ≤ globalTreeWorkCap Q := by
  unfold globalTreeWorkCap; omega

theorem globalTreeWorkCap_ge_21Q (Q : Nat) : 21 * Q ≤ globalTreeWorkCap Q := by
  unfold globalTreeWorkCap; omega

/-- Record banks placed after the `16*Q` dominator + Euler region. -/
def globalRecordBanks (Q workCap : Nat) (fits : 21 * Q ≤ workCap) :
    RamTreeRecords.Banks Q workCap where
  parent := 0
  records := 16 * Q
  apart := by omega
  fits := by omega

/-- Six-word source specification for `RamStaticTreePacked`, reusing
`parent` at `0`, `first` at `12*Q+1`, `visits` at `14*Q`, `records` at `16*Q`,
`rank` at `19*Q`, and `depth` at `20*Q`, with directory base `21*Q + 6`. -/
def globalSource (Q : Nat) : Source Q where
  limit := 21 * Q + 22
  rank := 19 * Q
  parent := 0
  depth := 20 * Q
  records := 16 * Q
  first := 12 * Q + 1
  visits := 14 * Q
  rankFit := by omega
  parentFit := by omega
  depthFit := by omega
  recordsFit := by omega
  firstFit := by omega
  visitsFit := by unfold tourWords; omega

theorem globalTree_arena_le {Q : Nat} (pos : 0 < Q) :
    (placement Q (globalSource Q).limit).endOfArena ≤ globalTreeWorkCap Q := by
  have h := arena_le pos (globalSource Q).limit
  dsimp only [globalSource] at h ⊢
  unfold globalTreeWorkCap
  omega

theorem globalTree_retained_le {Q : Nat} (pos : 0 < Q) :
    (placement Q (globalSource Q).limit).header + 12 ≤ globalTreeWorkCap Q :=
  Nat.le_trans (retained_le_arena (globalSource Q)) (globalTree_arena_le pos)

theorem globalSource_bounds (Q : Nat) :
    RamStaticTreeFinish.SourceBounds (globalSource Q) (21 * Q + 6) := by
  constructor <;> dsimp [globalSource] <;> omega

section Phases

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def readQCode : Program M :=
  #[.imm 0 0, .loadInput 0 0, .halt]

/-- Read `Q = input.words[0]` into `r0`, preserving all data and all other registers. -/
def readQPhase : Phase M :=
  Phase.ofLast readQCode 2 rfl rfl rfl

private theorem run_readQ (input : Input M) (s : State M) {Q : Nat}
    (hQword : (input.words[0]?).map Fin.val = some Q) :
    ∃ t, run (readQPhase (hi := hi) (hw := hw)).code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      (reg t 0).val = Q ∧ t.data = s.data := by
  let code : Program M := readQCode
  have hSize : code.size = 3 := rfl
  cases hwQ : input.words[0]? with
  | none => simp [hwQ] at hQword
  | some wQ =>
    have hwQVal : wQ.val = Q := by simp [hwQ] at hQword; exact hQword
    obtain ⟨a, stA, apc, a0, _, dataA⟩ := step_imm_at (input := input) (code := code)
      (s := Phase.initial s) (d := 0) (w := 0) rfl (by dsimp [Phase.initial]; rw [hSize]; decide)
    have readAt : input.words[(reg a 0).val]? = some wQ := by
      have : (reg a 0).val = 0 := congrArg Fin.val a0
      rw [this]; exact hwQ
    obtain ⟨t, stT, tpc, t0, _, dataT⟩ := step_loadInput_at (input := input) (code := code)
      (s := a) (d := 0) (addr := 0) (by rw [apc]; rfl)
      (by rw [apc]; change 1 + 1 < code.size; rw [hSize]; decide) readAt
    have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc, apc]; rfl)
    exact ⟨t, (Steps.cons stA (Steps.cons stT (Steps.zero t))).halts halt,
      (congrArg Fin.val t0).trans hwQVal, dataT.trans dataA⟩

private def recordPrepOps : List (Op bits) :=
  [.constant 1 0,
   .add 2 0 0,
   .add 2 2 2,
   .add 2 2 2,
   .add 2 2 2]

/-- Prepare `r0 = Q`, `r1 = 0`, `r2 = 16*Q` from `r0 = Q`. -/
def recordPrepBody : Phase M := phase recordPrepOps

private theorem reg_same (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem reg_other (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem array_congr {a b : Array (Word bits)}
    (same : ∀ p : Nat, (a[p]?).map Fin.val = (b[p]?).map Fin.val) : a = b := by
  apply Array.ext_getElem?
  intro p
  exact Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h) (same p)

set_option linter.unusedSimpArgs false in
private theorem run_recordPrepBody (input : Input M) (s : State M) {Q : Nat}
    (hQ : (reg s 0).val = Q) (hFit : 16 * Q < 2 ^ bits) (fits : 21 * Q ≤ workCap) :
    ∃ t, run (recordPrepBody (hi := hi) (hw := hw)).code input 6 (Phase.initial s) = some ⟨t, 6⟩ ∧
      RamTreeRecords.Build.InputAt (globalRecordBanks Q workCap fits) t ∧ t.data = s.data := by
  let I : Image := ⟨fun r => (reg s r).val, fun j => (s.data[j]?).map Fin.val⟩
  have safe : Fits workCap (recordPrepOps (bits := bits)) I := by
    simp [recordPrepOps, Fits, Op.fits, Op.eval, reg_same, reg_other, I, hQ]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ :=
    RamLayoutStraight.run_phase input s recordPrepOps ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ⟨?_, ?_, ?_⟩, array_congr out.2⟩
  all_goals
    rw [out.1]
    simp [eval, recordPrepOps, Op.eval, reg_same, reg_other, I, hQ, globalRecordBanks]
    try omega

def recordPrepPhase : Phase M :=
  readQPhase.link recordPrepBody

private theorem run_recordPrep (input : Input M) (s : State M) {Q : Nat}
    (hQword : (input.words[0]?).map Fin.val = some Q)
    (hFit : 16 * Q < 2 ^ bits) (fits : 21 * Q ≤ workCap) :
    ∃ t, run (recordPrepPhase (hi := hi) (hw := hw)).code input 9 (Phase.initial s) = some ⟨t, 9⟩ ∧
      RamTreeRecords.Build.InputAt (globalRecordBanks Q workCap fits) t ∧ t.data = s.data := by
  obtain ⟨a, ra, a0, dataA⟩ := run_readQ input s hQword
  obtain ⟨b, rb, entryB, dataB⟩ := run_recordPrepBody input a a0 hFit fits
  obtain ⟨t, _, rEq, dataEq, runEq, _, _⟩ :=
    run_linked_pair readQPhase (recordPrepBody (hi := hi) (hw := hw)).code
      (Nat.zero_lt_of_lt (recordPrepBody (hi := hi) (hw := hw)).haltFits) ra rb
  have regEq : ∀ i : Fin 15, reg t i = reg b i := by
    intro i
    have h := congrArg (fun arr => arr[i.val]?) rEq
    rw [getElem?_pos t.regs i.val (by rw [t.regs_size]; exact i.isLt),
      getElem?_pos b.regs i.val (by rw [b.regs_size]; exact i.isLt)] at h
    exact Option.some.inj h
  refine ⟨t, runEq, ?_, ?_⟩
  · constructor
    · rw [regEq 0]; exact entryB.size
    · rw [regEq 1]; exact entryB.parent
    · rw [regEq 2]; exact entryB.records
  · rw [dataEq, dataB, dataA]

private def lit (wide : 16 < 2 ^ bits) (n : Nat) (bound : n < 16) : Word bits :=
  ⟨n, Nat.lt_trans bound wide⟩

private theorem reg_setReg (I : Image) (dst r : Fin 15) (v : Nat) :
    (I.setReg dst v).reg r = if r = dst then v else I.reg r := by
  simp [Image.setReg]

private theorem cell_same (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem reg_setCell (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

private def sourceValsOps (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.constant 10 0,
   .constant 11 (lit wide 1 (by decide)),
   .add 2 0 0,
   .add 3 2 2,
   .add 4 3 3,
   .add 4 4 4,
   .subtract 5 4 2,
   .subtract 6 5 2,
   .add 6 6 11,
   .add 7 4 3,
   .subtract 7 7 0,
   .add 8 7 0,
   .add 9 8 0]

private def sourceWriteOps : List (Op bits) :=
  [.store 9 7, .add 9 9 11,
   .store 9 10, .add 9 9 11,
   .store 9 8, .add 9 9 11,
   .store 9 4, .add 9 9 11,
   .store 9 6, .add 9 9 11,
   .store 9 5, .add 1 9 11]

def sourceValsBody (wide : 16 < 2 ^ bits) : Phase M := phase (sourceValsOps wide)
def sourceWriteBody : Phase M := phase (sourceWriteOps (bits := bits))

set_option linter.unusedSimpArgs false in
private theorem run_sourceValsBody (wide : 16 < 2 ^ bits) (input : Input M) (s : State M) {Q : Nat}
    (hQ : (reg s 0).val = Q) (hFit : 21 * Q < 2 ^ bits) :
    ∃ t, run (sourceValsBody (hi := hi) (hw := hw) wide).code input 14 (Phase.initial s) = some ⟨t, 14⟩ ∧
      (reg t 0).val = Q ∧ (reg t 4).val = 16 * Q ∧ (reg t 5).val = 14 * Q ∧
      (reg t 6).val = 12 * Q + 1 ∧ (reg t 7).val = 19 * Q ∧ (reg t 8).val = 20 * Q ∧
      (reg t 9).val = 21 * Q ∧ (reg t 10).val = 0 ∧ (reg t 11).val = 1 ∧ t.data = s.data := by
  let I : Image := ⟨fun r => (reg s r).val, fun j => (s.data[j]?).map Fin.val⟩
  have safe : Fits workCap (sourceValsOps wide) I := by
    simp [sourceValsOps, lit, Fits, Op.fits, Op.eval, reg_setReg, cell_same, I, hQ]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ :=
    RamLayoutStraight.run_phase input s (sourceValsOps wide) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, array_congr out.2⟩
  all_goals
    rw [out.1]
    simp [eval, sourceValsOps, lit, Op.eval, reg_setReg, cell_same, I, hQ]
    try omega

set_option linter.unusedSimpArgs false in
private theorem run_sourceWriteBody (input : Input M) (s : State M) {Q : Nat}
    (r0 : (reg s 0).val = Q) (r4 : (reg s 4).val = 16 * Q) (r5 : (reg s 5).val = 14 * Q)
    (r6 : (reg s 6).val = 12 * Q + 1) (r7 : (reg s 7).val = 19 * Q) (r8 : (reg s 8).val = 20 * Q)
    (r9 : (reg s 9).val = 21 * Q) (r10 : (reg s 10).val = 0) (r11 : (reg s 11).val = 1)
    (hFit : 21 * Q + 6 < 2 ^ bits) (fits : 21 * Q + 6 ≤ workCap) :
    ∃ t, run (sourceWriteBody (hi := hi) (hw := hw)).code input 13 (Phase.initial s) = some ⟨t, 13⟩ ∧
      (reg t 0).val = Q ∧ (reg t 1).val = 21 * Q + 6 ∧
      RamStaticTreeFinish.SourceAddresses (globalSource Q) (21 * Q + 6) t.data ∧
      atCell t.data (21 * Q + 6 - 3) (globalSource Q).records ∧
      (∀ j, j < 21 * Q ∨ 21 * Q + 6 ≤ j → t.data[j]? = s.data[j]?) := by
  let I : Image := ⟨fun r => (reg s r).val, fun j => (s.data[j]?).map Fin.val⟩
  have safe : Fits workCap (sourceWriteOps (bits := bits)) I := by
    simp [sourceWriteOps, Fits, Op.fits, Op.eval, reg_setReg, cell_same, reg_setCell,
      I, r4, r5, r6, r7, r8, r9, r10, r11]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ :=
    RamLayoutStraight.run_phase input s (sourceWriteOps (bits := bits)) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  have cellVal (j : Nat) : (t.data[j]?).map Fin.val =
      if j = 21 * Q + 5 then some (14 * Q)
      else if j = 21 * Q + 4 then some (12 * Q + 1)
      else if j = 21 * Q + 3 then some (16 * Q)
      else if j = 21 * Q + 2 then some (20 * Q)
      else if j = 21 * Q + 1 then some 0
      else if j = 21 * Q then some (19 * Q)
      else (s.data[j]?).map Fin.val := by
    rw [out.2]
    simp [eval, sourceWriteOps, Op.eval, Image.setCell, reg_setReg, cell_same, reg_setCell,
      I, r4, r5, r6, r7, r8, r9, r10, r11]
  refine ⟨t, ran, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [out.1]
    simp [eval, sourceWriteOps, Op.eval, reg_setReg, cell_same, reg_setCell, I, r0]
  · rw [out.1]
    simp [eval, sourceWriteOps, Op.eval, reg_setReg, cell_same, reg_setCell, I, r9, r11]
  · change (t.data[21 * Q + 6 - 6]?).map Fin.val = some (19 * Q)
    rw [show 21 * Q + 6 - 6 = 21 * Q by omega, cellVal]
    simp [show 21 * Q ≠ 21 * Q + 5 by omega, show 21 * Q ≠ 21 * Q + 4 by omega,
      show 21 * Q ≠ 21 * Q + 3 by omega, show 21 * Q ≠ 21 * Q + 2 by omega,
      show 21 * Q ≠ 21 * Q + 1 by omega]
  · change (t.data[21 * Q + 6 - 5]?).map Fin.val = some 0
    rw [show 21 * Q + 6 - 5 = 21 * Q + 1 by omega, cellVal]
    simp [show 21 * Q + 1 ≠ 21 * Q + 5 by omega, show 21 * Q + 1 ≠ 21 * Q + 4 by omega,
      show 21 * Q + 1 ≠ 21 * Q + 3 by omega, show 21 * Q + 1 ≠ 21 * Q + 2 by omega]
  · change (t.data[21 * Q + 6 - 4]?).map Fin.val = some (20 * Q)
    rw [show 21 * Q + 6 - 4 = 21 * Q + 2 by omega, cellVal]
    simp [show 21 * Q + 2 ≠ 21 * Q + 5 by omega, show 21 * Q + 2 ≠ 21 * Q + 4 by omega,
      show 21 * Q + 2 ≠ 21 * Q + 3 by omega]
  · change (t.data[21 * Q + 6 - 2]?).map Fin.val = some (12 * Q + 1)
    rw [show 21 * Q + 6 - 2 = 21 * Q + 4 by omega, cellVal]
    simp [show 21 * Q + 4 ≠ 21 * Q + 5 by omega]
  · change (t.data[21 * Q + 6 - 1]?).map Fin.val = some (14 * Q)
    rw [show 21 * Q + 6 - 1 = 21 * Q + 5 by omega, cellVal]
    simp
  · change (t.data[21 * Q + 6 - 3]?).map Fin.val = some (16 * Q)
    rw [show 21 * Q + 6 - 3 = 21 * Q + 3 by omega, cellVal]
    simp [show 21 * Q + 3 ≠ 21 * Q + 5 by omega, show 21 * Q + 3 ≠ 21 * Q + 4 by omega]
  · intro j hj
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    rw [cellVal j]
    simp [show j ≠ 21 * Q + 5 by omega, show j ≠ 21 * Q + 4 by omega,
      show j ≠ 21 * Q + 3 by omega, show j ≠ 21 * Q + 2 by omega,
      show j ≠ 21 * Q + 1 by omega, show j ≠ 21 * Q by omega]

def sourceDirPhase (wide : 16 < 2 ^ bits) : Phase M :=
  readQPhase.link ((sourceValsBody wide).link sourceWriteBody)

private theorem run_sourceDir (wide : 16 < 2 ^ bits) (input : Input M) (s : State M) {Q : Nat}
    (hQword : (input.words[0]?).map Fin.val = some Q)
    (hFit : 21 * Q + 6 < 2 ^ bits) (fits : 21 * Q + 6 ≤ workCap) :
    ∃ t, run (sourceDirPhase (hi := hi) (hw := hw) wide).code input 30 (Phase.initial s) = some ⟨t, 30⟩ ∧
      (reg t 0).val = Q ∧ (reg t 1).val = 21 * Q + 6 ∧
      RamStaticTreeFinish.SourceAddresses (globalSource Q) (21 * Q + 6) t.data ∧
      atCell t.data (21 * Q + 6 - 3) (globalSource Q).records ∧
      (∀ j, j < 21 * Q ∨ 21 * Q + 6 ≤ j → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, ra, a0, dataA⟩ := run_readQ input s hQword
  obtain ⟨b, rb, b0, b4, b5, b6, b7, b8, b9, b10, b11, dataB⟩ :=
    run_sourceValsBody wide input a a0 (by omega)
  obtain ⟨c, rc, c0, c1, addrsC, recC, frameC⟩ :=
    run_sourceWriteBody input b b0 b4 b5 b6 b7 b8 b9 b10 b11 hFit fits
  obtain ⟨d, _, rD, dD, runD, _, _⟩ :=
    run_linked_pair (sourceValsBody wide) (sourceWriteBody (hi := hi) (hw := hw)).code
      (Nat.zero_lt_of_lt (sourceWriteBody (hi := hi) (hw := hw)).haltFits) rb rc
  obtain ⟨t, _, rT, dT, runT, _, _⟩ :=
    run_linked_pair readQPhase ((sourceValsBody wide).link (sourceWriteBody (hi := hi) (hw := hw))).code
      (Nat.zero_lt_of_lt ((sourceValsBody wide).link (sourceWriteBody (hi := hi) (hw := hw))).haltFits) ra runD
  have regEq : ∀ i : Fin 15, reg t i = reg c i := by
    intro i
    have h1 := congrArg (fun arr => arr[i.val]?) (rT.trans rD)
    rw [getElem?_pos t.regs i.val (by rw [t.regs_size]; exact i.isLt),
      getElem?_pos c.regs i.val (by rw [c.regs_size]; exact i.isLt)] at h1
    exact Option.some.inj h1
  have memEq : t.data = c.data := dT.trans dD
  refine ⟨t, runT, by rw [regEq 0]; exact c0, by rw [regEq 1]; exact c1, ?_, ?_, ?_⟩
  · rw [memEq]; exact addrsC
  · rw [memEq]; exact recC
  · intro j hj
    rw [memEq, frameC j hj, dataB, dataA]

end Phases

/-- Unified packed + Euler columns from `RamEulerScatter.domThenEulerPhase`. -/
structure GlobalTree11Cols {bits : Nat} (Q : Nat) (hQPos : 0 < Q)
    (parent : Fin Q → Fin Q) (depth : Fin Q → Nat) (mem : Array (Word bits)) : Prop where
  heavies : ∀ u : Fin Q, (mem[2 * Q + u.val]?).map Fin.val =
    some (match (PackedStaticLayout.build (staticInput hQPos parent depth)).packed.heavy.read u with
      | none => Q | some h => h.val)
  heads : ∀ v : Fin Q, (mem[3 * Q + v.val]?).map Fin.val =
    some ((StaticHeadSweep.tables (PackedStaticLayout.build (staticInput hQPos parent depth)).packed).head v).val
  csr0 : (mem[7 * Q]?).map Fin.val = some 0
  csrLast : (mem[8 * Q]?).map Fin.val = some (Q - 1)
  buckets : ∀ u : Fin Q, ∃ lo hi : Nat,
    (mem[7 * Q + u.val]?).map Fin.val = some lo ∧
    (mem[7 * Q + u.val + 1]?).map Fin.val = some hi ∧
    hi = lo + (bucketChildren ⟨0, hQPos⟩ parent u).length ∧
    hi ≤ Q - 1 ∧
    (∀ j : Nat, ∀ hj : j < (bucketChildren ⟨0, hQPos⟩ parent u).length,
      let c := (bucketChildren ⟨0, hQPos⟩ parent u)[j]'hj
      (mem[10 * Q + 1 + lo + j]?).map Fin.val = some c.val ∧
      (mem[8 * Q + 1 + lo + j]?).map Fin.val =
        some ((PackedStaticLayout.build (staticInput hQPos parent depth)).endpoints.entry.read c) ∧
      (mem[9 * Q + 1 + lo + j]?).map Fin.val =
        some ((PackedStaticLayout.build (staticInput hQPos parent depth)).endpoints.stop.read c)) ∧
    (∀ i j : Nat, i < j → j < hi - lo →
      ∃ ei ej : Nat,
        (mem[8 * Q + 1 + lo + i]?).map Fin.val = some ei ∧
        (mem[8 * Q + 1 + lo + j]?).map Fin.val = some ej ∧
        ei < ej)

private theorem run_domThenEuler_packed {bits inputCap workCap Q mReach : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {inStart inSrc : Nat → Nat} {input : Input (layout bits inputCap workCap hi hw)}
    (spec : DenseIncomingSpec input Q mReach inStart inSrc)
    (arena : 17 * Q ≤ workCap) (word : 17 * Q < 2 ^ bits)
    (start : State (layout bits inputCap workCap hi hw)) :
    let ten : 10 ≤ 2 ^ bits := by have := spec.qPos; omega
    ∃ t work, ∃ (parent : Fin Q → Fin Q) (depth : Fin Q → Nat),
      let root : Fin Q := ⟨0, spec.qPos⟩
      let x := staticInput spec.qPos parent depth
      let built := PackedStaticLayout.build x
      work ≤ 1016 * (Q + mReach) * L Q + 25 * Q + 19 ∧
      run (domThenEulerPhase (hi := hi) (hw := hw) ten).code input work (Phase.initial start) =
        some ⟨t, work⟩ ∧
      Digraph.ParentSpec (denseDigraph Q inStart inSrc) root parent ∧
      ValidDepthTree root parent depth ∧
      (∀ v : Fin Q, 1 ≤ v.val → (parent v).val < v.val) ∧
      (∀ v : Fin Q, (t.data[v.val]?).map Fin.val = some (parent v).val) ∧
      (∀ v : Fin Q, (t.data[Q + v.val]?).map Fin.val = some (depth v)) ∧
      (∀ v : Fin Q, (t.data[4 * Q + v.val]?).map Fin.val = some (built.endpoints.entry.read v)) ∧
      (∀ v : Fin Q, (t.data[5 * Q + v.val]?).map Fin.val = some (built.endpoints.stop.read v)) ∧
      (∀ v : Fin Q,
        built.endpoints.entry.read v < built.endpoints.stop.read v ∧
        built.endpoints.stop.read v ≤ Q ∧
        (t.data[6 * Q + built.endpoints.entry.read v]?).map Fin.val = some v.val) ∧
      (∀ v : Fin Q, (t.data[12 * Q + 1 + v.val]?).map Fin.val =
        some (enterOffset root parent depth v)) ∧
      (∀ (i : Nat) (fit : i < (eulerVisits root parent depth).length),
        (t.data[14 * Q + i]?).map Fin.val =
          some ((eulerVisits root parent depth)[i]'fit).val) ∧
      (∀ addr, addr < 11 * Q → ∃ domVal, (t.data[addr]?).map Fin.val = some domVal) ∧
      GlobalTree11Cols Q spec.qPos parent depth t.data := by
  intro ten
  let wide : 1 < 2 ^ bits := by omega
  let B := domEulerBanks spec.qPos arena word
  obtain ⟨d, _, domWork, parent, depth, bound, runDom, _, _, parentSpec, tree, _, earlier,
    parents, depths, heavies, heads, entries, stops, denseEntry, csr0, csrLast, buckets⟩ :=
    run_domSkewAndStaticTree spec arena word start
  obtain ⟨p, prep, bases, count, frameSetup⟩ :=
    run_domEulerSetup spec.qPos arena word wide input spec.word0 d
  have header : B.firstBase - 1 = 12 * Q := by change 12 * Q + 1 - 1 = 12 * Q; omega
  have unchanged (addr : Nat) (old : addr < 11 * Q) : p.data[addr]? = d.data[addr]? :=
    frameSetup _ (by rw [header]; omega)
  let x := staticInput spec.qPos parent depth
  have packed : PackedTree B x.root x.parent.read x.depth.read p.data := by
    apply PackedTree.of_packed_layout B x (staticInputOK spec.qPos tree) p.data count
    · intro v
      change (p.data[0 + v.val]?).map Fin.val = _
      rw [Nat.zero_add, unchanged _ (by have := v.isLt; omega)]
      simpa only [x, staticInput, PackedStaticLayout.read_tabulate] using parents v
    · intro v
      change (p.data[Q + v.val]?).map Fin.val = _
      rw [unchanged _ (by have := v.isLt; omega)]
      simpa only [x, staticInput, PackedStaticLayout.read_tabulate] using depths v
    · intro v
      change (p.data[4 * Q + v.val]?).map Fin.val = _
      rw [unchanged _ (by have := v.isLt; omega)]
      exact entries v
    · intro v
      change (p.data[5 * Q + v.val]?).map Fin.val = _
      rw [unchanged _ (by have := v.isLt; omega)]
      exact stops v
  have rootEq : x.root = ⟨0, spec.qPos⟩ := rfl
  have parentEq : x.parent.read = parent :=
    funext (PackedStaticLayout.read_tabulate parent)
  have depthEq : x.depth.read = depth :=
    funext (PackedStaticLayout.read_tabulate depth)
  have src : PackedTree B ⟨0, spec.qPos⟩ parent depth (Phase.initial p).data := by
    rw [Phase.initial_data, ← parentEq, ← depthEq, ← rootEq]
    exact packed
  have banks : BanksAt B (Phase.initial p) :=
    ⟨bases.euler, bases.first, bases.parent, bases.depth, bases.entry, bases.stop⟩
  obtain ⟨e, _, scatter, _, _, first, visits, frameScatter⟩ :=
    run_euler_scatter tree wide input src banks rfl
  let dPhase := RamDomAndStaticTree.domSkewAndStaticTreePhase hi hw ten
  have localRuns : PhasesExec input [dPhase, domEulerSetup wide, scatterPhase wide]
      start e (domWork + (13 + (25 * Q + 6))) :=
    PhasesExec.cons runDom (PhasesExec.cons prep (PhasesExec.single _ scatter))
  obtain ⟨t, _, _, same, runAll, _, _⟩ :=
    run_linkNonEmpty [domEulerSetup wide, scatterPhase wide] dPhase localRuns
  have pres11 : ∀ addr, addr < 11 * Q → t.data[addr]? = d.data[addr]? := by
    intro addr old
    have outside : B.outside addr :=
      ⟨Or.inl (by change addr < 14 * Q; omega), Or.inl (by change addr < 12 * Q + 1; omega)⟩
    rw [same, frameScatter addr outside, Phase.initial_data, unchanged addr old]
  refine ⟨t, domWork + (13 + (25 * Q + 6)), parent, depth, by omega, runAll, parentSpec, tree,
    earlier, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [pres11 _ (by have := v.isLt; omega)]; exact parents v
  · intro v; rw [pres11 _ (by have := v.isLt; omega)]; exact depths v
  · intro v; rw [pres11 _ (by have := v.isLt; omega)]; exact entries v
  · intro v; rw [pres11 _ (by have := v.isLt; omega)]; exact stops v
  · intro v
    rcases denseEntry v with ⟨hLt, hLe, hCell⟩
    refine ⟨hLt, hLe, ?_⟩
    rw [pres11 _ (by omega)]
    exact hCell
  · intro v; rw [same]; exact first v
  · intro i fit; rw [same]; exact visits i fit
  · intro addr hAddr
    have hD : addr < d.data.size := by
      rw [d.data_size]
      exact Nat.lt_of_lt_of_le hAddr (Nat.le_trans (by omega) arena)
    exact ⟨(d.data[addr]'hD).val, by rw [pres11 addr hAddr, getElem?_pos d.data addr hD]; rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u; rw [pres11 _ (by have := u.isLt; omega)]; exact heavies u
    · intro v; rw [pres11 _ (by have := v.isLt; omega)]; exact heads v
    · rw [pres11 _ (by have := spec.qPos; omega)]; exact csr0
    · rw [pres11 _ (by have := spec.qPos; omega)]; exact csrLast
    · intro u
      obtain ⟨lo, hi, hLo, hHi, hLen, hHiLe, hKids, hMon⟩ := buckets u
      refine ⟨lo, hi, ?_, ?_, hLen, hHiLe, ?_, ?_⟩
      · rw [pres11 _ (by have := u.isLt; omega)]; exact hLo
      · rw [pres11 _ (by have := u.isLt; omega)]; exact hHi
      · intro j hj
        obtain ⟨h1, h2, h3⟩ := hKids j hj
        refine ⟨?_, ?_, ?_⟩
        · rw [pres11 _ (by omega)]; exact h1
        · rw [pres11 _ (by omega)]; exact h2
        · rw [pres11 _ (by omega)]; exact h3
      · intro i j hij hj
        obtain ⟨ei, ej, hei, hej, hlt⟩ := hMon i j hij hj
        exact ⟨ei, ej, by rw [pres11 _ (by omega)]; exact hei,
          by rw [pres11 _ (by omega)]; exact hej, hlt⟩

/-- The full global dominator + static tree build phase (`M2a`). -/
def globalStaticTreePhase {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (wide : 16 < 2 ^ bits) : Phase (layout bits inputCap workCap hi hw) :=
  let ten : 10 ≤ 2 ^ bits := Nat.le_trans (by decide : 10 ≤ 16) (Nat.le_of_lt wide)
  let small : 1 < 2 ^ bits := Nat.lt_trans (by decide : 1 < 16) wide
  linkNonEmpty (domThenEulerPhase (hi := hi) (hw := hw) ten)
    [recordPrepPhase, RamTreeRecords.Build.build small, sourceDirPhase wide,
      RamStaticTreePacked.packedBuildPhase wide]

private theorem prefixInput_eq {bits words queryCap : Nat}
    {hi : words ≤ 2 ^ bits} {hw : queryCap ≤ 2 ^ bits}
    {d1 d2 : Array (Word bits)} (h : d1 = d2)
    (f1 : words ≤ d1.size) (f2 : words ≤ d2.size) :
    RamStaticEulerSeal.prefixInput (hi := hi) (hw := hw) d1 f1 =
      RamStaticEulerSeal.prefixInput (hi := hi) (hw := hw) d2 f2 := by
  subst h
  rfl

private theorem visits_positive {Q : Nat} (pos : 0 < Q) : 0 < tourWords Q := by
  unfold tourWords; omega

abbrev globalBanks (Q workCap : Nat) (pos : 0 < Q) (arena : globalTreeWorkCap Q ≤ workCap) :=
  banks (globalSource Q) pos (Nat.le_trans (globalTree_arena_le pos) arena)

theorem globalTree_retained_fits {bits Q workCap : Nat} (pos : 0 < Q)
    (arena : globalTreeWorkCap Q ≤ workCap) (word : globalTreeWorkCap Q < 2 ^ bits) :
    (globalBanks Q workCap pos arena).header + 12 ≤ 2 ^ bits :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (retained_le_arena (globalSource Q))
    (Nat.lt_of_le_of_lt (globalTree_arena_le pos) word))

/-- Complete `M2a` static global dominator tree build proof.
Executes in `O((Q + mReach) * L Q)` operations with peak footprint `footprint M`,
retains at most `772 * (Q + 1)` words, and yields both the `[0 .. 11*Q)` packed columns,
the 16-word `AddressWords` directory at `21*Q + 6`, and the `O(1)` LCA / LA payloads. -/
theorem run_globalStaticTree_cols {bits inputCap workCap Q mReach : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {inStart inSrc : Nat → Nat} {input : Input (layout bits inputCap workCap hi hw)}
    (spec : DenseIncomingSpec input Q mReach inStart inSrc)
    (wide : 16 < 2 ^ bits)
    (arena : globalTreeWorkCap Q ≤ workCap) (word : globalTreeWorkCap Q < 2 ^ bits)
    (start : State (layout bits inputCap workCap hi hw))
    {queryCap : Nat} (queryFit : queryCap ≤ 2 ^ bits) :
    let B := globalBanks Q workCap spec.qPos arena
    let retainedWords := B.header + 12
    ∃ t states work, ∃ (parent : Fin Q → Fin Q) (depth : Fin Q → Nat),
      let root : Fin Q := ⟨0, spec.qPos⟩
      let x := staticInput spec.qPos parent depth
      let built := PackedStaticLayout.build x
      work ≤ 23000 * ((Q + mReach) * L Q) + 200 ∧
      run (globalStaticTreePhase (hi := hi) (hw := hw) wide).code input work (Phase.initial start) =
        some ⟨t, work⟩ ∧
      SuccessfulTrace (globalStaticTreePhase (hi := hi) (hw := hw) wide).code input
        (Phase.initial start) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint (layout bits inputCap workCap hi hw) ∧
      Digraph.ParentSpec (denseDigraph Q inStart inSrc) root parent ∧
      ∃ (tree : ValidDepthTree root parent depth)
        (earlier : ∀ v : Fin Q, v ≠ root → (parent v).val < v.val),
      (∀ v : Fin Q, (t.data[v.val]?).map Fin.val = some (parent v).val) ∧
      (∀ v : Fin Q, (t.data[Q + v.val]?).map Fin.val = some (depth v)) ∧
      (∀ v : Fin Q, (t.data[4 * Q + v.val]?).map Fin.val = some (built.endpoints.entry.read v)) ∧
      (∀ v : Fin Q, (t.data[5 * Q + v.val]?).map Fin.val = some (built.endpoints.stop.read v)) ∧
      (∀ v : Fin Q,
        built.endpoints.entry.read v < built.endpoints.stop.read v ∧
        built.endpoints.stop.read v ≤ Q ∧
        (t.data[6 * Q + built.endpoints.entry.read v]?).map Fin.val = some v.val) ∧
      GlobalTree11Cols Q spec.qPos parent depth t.data ∧
      AddressWords Q (21 * Q + 6) t.data ∧
      RamStaticTreeFinish.SourceAddresses (globalSource Q) (21 * Q + 6) t.data ∧
      retainedWords ≤ globalTreeWorkCap Q ∧
      ∃ fits : retainedWords ≤ t.data.size,
        let retained := RamStaticEulerSeal.prefixInput
          (hi := globalTree_retained_fits spec.qPos arena word) (hw := queryFit) t.data fits
        Nonempty (RamLevelQuery.Payload (depth := depth) retained B.header
          (buildEulerColumns tree) (RamTreeRecords.Build.ladderOrder earlier)
          (blockWidth_pos (tourWords Q)) (visits_positive spec.qPos)) ∧
        RamStaticEulerTables.QueryPayload B.euler retained
          (fun i => depth ((buildEulerColumns tree).vertex i))
          (blockWidth_pos (tourWords Q)) (Fin.pos ((buildEulerColumns tree).first root)) ∧
        RamEulerLCA.Columns (buildEulerColumns tree) B.firstBase B.visitBase retained.words := by
  intro B retainedWords
  have pos : 0 < Q := spec.qPos
  let S := globalSource Q
  have room : (placement Q S.limit).endOfArena ≤ workCap :=
    Nat.le_trans (globalTree_arena_le pos) arena
  have fit : (placement Q S.limit).endOfArena < 2 ^ bits :=
    Nat.lt_of_le_of_lt (globalTree_arena_le pos) word
  have retainedFit : retainedWords ≤ 2 ^ bits := globalTree_retained_fits pos arena word
  have h17cap : 17 * Q ≤ workCap := Nat.le_trans (globalTreeWorkCap_ge_17Q Q) arena
  have h17word : 17 * Q < 2 ^ bits := Nat.lt_of_le_of_lt (globalTreeWorkCap_ge_17Q Q) word
  have h21cap : 21 * Q ≤ workCap := Nat.le_trans (globalTreeWorkCap_ge_21Q Q) arena
  have h21p6cap : 21 * Q + 6 ≤ workCap := by
    have h1 : (21 * Q + 6 : Nat) ≤ (placement Q (globalSource Q).limit).endOfArena := by
      dsimp [globalSource, placement]; omega
    exact Nat.le_trans h1 room
  have h21p6word : 21 * Q + 6 < 2 ^ bits := by
    have h1 : (21 * Q + 6 : Nat) ≤ (placement Q (globalSource Q).limit).endOfArena := by
      dsimp [globalSource, placement]; omega
    exact Nat.lt_of_le_of_lt h1 fit
  have h16word : 16 * Q < 2 ^ bits := by omega
  obtain ⟨s1, w1, parent, depth, hw1, rs1, pSpec, tree, earlier1,
    parents1, depths1, entries1, stops1, denseEntry1, first1, visits1, _, cols11_1⟩ :=
    run_domThenEuler_packed spec h17cap h17word start
  have earlier : ∀ v : Fin Q, v ≠ ⟨0, pos⟩ → (parent v).val < v.val := by
    intro v hv
    rcases Nat.eq_zero_or_pos v.val with h0 | hpos
    · exact absurd (Fin.ext h0) hv
    · exact earlier1 v hpos
  obtain ⟨s2, rs2, entry2, data2⟩ :=
    run_recordPrep input s1 spec.word0 h16word h21cap
  let recBanks := globalRecordBanks Q workCap h21cap
  have parents2 : RamTreeRecords.ParentAt recBanks parent s2.data := by
    intro v
    change (s2.data[0 + v.val]?).map Fin.val = some (parent v).val
    rw [Nat.zero_add, data2]
    exact parents1 v
  obtain ⟨s3, w3, _, hw3, rs3, _, _, _, ⟨F, records3, model3⟩, rows3, parents3, frame3⟩ :=
    RamTreeRecords.Build.run_build (Nat.lt_trans (by decide : 1 < 16) wide)
      input s2 recBanks tree rfl earlier entry2 parents2
  obtain ⟨s4, rs4, r0_4, r1_4, addrs4, recAt4, frame4⟩ :=
    run_sourceDir wide input s3 spec.word0 h21p6word h21p6cap
  have frame24 : ∀ j, j < 16 * Q → s4.data[j]? = s1.data[j]? := by
    intro j hj
    rw [frame4 j (Or.inl (by omega)), frame3 j (Or.inl (by change j < 16 * Q; omega)), data2]
  have addrsS4 : RamStaticTreeFinish.SourceAddresses S (21 * Q + 6) s4.data := addrs4
  have recAtS4 : atCell s4.data (21 * Q + 6 - 3) S.records := recAt4
  have cols4 : RamEulerLCA.Columns (buildEulerColumns tree) S.first S.visits s4.data := by
    constructor
    · intro v
      change (s4.data[12 * Q + 1 + v.val]?).map Fin.val = some ((buildEulerColumns tree).first v).val
      rw [frame24 _ (by have := v.isLt; omega), first1 v, buildEulerColumns_first tree v]
    · intro i
      change (s4.data[14 * Q + i.val]?).map Fin.val = some ((buildEulerColumns tree).vertex i).val
      have hiTour : i.val < 2 * Q - 1 := i.isLt
      have hiLen : i.val < (eulerVisits ⟨0, pos⟩ parent depth).length := by
        rw [eulerVisits_length tree]; exact hiTour
      rw [frame24 _ (by omega), visits1 i.val hiLen, buildEulerColumns_vertex tree i]
  let order := RamTreeRecords.Build.ladderOrder earlier
  have hRecBase : recBanks.records = 16 * Q := rfl
  have hRankBase : recBanks.rank = 19 * Q := by
    dsimp [recBanks, globalRecordBanks, RamTreeRecords.Banks.rank]; omega
  have hDepthBase : recBanks.depth = 20 * Q := by
    dsimp [recBanks, globalRecordBanks, RamTreeRecords.Banks.depth, RamTreeRecords.Banks.rank]; omega
  have ladder4 : RamLadder.TreeAt (ladderBanks S room) ⟨0, pos⟩ parent depth order s4.data := by
    constructor
    · intro v
      change atCell s4.data (19 * Q + v.val) v.val
      unfold atCell
      rw [frame4 _ (Or.inl (by have := v.isLt; omega)), ← hRankBase]
      exact (rows3 v).rank
    · intro v
      change atCell s4.data (0 + v.val) (parent v).val
      unfold atCell
      rw [frame4 _ (Or.inl (by have := v.isLt; omega))]
      exact parents3 v
    · intro v
      change atCell s4.data (20 * Q + v.val) (depth v)
      unfold atCell
      rw [frame4 _ (Or.inl (by have := v.isLt; omega)), ← hDepthBase]
      exact (rows3 v).depth
  have records4 : Records S.records F s4.data := by
    refine ⟨records3.valid, by rw [s4.data_size, ← s3.data_size]; exact records3.fit, ?_, ?_, ?_⟩
    all_goals
      intro j fitJ
      have countF := model3.size
      change j < F.size at fitJ
      rw [show S.records = 16 * Q from rfl, frame4 _ (Or.inl (by omega)), ← hRecBase]
    · exact records3.parent j fitJ
    · exact records3.depth j fitJ
    · exact records3.jump j fitJ
  have sources4 : RamEulerTableBuild.SourcesAt S (21 * Q + 6) s4.data :=
    ⟨by omega, by dsimp [S, globalSource, tourWords]; omega, by dsimp [S, globalSource]; omega,
      addrs4.visits, addrs4.depth⟩
  obtain ⟨s5, w5, _, hw5, rs5, _, _, frame5, addrWords5, fits5, payload5, query5, cols5⟩ :=
    RamStaticTreePacked.run_fromPacked wide input s4 S pos rfl room fit r0_4 r1_4
      sources4 (globalSource_bounds Q) addrsS4 recAtS4 (buildEulerColumns tree) order tree F model3
      records4 cols4 ladder4 queryFit
  -- Link all phases on the same ROM
  have tailExec : PhasesExec input
      [recordPrepPhase, RamTreeRecords.Build.build (Nat.lt_trans (by decide : 1 < 16) wide),
        sourceDirPhase wide, RamStaticTreePacked.packedBuildPhase wide]
      s1 s5 (9 + (w3 + (30 + w5))) :=
    PhasesExec.cons rs2 (PhasesExec.cons rs3 (PhasesExec.cons rs4 (PhasesExec.single _ rs5)))
  let ten : 10 ≤ 2 ^ bits := Nat.le_trans (by decide : 10 ≤ 16) (Nat.le_of_lt wide)
  let domP := domThenEulerPhase (hi := hi) (hw := hw) ten
  have allRuns : PhasesExec input
      [domP, recordPrepPhase, RamTreeRecords.Build.build (Nat.lt_trans (by decide : 1 < 16) wide),
        sourceDirPhase wide, RamStaticTreePacked.packedBuildPhase wide]
      start s5 (w1 + (9 + (w3 + (30 + w5)))) :=
    PhasesExec.cons rs1 tailExec
  obtain ⟨t, states, _, sameMem, ran, trace, peak⟩ :=
    run_linkNonEmpty _ domP allRuns
  have pres11 : ∀ addr, addr < 11 * Q → t.data[addr]? = s1.data[addr]? := by
    intro addr hAddr
    rw [sameMem, frame5 addr (by omega), frame24 addr (by omega)]
  have hLQ : 1 ≤ L Q := OracleContract.one_le_L Q
  have hQleSum : Q ≤ Q + mReach := Nat.le_add_right Q mReach
  have hQLQ : Q ≤ (Q + mReach) * L Q :=
    Nat.le_trans hQleSum (Nat.le_mul_of_pos_right _ hLQ)
  have hQL : Q * L Q ≤ (Q + mReach) * L Q := Nat.mul_le_mul_right (L Q) hQleSum
  have h25 : 25 * Q ≤ 25 * ((Q + mReach) * L Q) := Nat.mul_le_mul_left 25 hQLQ
  have h51 : 51 * (Q - 1) ≤ 51 * ((Q + mReach) * L Q) :=
    Nat.le_trans (Nat.mul_le_mul_left 51 (Nat.sub_le Q 1)) (Nat.mul_le_mul_left 51 hQLQ)
  have hw1' : w1 ≤ 1016 * ((Q + mReach) * L Q) + 25 * Q + 19 := by
    simpa only [Nat.mul_assoc] using hw1
  have totalWork : w1 + (9 + (w3 + (30 + w5))) ≤ 23000 * ((Q + mReach) * L Q) + 200 := by
    omega
  refine ⟨t, states, w1 + (9 + (w3 + (30 + w5))), parent, depth, totalWork, ran, trace, peak,
    pSpec, tree, earlier, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, globalTree_retained_le pos, ?_⟩
  · intro v; rw [pres11 _ (by have := v.isLt; omega)]; exact parents1 v
  · intro v; rw [pres11 _ (by have := v.isLt; omega)]; exact depths1 v
  · intro v; rw [pres11 _ (by have := v.isLt; omega)]; exact entries1 v
  · intro v; rw [pres11 _ (by have := v.isLt; omega)]; exact stops1 v
  · intro v
    rcases denseEntry1 v with ⟨hLt, hLe, hCell⟩
    refine ⟨hLt, hLe, ?_⟩
    rw [pres11 _ (by omega)]
    exact hCell
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u; rw [pres11 _ (by have := u.isLt; omega)]; exact cols11_1.heavies u
    · intro v; rw [pres11 _ (by have := v.isLt; omega)]; exact cols11_1.heads v
    · rw [pres11 _ (by omega)]; exact cols11_1.csr0
    · rw [pres11 _ (by omega)]; exact cols11_1.csrLast
    · intro u
      obtain ⟨lo, hi, hLo, hHi, hLen, hHiLe, hKids, hMon⟩ := cols11_1.buckets u
      refine ⟨lo, hi, ?_, ?_, hLen, hHiLe, ?_, ?_⟩
      · rw [pres11 _ (by have := u.isLt; omega)]; exact hLo
      · rw [pres11 _ (by have := u.isLt; omega)]; exact hHi
      · intro j hj
        obtain ⟨h1, h2, h3⟩ := hKids j hj
        refine ⟨?_, ?_, ?_⟩
        · rw [pres11 _ (by omega)]; exact h1
        · rw [pres11 _ (by omega)]; exact h2
        · rw [pres11 _ (by omega)]; exact h3
      · intro i j hij hj
        obtain ⟨ei, ej, hei, hej, hlt⟩ := hMon i j hij hj
        exact ⟨ei, ej, by rw [pres11 _ (by omega)]; exact hei,
          by rw [pres11 _ (by omega)]; exact hej, hlt⟩
  · rwa [sameMem]
  · rw [sameMem]
    exact ⟨by unfold atCell; rw [frame5 _ (by omega)]; exact addrs4.rank,
      by unfold atCell; rw [frame5 _ (by omega)]; exact addrs4.parent,
      by unfold atCell; rw [frame5 _ (by omega)]; exact addrs4.depth,
      by unfold atCell; rw [frame5 _ (by omega)]; exact addrs4.first,
      by unfold atCell; rw [frame5 _ (by omega)]; exact addrs4.visits⟩
  · refine ⟨by rw [sameMem]; exact fits5, ?_⟩
    have hPref := prefixInput_eq (hi := retainedFit) (hw := queryFit) sameMem
      (by rw [sameMem]; exact fits5) fits5
    rw [hPref]
    exact And.intro payload5 (And.intro query5 cols5)

theorem run_globalStaticTree {bits inputCap workCap Q mReach : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {inStart inSrc : Nat → Nat} {input : Input (layout bits inputCap workCap hi hw)}
    (spec : DenseIncomingSpec input Q mReach inStart inSrc)
    (wide : 16 < 2 ^ bits)
    (arena : globalTreeWorkCap Q ≤ workCap) (word : globalTreeWorkCap Q < 2 ^ bits)
    (start : State (layout bits inputCap workCap hi hw))
    {queryCap : Nat} (queryFit : queryCap ≤ 2 ^ bits) :
    let B := globalBanks Q workCap spec.qPos arena
    let retainedWords := B.header + 12
    ∃ t states work, ∃ (parent : Fin Q → Fin Q) (depth : Fin Q → Nat),
      let root : Fin Q := ⟨0, spec.qPos⟩
      let x := staticInput spec.qPos parent depth
      let built := PackedStaticLayout.build x
      work ≤ 23000 * ((Q + mReach) * L Q) + 200 ∧
      run (globalStaticTreePhase (hi := hi) (hw := hw) wide).code input work (Phase.initial start) =
        some ⟨t, work⟩ ∧
      SuccessfulTrace (globalStaticTreePhase (hi := hi) (hw := hw) wide).code input
        (Phase.initial start) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint (layout bits inputCap workCap hi hw) ∧
      Digraph.ParentSpec (denseDigraph Q inStart inSrc) root parent ∧
      ∃ (tree : ValidDepthTree root parent depth)
        (earlier : ∀ v : Fin Q, v ≠ root → (parent v).val < v.val),
      (∀ v : Fin Q, (t.data[v.val]?).map Fin.val = some (parent v).val) ∧
      (∀ v : Fin Q, (t.data[Q + v.val]?).map Fin.val = some (depth v)) ∧
      (∀ v : Fin Q, (t.data[4 * Q + v.val]?).map Fin.val = some (built.endpoints.entry.read v)) ∧
      (∀ v : Fin Q, (t.data[5 * Q + v.val]?).map Fin.val = some (built.endpoints.stop.read v)) ∧
      (∀ v : Fin Q,
        built.endpoints.entry.read v < built.endpoints.stop.read v ∧
        built.endpoints.stop.read v ≤ Q ∧
        (t.data[6 * Q + built.endpoints.entry.read v]?).map Fin.val = some v.val) ∧
      AddressWords Q (21 * Q + 6) t.data ∧
      RamStaticTreeFinish.SourceAddresses (globalSource Q) (21 * Q + 6) t.data ∧
      retainedWords ≤ globalTreeWorkCap Q ∧
      ∃ fits : retainedWords ≤ t.data.size,
        let retained := RamStaticEulerSeal.prefixInput
          (hi := globalTree_retained_fits spec.qPos arena word) (hw := queryFit) t.data fits
        Nonempty (RamLevelQuery.Payload (depth := depth) retained B.header
          (buildEulerColumns tree) (RamTreeRecords.Build.ladderOrder earlier)
          (blockWidth_pos (tourWords Q)) (visits_positive spec.qPos)) ∧
        RamStaticEulerTables.QueryPayload B.euler retained
          (fun i => depth ((buildEulerColumns tree).vertex i))
          (blockWidth_pos (tourWords Q)) (Fin.pos ((buildEulerColumns tree).first root)) ∧
        RamEulerLCA.Columns (buildEulerColumns tree) B.firstBase B.visitBase retained.words := by
  obtain ⟨t, states, work, parent, depth, wLe, hRun, hTr, hPk, hPar, tree, earlier,
    p1, p2, p3, p4, p5, _, addrs, srcs, retLe, rest⟩ :=
    run_globalStaticTree_cols spec wide arena word start queryFit
  exact ⟨t, states, work, parent, depth, wLe, hRun, hTr, hPk, hPar, tree, earlier,
    p1, p2, p3, p4, p5, addrs, srcs, retLe, rest⟩

end PaperB.StaticLookup.RamGlobalStaticTree
