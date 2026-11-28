module

public import PaperB.RamLevelTableBuild

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace PaperB.StaticLookup.RamJumpTableBuild

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamStaticTreeBanks (placement)
open RamTreeLayoutInit (Initialized controlBase directoryWords)
open RamLayoutStraight (Op Image Fits eval phase)

variable {bits inputCap workCap N base : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def small (wide : 16 < 2 ^ bits) (n : Nat) (small : n < 16) : Word bits :=
  ⟨n, Nat.lt_trans small wide⟩

private def field (wide : 16 < 2 ^ bits) (slot : Nat) (valid : slot < 16) (dest : Fin 15) : List (Op bits) :=
  [.constant 7 (small wide slot valid), .add 7 1 7, .read dest 7]

/-- Recover the directory before the jump scan reuses its first control
    word. Save a backlink in the last, now dead, level-control word. -/
private def resumeOps (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.constant 7 (small wide 5 (by decide)), .add 7 14 7, .read 1 7,
    .constant 7 (small wide 4 (by decide)), .add 7 14 7, .store 7 1] ++
  field wide 8 (by decide) 2 ++ field wide 9 (by decide) 0 ++ [.subtract 0 0 2]

def resumePhase (wide : 16 < 2 ^ bits) : Phase M := phase (resumeOps wide)

private theorem reg_same (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem reg_other (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem cell_same (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem reg_store (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

private theorem cell_store (I : Image) (a v : Nat) :
    (I.setCell a v).cell a = some v := by simp [Image.setCell]

private theorem cell_other (I : Image) (a v b : Nat) (ne : b ≠ a) :
    (I.setCell a v).cell b = I.cell b := by simp [Image.setCell, ne]

set_option linter.unusedSimpArgs false in
theorem run_resume (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (address : (reg s 14).val = (placement N (base + directoryWords)).levelControl)
    (initialized : Initialized N base s.data)
    (resume : atCell s.data (placement N (base + directoryWords)).jumpControl base)
    (room : (placement N (base + directoryWords)).endOfArena ≤ workCap)
    (fit : (placement N (base + directoryWords)).endOfArena < 2 ^ bits) :
    let P := placement N (base + directoryWords)
    ∃ t, run (resumePhase wide).code input 14 (Phase.initial s) = some ⟨t, 14⟩ ∧
      (reg t 0).val = N ∧ (reg t 1).val = base ∧
      atCell t.data (P.levelControl + 4) base ∧
      (∀ a, a ≠ P.levelControl + 4 → t.data[a]? = s.data[a]?) := by
  intro P
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have field₀ : I.reg 14 = P.levelControl := address
  have saved : I.cell (P.levelControl + 5) = some base := resume
  have log₀ : I.cell (base + 8) = some P.log := initialized.addresses ⟨8, by decide⟩
  have header₀ : I.cell (base + 9) = some P.header := initialized.addresses ⟨9, by decide⟩
  have logApart : base + 8 ≠ P.levelControl + 4 := by dsimp [P, placement, directoryWords]; omega
  have headerApart : base + 9 ≠ P.levelControl + 4 := by dsimp [P, placement, directoryWords]; omega
  have count : P.header - P.log = N := Nat.add_sub_cancel_left _ _
  have endRoom : P.endOfArena ≤ workCap := room
  have endFit : P.endOfArena < 2 ^ bits := fit
  have ctlBound : P.levelControl + 5 < P.endOfArena := by dsimp [P, placement]; omega
  have dirBound : base + 14 < P.endOfArena := by dsimp [P, placement, directoryWords]; omega
  have logOrder : P.log ≤ P.header := by dsimp [P, placement]; omega
  have safe : Fits workCap (resumeOps wide) I := by
    simp (disch := decide) only [resumeOps, field, small, List.cons_append, List.nil_append,
      Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same, Fin.val_mk, reg_store, cell_other,
      field₀, saved, log₀, header₀, logApart, headerApart, Option.isSome_some,
      Option.getD_some, true_and, and_true]
    rw [cell_other _ _ _ _ logApart, cell_other _ _ _ _ headerApart]
    simp only [cell_same, log₀, header₀, Option.isSome_some, Option.getD_some, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, built⟩ := RamLayoutStraight.run_phase input s (resumeOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ?_, ?_, ?_, ?_⟩
  · rw [built.1]
    simp (disch := decide) only [eval, resumeOps, field, small, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil, Op.eval, reg_same, reg_other, cell_same, reg_store, cell_other,
      Fin.val_mk, field₀, saved, Option.getD_some]
    rw [cell_other _ _ _ _ headerApart, cell_other _ _ _ _ logApart]
    simpa only [cell_same, header₀, log₀, Option.getD_some] using count
  · rw [built.1]
    simp (disch := decide) only [eval, resumeOps, field, small, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil, Op.eval, reg_same, reg_other, cell_same, reg_store,
      Fin.val_mk, field₀, saved, Option.getD_some]
    rfl
  · change (t.data[P.levelControl + 4]?).map Fin.val = _
    rw [built.2]
    simp (disch := decide) only [eval, resumeOps, field, small, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil, Op.eval, reg_same, reg_other, cell_same, reg_store, cell_store,
      Fin.val_mk, field₀, saved, Option.getD_some]
  · intro a apart
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    rw [built.2]
    simp (disch := decide) only [eval, resumeOps, field, small, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil, Op.eval, reg_same, reg_other, cell_same, reg_store, cell_other,
      Fin.val_mk, field₀, saved, Option.getD_some]
    rw [cell_other _ _ _ _ apart]
    rfl

private def jumpOps (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.copy 10 2, .copy 2 3, .copy 3 5] ++
  field wide 6 (by decide) 5 ++ field wide 7 (by decide) 6 ++ field wide 14 (by decide) 4 ++
  [.constant 7 (small wide 3 (by decide)), .subtract 7 1 7, .read 11 7,
    .constant 7 (small wide 1 (by decide)), .add 12 11 7, .add 13 12 7,
    .subtract 7 1 7, .read 0 7, .add 1 0 10, .constant 7 0]

def jumpSetup (wide : 16 < 2 ^ bits) : Phase M := phase (jumpOps wide)

open OracleContract (L)
open RamStaticTreeBanks (Source tourWords)
local notation "E" => tourWords N
local notation "W" => blockWidth E

structure JumpSetupAt (S : Source N) (s : State M) : Prop where
  visits : (reg s 0).val = S.visits
  visitEnd : (reg s 1).val = S.visits + E
  width : (reg s 2).val = W
  slots : (reg s 3).val = L E
  control : (reg s 4).val = (placement N S.limit).jumpControl
  directory : (reg s 5).val = (placement N S.limit).jumpDir
  rows : (reg s 6).val = (placement N S.limit).jumpRows
  zero : (reg s 7).val = 0
  records : (reg s 11).val = S.records
  recordsDepth : (reg s 12).val = S.records + 1
  recordsJump : (reg s 13).val = S.records + 2

set_option linter.unusedSimpArgs false in
theorem run_jumpSetup (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (baseFit : 6 ≤ base) (uses : S.limit = base + directoryWords)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    (dir : (reg s 1).val = base) (measure : RamTreeDimensions.Measured N s)
    (initialized : Initialized N base s.data)
    (recordsAt : atCell s.data (base - 3) S.records)
    (visitsAt : atCell s.data (base - 1) S.visits) :
    ∃ t, run (jumpSetup wide).code input 23 (Phase.initial s) = some ⟨t, 23⟩ ∧
      JumpSetupAt S t ∧ t.data = s.data := by
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  let P := placement N S.limit
  have iBase : I.reg 1 = base := dir
  have iLength : I.reg 2 = E := measure.length
  have iWidth : I.reg 3 = W := measure.width
  have iSlots : I.reg 5 = L E := measure.slots
  have aDir : I.cell (base + 6) = some P.jumpDir := by
    dsimp [P]; rw [uses]; exact initialized.addresses ⟨6, by decide⟩
  have aRows : I.cell (base + 7) = some P.jumpRows := by
    dsimp [P]; rw [uses]; exact initialized.addresses ⟨7, by decide⟩
  have aCtl : I.cell (base + 14) = some P.jumpControl := by
    dsimp [P]; rw [uses]; exact initialized.addresses ⟨14, by decide⟩
  have aRecs : I.cell (base - 3) = some S.records := recordsAt
  have aTour : I.cell (base - 1) = some S.visits := visitsAt
  have recFit := S.recordsFit
  have visitFit := S.visitsFit
  have safe : Fits workCap (jumpOps wide) I := by
    simp (disch := decide) only [jumpOps, field, small, List.cons_append, List.nil_append,
      Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same, Fin.val_mk, iBase, iLength,
      iWidth, iSlots, aDir, aRows, aCtl, aRecs, aTour, Option.isSome_some, Option.getD_some,
      true_and, and_true, Fin.val_zero]
    dsimp [directoryWords, placement, tourWords, P] at uses room fit visitFit ⊢
    omega
  obtain ⟨t, _, ran, _, _, built⟩ := RamLayoutStraight.run_phase input s (jumpOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ?_, ?_⟩
  · constructor <;> rw [built.1] <;>
      simp (disch := decide) only [eval, jumpOps, field, small, List.cons_append, List.nil_append,
        List.foldl_cons, List.foldl_nil, Op.eval, reg_same, reg_other, cell_same, Fin.val_mk,
        iBase, iLength, iWidth, iSlots, aDir, aRows, aCtl, aRecs, aTour, Fin.val_zero,
        Option.getD_some, Nat.add_assoc] <;> try rfl
  · apply Array.ext_getElem?
    intro a
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    exact built.2 a

open RamStaticTreeBanks (banks)
open RamForestProgram.DepthSeek (Records)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
local notation "K" => blockCount E W

private theorem tour_positive (pos : 0 < N) : 0 < E := by unfold tourWords; omega

private def dimensionPhase (wide : 16 < 2 ^ bits) : Phase M :=
  pipelinePhase (RamTreeDimensions.phases (by omega))

def phases (wide : 16 < 2 ^ bits) : List (Phase M) :=
  [resumePhase wide, dimensionPhase wide, jumpSetup wide, SampledJumpTable.buildPhase (by omega)]

/-- Data needed after the jump sweep. The cursor refers to the last slot
    of the level control record, just before the returned jump control. -/
structure Completed (S : Source N) (pos : 0 < N)
    (room : (placement N S.limit).endOfArena ≤ workCap) (base : Nat)
    (F : JumpForest) (vertices : Fin E → Fin N) (data : Array (Word bits)) : Prop where
  jumps : SampledJumpTable.Completed (banks S pos room).jumps
    (tour_positive pos) (blockWidth_pos E) F vertices K data
  directory : Initialized N base data
  resume : atCell data ((placement N S.limit).levelControl + 4) base

/-- Starting at the actual output register of the level microtable,
    build all sampled jump rows. Only the two jump banks and scratch
    controls change, leaving the earlier static data in place. -/
theorem run_afterLevel (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    (baseFit : 6 ≤ base) (recordsAt : atCell s.data (base - 3) S.records)
    (visitsAt : atCell s.data (base - 1) S.visits)
    (F : JumpForest) (size : F.size = N) (vertices : Fin E → Fin N)
    (visits : SampledJumpTable.TourCells (banks S pos room).jumps vertices s.data)
    (records : Records S.records F s.data)
    (desc : (reg s 14).val = (placement N S.limit).levelControl)
    (initialized : Initialized N base s.data)
    (resume : atCell s.data (placement N S.limit).jumpControl base) :
    let P := placement N S.limit
    ∃ t work states, work ≤ 9 * (E + 1) * (60 * L N + 46) + 24 * N + 82 ∧
      run (pipeline (phases (hi := hi) (hw := hw) wide)) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (pipeline (phases (hi := hi) (hw := hw) wide)) input (Phase.initial s) states
        ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Completed S pos room base F vertices t.data ∧ (reg t 4).val = P.jumpControl ∧
      (∀ a, a < P.jumpDir ∨ (P.log ≤ a ∧ a < P.header) → t.data[a]? = s.data[a]?) := by
  intro P
  let B := (banks S pos room).jumps
  have coord : placement N (base + directoryWords) = P := congrArg (placement N) uses.symm
  have cap : (placement N (base + directoryWords)).endOfArena ≤ workCap := by rwa [coord]
  have fits : (placement N (base + directoryWords)).endOfArena < 2 ^ bits := by rwa [coord]
  obtain ⟨a, runA, countA, baseA, savedA, frameA⟩ := run_resume wide input s
    (by rwa [coord]) initialized (by rwa [coord]) cap fits
  rw [coord] at savedA frameA
  have measureFit : 2 * N + 1 < 2 ^ bits := by dsimp [P, placement, tourWords] at fit; omega
  obtain ⟨b, measureWork, _, measureCost, runB, _, _, measured, _, baseB, frameB⟩ :=
    RamTreeDimensions.run_dimensions (by omega) input a pos countA measureFit
  have measureRun : run (dimensionPhase (hi := hi) (hw := hw) wide).code input measureWork
      (Phase.initial a) = some ⟨b, measureWork⟩ := by
    simpa only [dimensionPhase, pipelinePhase_code] using runB
  have before (x : Nat) (early : x < P.jumpDir) : b.data[x]? = s.data[x]? := by
    rw [frameB, frameA x (by dsimp [P, placement] at early ⊢; omega)]
  have dirBefore : base + directoryWords ≤ P.jumpDir := by dsimp [P, placement]; omega
  have controlBefore : controlBase N (base + directoryWords) + 7 ≤ P.jumpDir := by
    change (base + directoryWords + 2 * E + 4 * K) + 7 ≤ _
    dsimp [P, placement]
    omega
  have initB : Initialized N base b.data := by
    constructor
    · intro i
      rw [before _ (by have := i.isLt; omega)]
      exact initialized.addresses i
    · intro i
      rw [before _ (by have := i.isLt; omega)]
      exact initialized.controls i
  obtain ⟨c, runC, prepared, frameC⟩ := run_jumpSetup wide input b S pos baseFit uses room fit
    ((congrArg Fin.val baseB).trans baseA) measured initB
    (by unfold atCell; rw [before _ (by omega)]; exact recordsAt)
    (by unfold atCell; rw [before _ (by omega)]; exact visitsAt)
  have beforeC (x : Nat) (early : x < P.jumpDir) : c.data[x]? = s.data[x]? := by
    rw [frameC, before x early]
  have sourceBefore : S.limit ≤ P.jumpDir := by dsimp [P, placement]; omega
  have packRecords : Records B.records F c.data := by
    have limit : S.records + 3 * N ≤ S.limit := S.recordsFit
    refine ⟨records.valid, ?_, ?_, ?_, ?_⟩
    · rw [c.data_size, ← s.data_size]
      exact records.fit
    · intro j h
      rw [beforeC _ (by change S.records + 3 * j < P.jumpDir; omega)]
      exact records.parent j h
    · intro j h
      rw [beforeC _ (by change S.records + 1 + 3 * j < P.jumpDir; omega)]
      exact records.depth j h
    · intro j h
      rw [beforeC _ (by change S.records + 2 + 3 * j < P.jumpDir; omega)]
      exact records.jump j h
  have tour : SampledJumpTable.TourCells B vertices c.data := by
    intro i
    have limit := S.visitsFit
    have bound := i.isLt
    rw [beforeC _ (by change S.visits + i.val < P.jumpDir; omega)]
    exact visits i
  have wordBound : N + 2 ≤ 2 ^ L N := by
    unfold L
    exact Nat.succ_le_of_lt (Nat.lt_log2_self (n := N + 1))
  have inserted : F.numInserted ≤ N := by
    change F.size - 1 ≤ N
    omega
  obtain ⟨d, _, jumpWork, jumpCost, runD, _, _, sampled, ctrl, frameD⟩ :=
    SampledJumpTable.run_buildPhase (B := B) (by omega) input c F size (tour_positive pos)
      (blockWidth_pos E) vertices prepared.records prepared.recordsDepth prepared.recordsJump
      prepared.zero prepared.control prepared.rows prepared.visits prepared.visitEnd prepared.width
      prepared.slots prepared.directory tour packRecords (RamStaticTreeBanks.word_dimensions pos fit).2.1
      (L N) inserted wordBound
  let work := 14 + (measureWork + (23 + (jumpWork + 1)))
  have execution : PhasesRun input (phases wide) s (Phase.initial d) work :=
    .cons runA (.cons measureRun (.cons runC (.cons runD .nil)))
  obtain ⟨t, states, finalRegs, finalMemory, ran, trace, peak⟩ := run_pipeline execution
  have finalCost := Nat.le_trans jumpCost (SampledJumpTable.build_work_bound E (L N))
  have same (addr : Nat) (safe : addr < P.jumpDir ∨ (P.log ≤ addr ∧ addr < P.header)) :
      t.data[addr]? = s.data[addr]? := by
    have window : (addr < P.jumpDir ∨ P.jumpDir + K ≤ addr) ∧
        (addr < P.jumpRows ∨ P.jumpRows + K * L E + 1 ≤ addr) ∧ addr < P.jumpControl := by
      dsimp [P, placement]
      dsimp [P, placement] at safe
      rcases safe with before | logs <;> omega
    have notSaved : addr ≠ P.levelControl + 4 := by
      dsimp [P, placement] at safe ⊢
      rcases safe with before | logs <;> omega
    rw [finalMemory, Phase.initial_data, frameD addr
      ⟨window.1, window.2.1, by change addr ≠ P.jumpControl; omega,
        by change addr ≠ P.jumpControl + 4; omega⟩ (Or.inl window.2.2),
      frameC, frameB, frameA addr notSaved]
  refine ⟨t, work, states, by dsimp only [work]; omega, ran, trace, peak,
    ⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_, same⟩
  · rw [finalMemory, Phase.initial_data]
    exact sampled
  · intro i
    rw [same _ (Or.inl (by have := i.isLt; omega))]
    exact initialized.addresses i
  · intro i
    rw [same _ (Or.inl (by have := i.isLt; omega))]
    exact initialized.controls i
  · have afterRows : P.jumpRows + K * L E + 1 ≤ P.levelControl + 4 := by
      dsimp [P, placement]
      omega
    have afterDir : P.jumpDir + K ≤ P.levelControl + 4 := by dsimp [P, placement]; omega
    have control : P.jumpControl = P.levelControl + 5 := rfl
    unfold atCell
    rw [finalMemory, Phase.initial_data, frameD _
      ⟨Or.inr afterDir, Or.inr afterRows, by change _ ≠ P.jumpControl; omega,
        by change _ ≠ P.jumpControl + 4; omega⟩ (Or.inl (by change _ < P.jumpControl; omega)),
      frameC, frameB]
    exact savedA
  · exact (congrArg Fin.val (MicroTableBuild.linked_register_eq finalRegs 4)).trans ctrl

/-- Move the level table to a later state using equality of the actual
    cells consulted by the reader. The scratch descriptor is disposable. -/
theorem preserveMicroTable {width cap : Nat}
    {T : MicroLevel.TableBuild.Banks width cap} {old data : Array (Word bits)}
    (micro : MicroLevel.TableBuild.Completed T (2 ^ width) old)
    (frame : ∀ a < T.base + MicroLevel.Ram.payloadWords width, data[a]? = old[a]?) :
    MicroLevel.TableBuild.Completed T (2 ^ width) data := by
  have shapeEnd (c : Fin (2 ^ width)) :
      MicroLevel.Ram.shapeStart T.base width c.val + MicroLevel.Ram.shapeWords width ≤
        T.base + MicroLevel.Ram.payloadWords width := by
    have bound := Nat.mul_le_mul_right (MicroLevel.Ram.shapeWords width) (Nat.succ_le_of_lt c.isLt)
    rw [Nat.succ_mul] at bound
    unfold MicroLevel.Ram.shapeStart MicroLevel.Ram.payloadWords
    omega
  constructor
  · intro c valid
    rw [frame _ (by unfold MicroLevel.Ram.payloadWords; omega)]
    exact micro.pointer c valid
  · intro c valid
    have stop := shapeEnd c
    constructor
    · intro i
      have below := i.isLt
      rw [frame _ (by
        change MicroLevel.Ram.shapeStart T.base width c.val + i.val < _
        unfold MicroLevel.Ram.shapeWords at stop
        omega)]
      exact (micro.shape c valid).directory i
    · intro i j
      have last := Nat.mul_le_mul_right width (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at last
      have col := j.isLt
      rw [frame _ (by
        change (T.shape c).answerRow i.val + j.val < _
        unfold MicroLevel.ShapeSweep.ShapeBanks.answerRow
        change MicroLevel.Ram.shapeStart T.base width c.val + MicroLevel.Ram.levels width +
          i.val * width + j.val < _
        unfold MicroLevel.Ram.shapeWords at stop
        omega)]
      exact (micro.shape c valid).answer i j

structure Tables (S : Source N) (pos : 0 < N)
    (room : (placement N S.limit).endOfArena ≤ workCap) (base : Nat)
    (F : JumpForest) (vertices : Fin E → Fin N) (values : Fin E → Nat)
    (data : Array (Word bits)) : Prop where
  sampled : Completed S pos room base F vertices data
  euler : RamStaticEulerTables.Filled (banks S pos room).euler values
    (blockWidth_pos E) (tour_positive pos) data
  micro : MicroLevel.TableBuild.Completed (banks S pos room).micro (2 ^ W) data
  logs : ∀ d < N, atCell data ((placement N S.limit).log + d) d.log2

def buildPhase (wide : 16 < 2 ^ bits) : Phase M :=
  (RamLevelTableBuild.buildPhase wide).link (pipelinePhase (phases wide))

/-- The actual level worker and sampled-jump worker share one execution.
    Previously completed Euler, log and microtable semantics survive the
    jump writes, and the next worker reads its address from the arena. -/
theorem run_build (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords)
    (room : (placement N S.limit).endOfArena ≤ workCap) (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    (n : (reg s 0).val = N) (directory : (reg s 1).val = base)
    (dims : RamTreeDimensions.Measured N s) (sizes : RamTreeTableSizes.Sized N s)
    (source : RamEulerTableBuild.SourcesAt S base s.data)
    (recLimit : S.records + 3 * N ≤ base) (recordsAt : atCell s.data (base - 3) S.records)
    (F : JumpForest) (size : F.size = N) (records : Records S.records F s.data)
    (vertices : Fin E → Fin N) (depth : Fin N → Nat)
    (visits : ∀ i : Fin E, atCell s.data (S.visits + i.val) (vertices i).val)
    (depths : ∀ v : Fin N, atCell s.data (S.depth + v.val) (depth v)) :
    ∃ t work states, work ≤ 21000 * (N * L N) ∧
      run (buildPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Tables S pos room base F vertices (fun i => depth (vertices i)) t.data ∧
      (reg t 4).val = (placement N S.limit).jumpControl ∧
      (∀ a < base, t.data[a]? = s.data[a]?) := by
  let P := placement N S.limit
  let first := RamLevelTableBuild.buildPhase (hi := hi) (hw := hw) wide
  let suffix := pipelinePhase (phases (hi := hi) (hw := hw) wide)
  obtain ⟨a, levelWork, _, levelCost, levelRun, _, _, level, desc, sourceFrame⟩ :=
    RamLevelTableBuild.run_build wide input s S pos uses room fit n directory dims sizes
      source vertices depth visits depths
  have recordsA : Records S.records F a.data := by
    refine ⟨records.valid, by rw [a.data_size, ← s.data_size]; exact records.fit, ?_, ?_, ?_⟩
    · intro j h
      rw [sourceFrame _ (by omega)]
      exact records.parent j h
    · intro j h
      rw [sourceFrame _ (by omega)]
      exact records.depth j h
    · intro j h
      rw [sourceFrame _ (by omega)]
      exact records.jump j h
  have tourA : SampledJumpTable.TourCells (banks S pos room).jumps vertices a.data := by
    intro i
    have limit := source.visitsFit
    have bound := i.isLt
    change atCell a.data (S.visits + i.val) (vertices i).val
    unfold atCell
    rw [sourceFrame _ (by omega)]
    exact visits i
  have sourceA := source.keep sourceFrame
  have addressA : atCell a.data (base - 3) S.records := by
    unfold atCell
    rw [sourceFrame _ (by have := source.baseFit; omega)]
    exact recordsAt
  obtain ⟨b, jumpWork, _, jumpCost, jumpRun, _, _, jump, ctrl, stays⟩ :=
    run_afterLevel wide input a S pos uses room fit source.baseFit addressA sourceA.visits
      F size vertices tourA recordsA desc level.directory level.resume
  have suffixRun : run suffix.code input jumpWork (Phase.initial a) = some ⟨b, jumpWork⟩ := by
    simpa only [suffix, pipelinePhase_code] using jumpRun
  obtain ⟨t, states, finalRegs, finalMemory, ran, trace, peak⟩ := run_linked_pair first suffix.code
    (Nat.zero_lt_of_lt suffix.haltFits) levelRun suffixRun
  have length : E + 1 = 2 * N := by unfold tourWords; omega
  have linearJump : 9 * (E + 1) * (60 * L N + 46) = 1080 * (N * L N) + 828 * N := by
    rw [length, Nat.mul_add]
    congr 1 <;> ac_rfl
  rw [length] at levelCost
  rw [linearJump] at jumpCost
  have nL : N ≤ N * L N := Nat.le_mul_of_pos_right N (OracleContract.one_le_L N)
  have cost : levelWork + jumpWork ≤ 21000 * (N * L N) := by omega
  have bound : base ≤ P.jumpDir := by dsimp [P, placement]; omega
  have earlier (x : Nat) (h : x < P.jumpDir) : t.data[x]? = a.data[x]? := by
    rw [finalMemory, stays _ (Or.inl h)]
  refine ⟨t, levelWork + jumpWork, states, cost, ran, trace, peak,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [finalMemory]
    exact jump
  · apply RamStaticEulerSeal.filled_prefix level.euler
    intro x inside
    apply earlier
    change x < P.levelTable at inside
    dsimp [P, placement] at inside ⊢
    omega
  · apply preserveMicroTable level.micro
    intro x inside
    apply earlier
    change x < P.bottom at inside
    dsimp [P, placement] at inside ⊢
    omega
  · intro j hj
    unfold atCell
    change (t.data[P.log + j]?).map Fin.val = _
    have inLog : P.log + j < P.header := by
      change P.log + j < P.log + N
      omega
    rw [finalMemory, stays _ (Or.inr ⟨Nat.le_add_right P.log j, inLog⟩)]
    exact level.logs j hj
  · exact (congrArg Fin.val (MicroTableBuild.linked_register_eq finalRegs 4)).trans ctrl
  · intro x h
    rw [earlier x (by omega), sourceFrame x h]

end PaperB.StaticLookup.RamJumpTableBuild
