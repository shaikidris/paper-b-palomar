module

public import PaperB.RamEulerTableBuild

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace PaperB.StaticLookup.RamLevelTableBuild

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamStaticTreeBanks (Source placement tourWords banks)
open RamTreeLayoutInit (Initialized addressValues controlBase directoryWords)
open RamEulerTableBuild (ResumeWords)
open RamLayoutStraight (Op Image Fits Represents eval phase)

variable {bits inputCap workCap N base : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw
local notation "E" => tourWords N
local notation "W" => blockWidth E
local notation "K" => blockCount E W

private def field (wide : 16 < 2 ^ bits) (slot : Nat) (valid : slot < 16) (dest : Fin 15) : List (Op bits) :=
  [.constant 7 ⟨slot, Nat.lt_trans valid wide⟩, .add 7 13 7, .read dest 7]

private def logSetup (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.constant 7 ⟨5, Nat.lt_trans (by decide : 5 < 16) wide⟩, .add 7 14 7, .read 13 7] ++
  field wide 8 (by decide) 0 ++ field wide 9 (by decide) 1 ++ [.subtract 1 1 0]

private def levelSetup (wide : 16 < 2 ^ bits) : List (Op bits) :=
  field wide 4 (by decide) 0 ++ field wide 12 (by decide) 2 ++ field wide 13 (by decide) 14 ++
  field wide 10 (by decide) 3 ++ field wide 11 (by decide) 1 ++ [.subtract 1 1 3]

private theorem reg_same (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem reg_other (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem cell_same (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem map_word_injective :
    Function.Injective (Option.map (Fin.val : Word bits → Nat)) :=
  Option.map_injective (fun _ _ h => Fin.ext h)

set_option linter.unusedSimpArgs false in
private theorem run_logSetup (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (desc : (reg s 14).val = (placement N (base + directoryWords)).minControl)
    (initialized : Initialized N base s.data) (resume : ResumeWords N base s.data)
    (room : (placement N (base + directoryWords)).endOfArena ≤ workCap)
    (fit : (placement N (base + directoryWords)).endOfArena < 2 ^ bits) :
    let P := placement N (base + directoryWords)
    ∃ t, run (phase (hi := hi) (hw := hw) (logSetup wide)).code input 11
        (Phase.initial s) = some ⟨t, 11⟩ ∧
      (reg t 0).val = P.log ∧ (reg t 1).val = N ∧
      (reg t 13).val = base ∧ t.data = s.data := by
  intro P
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have dir₀ : I.reg 14 = P.minControl := desc
  have link : I.cell (P.minControl + 5) = some base := resume.afterMinimum
  have log₀ : I.cell (base + 8) = some P.log := initialized.addresses ⟨8, by decide⟩
  have end₀ : I.cell (base + 9) = some P.header := initialized.addresses ⟨9, by decide⟩
  have diff : P.header - P.log = N := Nat.add_sub_cancel_left _ _
  have safe : Fits workCap (logSetup wide) I := by
    simp (disch := decide) only [logSetup, field, List.cons_append, List.nil_append,
      Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same, Fin.val_mk,
      dir₀, link, log₀, end₀, Option.isSome_some, Option.getD_some, true_and, and_true]
    dsimp [P, placement, directoryWords] at room fit ⊢
    omega
  obtain ⟨t, _, ran, _, _, h⟩ := RamLayoutStraight.run_phase input s (logSetup wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ?_, ?_, ?_, ?_⟩
  all_goals first
    | apply Array.ext_getElem?
      intro a
      apply map_word_injective
      exact h.2 a
    | rw [h.1]
      simp (disch := decide) only [eval, logSetup, field, List.cons_append, List.nil_append,
        List.foldl_cons, List.foldl_nil, Op.eval, reg_same, reg_other, cell_same,
        Fin.val_mk, dir₀, link, log₀, end₀, Option.getD_some, diff]
      try rfl

set_option linter.unusedSimpArgs false in
private theorem run_levelSetup (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (directory : (reg s 13).val = base) (initialized : Initialized N base s.data)
    (room : (placement N (base + directoryWords)).endOfArena ≤ workCap)
    (fit : (placement N (base + directoryWords)).endOfArena < 2 ^ bits) :
    let P := placement N (base + directoryWords)
    ∃ t, run (phase (hi := hi) (hw := hw) (levelSetup wide)).code input 17
        (Phase.initial s) = some ⟨t, 17⟩ ∧
      (reg t 0).val = P.levelTable ∧ (reg t 1).val = W ∧
      (reg t 2).val = P.levelHeights ∧ (reg t 14).val = P.levelControl ∧ t.data = s.data := by
  intro P
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have dir₀ : I.reg 13 = base := directory
  have table₀ : I.cell (base + 4) = some P.levelTable := initialized.addresses ⟨4, by decide⟩
  have levelHeights₀ : I.cell (base + 12) = some P.levelHeights := initialized.addresses ⟨12, by decide⟩
  have levelControl₀ : I.cell (base + 13) = some P.levelControl := initialized.addresses ⟨13, by decide⟩
  have minHeights₀ : I.cell (base + 10) = some P.minHeights := initialized.addresses ⟨10, by decide⟩
  have minControl₀ : I.cell (base + 11) = some P.minControl := initialized.addresses ⟨11, by decide⟩
  have diff : P.minControl - P.minHeights = W := Nat.add_sub_cancel_left _ _
  have safe : Fits workCap (levelSetup wide) I := by
    simp (disch := decide) only [levelSetup, field, List.cons_append, List.nil_append,
      Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same, Fin.val_mk, dir₀,
      table₀, levelHeights₀, levelControl₀, minHeights₀, minControl₀, Option.isSome_some,
      Option.getD_some, true_and, and_true]
    dsimp [P, placement, directoryWords] at room fit ⊢
    omega
  obtain ⟨t, _, ran, _, _, h⟩ := RamLayoutStraight.run_phase input s (levelSetup wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | apply Array.ext_getElem?
      intro a
      apply map_word_injective
      exact h.2 a
    | rw [h.1]
      simp (disch := decide) only [eval, levelSetup, field, List.cons_append, List.nil_append,
        List.foldl_cons, List.foldl_nil, Op.eval, reg_same, reg_other, cell_same, Fin.val_mk,
        Fin.val_ofNat, dir₀, table₀, levelHeights₀, levelControl₀, minHeights₀, minControl₀,
        Option.getD_some, diff]
      try rfl

private theorem tour_positive (pos : 0 < N) : 0 < E := by unfold tourWords; omega

def phases (wide : 16 < 2 ^ bits) : List (Phase M) :=
  [phase (logSetup wide), RamLogTable.buildPhase (by omega),
    phase (levelSetup wide), MicroLevel.TableBuild.buildPhase (by omega)]

structure Completed (S : Source N) (pos : 0 < N)
    (room : (placement N S.limit).endOfArena ≤ workCap) (base : Nat)
    (values : Fin E → Nat) (data : Array (Word bits)) : Prop where
  euler : RamStaticEulerTables.Filled (banks S pos room).euler values
    (blockWidth_pos E) (tour_positive pos) data
  micro : MicroLevel.TableBuild.Completed (banks S pos room).micro (2 ^ W) data
  logs : ∀ d < N, atCell data ((placement N S.limit).log + d) d.log2
  directory : Initialized N base data
  resume : atCell data (placement N S.limit).jumpControl base

/-- Read the Euler worker's continuation word, then construct the log
    column and level query microtable on the same trace. The level
    worker returns its own descriptor with the next continuation
    word still live. -/
theorem run_afterEuler (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    (values : Fin E → Nat)
    (euler : RamStaticEulerTables.Filled (banks S pos room).euler values
      (blockWidth_pos E) (tour_positive pos) s.data)
    (desc : (reg s 14).val = (placement N S.limit).minControl)
    (initialized : Initialized N base s.data) (resume : ResumeWords N base s.data) :
    ∃ t work states, work ≤ 6148 * (E + 1) + 10 * N + 59 ∧
      run (pipeline (phases (hi := hi) (hw := hw) wide)) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (pipeline (phases (hi := hi) (hw := hw) wide)) input (Phase.initial s) states
        ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Completed S pos room base values t.data ∧
      (reg t 14).val = (placement N S.limit).levelControl ∧
      (∀ a < (placement N S.limit).levelTable, t.data[a]? = s.data[a]?) := by
  let P := placement N S.limit
  let B := banks S pos room
  have coord : placement N (base + directoryWords) = P := congrArg (placement N) uses.symm
  have cap : (placement N (base + directoryWords)).endOfArena ≤ workCap := by rwa [coord]
  have wordFit : (placement N (base + directoryWords)).endOfArena < 2 ^ bits := by rwa [coord]
  obtain ⟨a, arrangeLog, logBase, count, dataBase, dataA⟩ :=
    run_logSetup wide input s (by rwa [coord]) initialized resume cap wordFit
  rw [coord] at logBase
  have logFit : P.log + N ≤ workCap := by dsimp [P, placement] at room ⊢; omega
  let two : 2 < 2 ^ bits := by omega
  obtain ⟨b, _, logWork, logCost, logRun, _, _, _, logs, logFrame, keep⟩ :=
    RamLogTable.run_buildPhase two input a P.log N logBase count logFit
  have dirB : (reg b 13).val = base := by rw [keep 13 (Or.inr (by decide)), dataBase]
  have dirBefore : base + directoryWords ≤ P.log := by dsimp [P, placement]; omega
  have ctrlBefore : controlBase N (base + directoryWords) + 7 ≤ P.levelTable := by
    change (base + directoryWords + 2 * E + 4 * K) + 7 ≤ _
    dsimp [P, placement]
    omega
  have levelBefore : P.levelTable + MicroLevel.Ram.payloadWords W ≤ P.log := by dsimp [P, placement]; omega
  have initB : Initialized N base b.data := by
    constructor
    · intro i
      rw [logFrame _ (Or.inl (by have := i.isLt; omega)), dataA]
      exact initialized.addresses i
    · intro i
      rw [logFrame _ (Or.inl (by have := i.isLt; omega)), dataA]
      exact initialized.controls i
  obtain ⟨c, arrangeLevel, levelBase, width, heightBase, descBase, dataC⟩ :=
    run_levelSetup wide input b dirB initB cap wordFit
  rw [coord] at levelBase heightBase descBase
  obtain ⟨u, _, microWork, microCost, microRun, _, _, micro, returnPtr, microFrame⟩ :=
    MicroLevel.TableBuild.run_buildPhase B.micro two input c levelBase width heightBase descBase
  let total := 11 + (logWork + (17 + (microWork + 1)))
  have execution : PhasesRun input (phases wide) s (Phase.initial u) total :=
    .cons arrangeLog (.cons logRun (.cons arrangeLevel (.cons microRun .nil)))
  obtain ⟨t, states, regs, data, ran, trace, peak⟩ := run_pipeline execution
  have cost : microWork ≤ 6148 * (E + 1) + 25 :=
    Nat.le_trans microCost (MicroLevel.TableBuild.build_work_linear E)
  have bound : total ≤ 6148 * (E + 1) + 10 * N + 59 := by dsimp only [total]; omega
  have jumpLast : P.jumpControl = P.levelControl + 5 := rfl
  have levelHeightAfter : P.log + N ≤ P.levelHeights := by dsimp [P, placement]; omega
  have descAfter : P.levelHeights + W ≤ P.levelControl := Nat.le_refl _
  have keepLogs (a : Nat) (low : P.log ≤ a) (high : a < P.log + N) : t.data[a]? = b.data[a]? := by
    rw [data, Phase.initial_data, microFrame a (Or.inr (by change P.levelTable + MicroLevel.Ram.payloadWords W ≤ a; omega))
      (Or.inl (by change a < P.levelHeights; omega)) (Or.inl (by change a < P.levelControl; omega)), dataC]
  have keepBelow (a : Nat) (h : a < P.levelTable) : t.data[a]? = s.data[a]? := by
    rw [data, Phase.initial_data, microFrame a (Or.inl h)
      (Or.inl (by change a < P.levelHeights; omega)) (Or.inl (by change a < P.levelControl; omega)), dataC,
      logFrame a (Or.inl (by omega)), dataA]
  have keepResume : t.data[P.jumpControl]? = s.data[P.jumpControl]? := by
    rw [data, Phase.initial_data,
      microFrame P.jumpControl (Or.inr (by change P.levelTable + MicroLevel.Ram.payloadWords W ≤ P.jumpControl; omega))
      (Or.inr (by change P.levelHeights + W ≤ P.jumpControl; omega))
      (Or.inr (by change P.levelControl + 5 ≤ P.jumpControl; omega)),
      dataC, logFrame _ (Or.inr (by omega)), dataA]
  refine ⟨t, total, states, bound, ran, trace, peak, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩, ?_, keepBelow⟩
  · exact RamStaticEulerSeal.filled_prefix euler (fun a h => keepBelow a h)
  · rw [data, Phase.initial_data]
    exact micro
  · intro d valid
    unfold atCell
    change (t.data[P.log + d]?).map Fin.val = some d.log2
    rw [keepLogs (P.log + d) (Nat.le_add_right P.log d) (Nat.add_lt_add_left valid P.log)]
    exact logs d valid
  · intro i
    have dirEnough : base + directoryWords ≤ P.levelTable := by dsimp [P, placement]; omega
    rw [keepBelow _ (by have := i.isLt; omega)]
    exact initialized.addresses i
  · intro i
    rw [keepBelow _ (by have := i.isLt; omega)]
    exact initialized.controls i
  · unfold atCell
    rw [keepResume, ← coord]
    exact resume.afterLevel
  · exact (congrArg Fin.val (MicroTableBuild.linked_register_eq regs 14)).trans returnPtr

def pipelinePhase : List (Phase M) → Phase M
  | [] => Phase.ofLast (#[.halt] : Program M) 0 rfl rfl rfl
  | p :: rest => p.link (pipelinePhase rest)

theorem pipelinePhase_code (ps : List (Phase M)) : (pipelinePhase ps).code = pipeline ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change join p.code (pipelinePhase ps).code p.haltPC p.haltFits =
      join p.code (pipeline ps) p.haltPC p.haltFits
    rw [ih]

def buildPhase (wide : 16 < 2 ^ bits) : Phase M :=
  (pipelinePhase (RamEulerTableBuild.buildPhases wide)).link (pipelinePhase (phases wide))

/-- Construct the Euler tables, the log column and the level-ancestor
    microtable on one execution. The caller's tree data and layout
    directory remain available for the sampled-jump and ladder phases. -/
theorem run_build (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    (n : (reg s 0).val = N) (directory : (reg s 1).val = base)
    (dims : RamTreeDimensions.Measured N s) (sizes : RamTreeTableSizes.Sized N s)
    (source : RamEulerTableBuild.SourcesAt S base s.data)
    (vertices : Fin E → Fin N) (depth : Fin N → Nat)
    (visits : ∀ i : Fin E, atCell s.data (S.visits + i.val) (vertices i).val)
    (depths : ∀ v : Fin N, atCell s.data (S.depth + v.val) (depth v)) :
    ∃ t work states, work ≤ 9185 * (E + 1) + 10 * N + 223 ∧
      run (buildPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Completed S pos room base (fun i => depth (vertices i)) t.data ∧
      (reg t 14).val = (placement N S.limit).levelControl ∧
      (∀ a < base, t.data[a]? = s.data[a]?) := by
  obtain ⟨a, aw, _, ac, ar, _, _, euler, pointer, initialized, resume, keepA⟩ :=
    RamEulerTableBuild.run_initializeAndBuild wide input s S pos uses room fit n directory dims sizes
      source vertices depth visits depths
  obtain ⟨b, bw, _, bc, br, _, _, ready, next, keepB⟩ :=
    run_afterEuler wide input a S pos uses room fit _ euler pointer initialized resume
  let first := pipelinePhase (RamEulerTableBuild.buildPhases (hi := hi) (hw := hw) wide)
  let second := pipelinePhase (phases (hi := hi) (hw := hw) wide)
  have firstRun : run first.code input aw (Phase.initial s) = some ⟨a, aw⟩ := by
    unfold first
    rwa [pipelinePhase_code]
  have secondRun : run second.code input bw (Phase.initial a) = some ⟨b, bw⟩ := by
    unfold second
    rwa [pipelinePhase_code]
  obtain ⟨t, states, regs, memory, ran, trace, peak⟩ := run_linked_pair first second.code
    (Nat.zero_lt_of_lt second.haltFits) firstRun secondRun
  refine ⟨t, aw + bw, states, by omega, ran, trace, peak, ?_, ?_, ?_⟩
  · rw [memory]
    exact ready
  · rw [MicroTableBuild.linked_register_eq regs, next]
  · intro a h
    rw [memory, keepB _ (by dsimp [placement]; omega), keepA a h]

end PaperB.StaticLookup.RamLevelTableBuild
