module

public import PaperB.RamTreeLayoutInit
public import PaperB.RamEulerDepthGather

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace PaperB.StaticLookup.RamEulerTableBuild

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamStaticTreeBanks (Source placement tourWords banks)
open RamTreeLayoutInit (Initialized addressValues controlBase directoryWords)
open RamLayoutStraight (Op Image Fits Represents eval phase)
open OracleContract (L)

variable {bits inputCap workCap N base : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw
local notation "E" => tourWords N
local notation "W" => blockWidth E
local notation "K" => blockCount E W

/-- The caller supplies its source columns and their addresses. The
    two addresses read by the Euler scan are part of a six-word
    source record immediately before the static layout directory. -/
structure SourcesAt (S : Source N) (base : Nat) (data : Array (Word bits)) : Prop where
  baseFit : 6 ≤ base
  visitsFit : S.visits + E ≤ base - 6
  depthFit : S.depth + N ≤ base - 6
  visits : atCell data (base - 1) S.visits
  depth : atCell data (base - 4) S.depth

theorem SourcesAt.keep {S : Source N} {before after : Array (Word bits)}
    (h : SourcesAt S base before) (same : ∀ a < base, after[a]? = before[a]?) :
    SourcesAt S base after := by
  refine ⟨h.baseFit, h.visitsFit, h.depthFit, ?_, ?_⟩
  · unfold atCell
    rw [same _ (by have := h.baseFit; omega)]
    exact h.visits
  · unfold atCell
    rw [same _ (by have := h.baseFit; omega)]
    exact h.depth

private def gatherSetup (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.copy 9 0, .copy 10 5, .copy 11 6, .copy 13 1, .copy 14 3, .copy 3 2, .read 2 1,
    .constant 7 ⟨4, Nat.lt_trans (by decide : 4 < 16) wide⟩, .subtract 7 13 7, .read 1 7,
    .subtract 7 13 8, .read 0 7]

private def eulerSetup (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.copy 0 2, .copy 6 11, .copy 7 13, .copy 13 3,
    .constant 1 0, .constant 5 ⟨1, Nat.lt_trans (by decide : 1 < 16) wide⟩,
    .add 10 7 5, .read 10 10, .add 11 7 5, .add 11 11 5, .read 11 11,
    .add 11 11 4, .add 11 11 5, .add 11 11 6, .add 11 11 6, .add 12 11 4]

private theorem reg_same (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem reg_other (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem cell_same (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem map_word_injective :
    Function.Injective (Option.map (Fin.val : Word bits → Nat)) :=
  Option.map_injective (fun _ _ h => Fin.ext h)

structure InputDimensions (n : Nat) (s : State M) : Prop where
  length : (reg s 2).val = tourWords n
  width : (reg s 3).val = blockWidth (tourWords n)
  blocks : (reg s 4).val = blockCount (tourWords n) (blockWidth (tourWords n))
  slots : (reg s 5).val = L (tourWords n)
  levels : (reg s 6).val = (blockCount (tourWords n) (blockWidth (tourWords n))).log2 + 1
  one : (reg s 8).val = 1

private structure GatherArgs (S : Source N) (base : Nat) (s : State M) : Prop where
  visit : (reg s 0).val = S.visits
  depths : (reg s 1).val = S.depth
  output : (reg s 2).val = S.limit
  length : (reg s 3).val = E
  blocks : (reg s 4).val = K
  size : (reg s 9).val = N
  slots : (reg s 10).val = L E
  levels : (reg s 11).val = Nat.log2 K + 1
  directory : (reg s 13).val = base
  width : (reg s 14).val = W

set_option linter.unusedSimpArgs false in
private theorem run_gatherSetup (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (uses : S.limit = base + directoryWords) (room : S.limit ≤ workCap)
    (size : (reg s 0).val = N) (dir : (reg s 1).val = base)
    (dims : InputDimensions N s)
    (initialized : Initialized N base s.data) (source : SourcesAt S base s.data) :
    ∃ t, run (phase (hi := hi) (hw := hw) (gatherSetup wide)).code input 13
        (Phase.initial s) = some ⟨t, 13⟩ ∧ GatherArgs S base t ∧ t.data = s.data := by
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have size₀ : I.reg 0 = N := size
  have dir₀ : I.reg 1 = base := dir
  have len₀ : I.reg 2 = E := dims.length
  have width₀ : I.reg 3 = W := dims.width
  have blocks₀ : I.reg 4 = K := dims.blocks
  have slots₀ : I.reg 5 = L E := dims.slots
  have levels₀ : I.reg 6 = Nat.log2 K + 1 := dims.levels
  have one₀ : I.reg 8 = 1 := dims.one
  have out₀ : I.cell base = some S.limit := by
    have result := initialized.addresses ⟨0, by decide⟩
    change I.cell base = some (base + directoryWords) at result
    simpa only [uses] using result
  have depth₀ : I.cell (base - 4) = some S.depth := source.depth
  have visit₀ : I.cell (base - 1) = some S.visits := source.visits
  have before : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have cap : base + directoryWords ≤ workCap := uses ▸ room
  have b₆ := source.baseFit
  have safe : Fits workCap (gatherSetup wide) I := by
    simp (disch := decide) only [gatherSetup, Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same,
      size₀, dir₀, len₀, width₀, blocks₀, slots₀, levels₀, one₀, out₀, depth₀, visit₀,
      Fin.val_mk, Option.isSome_some, true_and, and_true]
    unfold directoryWords at cap
    omega
  obtain ⟨t, _, ran, _, _, h⟩ := RamLayoutStraight.run_phase input s (gatherSetup wide) before safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals first
    | apply Array.ext_getElem?
      intro a
      apply map_word_injective
      exact h.2 a
    | rw [h.1]
      simp (disch := decide) only [eval, gatherSetup, List.foldl_cons, List.foldl_nil, Op.eval,
        reg_same, reg_other, cell_same, size₀, dir₀, len₀, width₀, blocks₀, slots₀, levels₀, one₀,
        out₀, depth₀, visit₀, Fin.val_mk, Option.getD_some] <;> first | rfl | exact blocks₀

private structure TableArgs (B : RamStaticEulerTables.Banks E W (Nat.log2 K + 1) workCap) (s : State M) : Prop where
  source : (reg s 0).val = B.euler.metadata.source
  start : (reg s 1).val = 0
  desc : (reg s 10).val = B.euler.metadata.descriptor
  md : (reg s 11).val = B.euler.metadata.depthMinimum
  mp : (reg s 12).val = B.euler.metadata.positionMinimum
  size : (reg s 13).val = E
  span : (reg s 14).val = W

set_option linter.unusedSimpArgs false in
private theorem run_eulerSetup (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits) (args : GatherArgs S base s)
    (initialized : Initialized N base s.data) :
    ∃ t, run (phase (hi := hi) (hw := hw) (eulerSetup wide)).code input 17
        (Phase.initial s) = some ⟨t, 17⟩ ∧
      TableArgs (banks S pos room).euler t ∧ t.data = s.data := by
  let P := placement N S.limit
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have length₀ : I.reg 3 = E := args.length
  have blocks₀ : I.reg 4 = K := args.blocks
  have output₀ : I.reg 2 = S.limit := args.output
  have levels₀ : I.reg 11 = Nat.log2 K + 1 := args.levels
  have width₀ : I.reg 14 = W := args.width
  have directory₀ : I.reg 13 = base := args.directory
  have desc : I.cell (base + 1) = some P.blockDesc := by
    have read := initialized.addresses ⟨1, by decide⟩
    change I.cell (base + 1) = some (placement N (base + directoryWords)).blockDesc at read
    rwa [show P.blockDesc = (placement N (base+directoryWords)).blockDesc by dsimp [P]; rw [uses]]
  have mbase : I.cell (base + 2) = some P.macroBase := by
    have read := initialized.addresses ⟨2, by decide⟩
    change I.cell (base + 2) = some (placement N (base + directoryWords)).macroBase at read
    rwa [show P.macroBase = (placement N (base+directoryWords)).macroBase by dsimp [P]; rw [uses]]
  have before : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have safe : Fits workCap (eulerSetup wide) I := by
    simp (disch := decide) only [eulerSetup, Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same,
      directory₀, length₀, blocks₀, output₀, levels₀, width₀, desc, mbase, Nat.add_assoc,
      Nat.reduceAdd, Fin.val_mk, Fin.val_zero, Option.isSome_some, Option.getD_some, true_and, and_true]
    have a := uses
    unfold directoryWords at a
    dsimp [P, placement] at fit room ⊢
    unfold RamMacroMinimum.payloadWords at fit room
    omega
  have md : (banks S pos room).euler.euler.metadata.depthMinimum =
      P.macroBase + (K+1) + (Nat.log2 K+1) + (Nat.log2 K+1) := rfl
  have mp : (banks S pos room).euler.euler.metadata.positionMinimum =
      P.macroBase + (K+1) + (Nat.log2 K+1) + (Nat.log2 K+1) + K := rfl
  obtain ⟨t, _, ran, _, _, h⟩ := RamLayoutStraight.run_phase input s (eulerSetup wide) before safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals first
    | apply Array.ext_getElem?
      intro a
      apply map_word_injective
      exact h.2 a
    | rw [h.1]
      simp (disch := decide) only [eval, eulerSetup, List.foldl_cons, List.foldl_nil, Op.eval,
        reg_same, reg_other, cell_same, directory₀, length₀, blocks₀, output₀, levels₀, width₀, desc, mbase,
        Nat.add_assoc, Nat.reduceAdd, Fin.val_mk, Fin.val_zero, Option.getD_some]
      all_goals first
        | rfl
        | exact width₀
        | (rw [md]; change P.macroBase + (K + (1 + (Nat.log2 K + (1 + (Nat.log2 K + 1))))) = _; omega)
        | (rw [mp]; omega)

private theorem Initialized.keep {N base : Nat} {before after : Array (Word bits)}
    (initialized : Initialized N base before)
    (addresses : ∀ i : Fin directoryWords, after[base + i.val]? = before[base + i.val]?)
    (controls : ∀ i : Fin 7, after[controlBase N (base + directoryWords) + i.val]? =
      before[controlBase N (base + directoryWords) + i.val]?) :
    Initialized N base after :=
  ⟨fun i => by rw [addresses i]; exact initialized.addresses i,
   fun i => by rw [controls i]; exact initialized.controls i⟩

private theorem GatherArgs.keep {S : Source N} {a g : State M} (args : GatherArgs S base a)
    (keep : ∀ r : Fin 15, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → reg g r = reg a r) :
    GatherArgs S base g := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keep 0 (by decide) (by decide) (by decide) (by decide), args.visit]
  · rw [keep 1 (by decide) (by decide) (by decide) (by decide), args.depths]
  · rw [keep 2 (by decide) (by decide) (by decide) (by decide), args.output]
  · rw [keep 3 (by decide) (by decide) (by decide) (by decide), args.length]
  · rw [keep 4 (by decide) (by decide) (by decide) (by decide), args.blocks]
  · rw [keep 9 (by decide) (by decide) (by decide) (by decide), args.size]
  · rw [keep 10 (by decide) (by decide) (by decide) (by decide), args.slots]
  · rw [keep 11 (by decide) (by decide) (by decide) (by decide), args.levels]
  · rw [keep 13 (by decide) (by decide) (by decide) (by decide), args.directory]
  · rw [keep 14 (by decide) (by decide) (by decide) (by decide), args.width]

private theorem tour_positive (pos : 0 < N) : 0 < E := by unfold tourWords; omega

def phases (wide : 16 < 2 ^ bits) : List (Phase M) :=
  [phase (gatherSetup wide), RamEulerDepthGather.phase (by omega), phase (eulerSetup wide),
    RamStaticEulerTables.tablesPhase (by omega)]

/-- Starting from the initializer's output, gather Euler depths from
    the actual source columns and build all Euler range-minimum tables.
    The sole arena is reused for the entire linked trace. -/
theorem run_prepared (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    (n : (reg s 0).val = N) (directory : (reg s 1).val = base)
    (dims : InputDimensions N s) (initialized : Initialized N base s.data)
    (source : SourcesAt S base s.data)
    (vertices : Fin E → Fin N) (depth : Fin N → Nat)
    (visits : ∀ i : Fin E, atCell s.data (S.visits + i.val) (vertices i).val)
    (depths : ∀ v : Fin N, atCell s.data (S.depth + v.val) (depth v)) :
    ∃ t work states, work ≤ 3037 * (E + 1) + 67 ∧
      run (pipeline (phases (hi := hi) (hw := hw) wide)) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (pipeline (phases (hi := hi) (hw := hw) wide)) input (Phase.initial s) states
        ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      RamStaticEulerTables.Filled (banks S pos room).euler (fun i => depth (vertices i))
        (blockWidth_pos E) (tour_positive pos) t.data ∧
      (reg t 14).val = (placement N S.limit).minControl ∧
      Initialized N base t.data ∧
      (∀ a < S.limit, t.data[a]? = s.data[a]?) ∧
      (∀ a, (placement N S.limit).levelHeights ≤ a → t.data[a]? = s.data[a]?) := by
  let P := placement N S.limit
  let B := (banks S pos room).euler
  let ctl := controlBase N (base + directoryWords)
  have cap : S.limit + E ≤ workCap := by dsimp [placement] at room; omega
  have ctrlAfter : S.limit + 2 * E ≤ ctl := by
    dsimp [ctl, controlBase, placement]
    omega
  have macroAfter : ctl + 7 = P.macroBase :=
    (congrArg (fun start => (placement N start).macroBase) uses).symm
  have sourceBefore : S.limit = B.euler.metadata.source := rfl
  obtain ⟨a, arrange, argsA, dataA⟩ := run_gatherSetup wide input s S uses (by omega) n directory dims
    initialized source
  let one : 1 < 2 ^ bits := by omega
  obtain ⟨g, _, gather, _, _, gathered, gatherFrame, keep⟩ :=
    RamEulerDepthGather.run_gather one input a vertices depth S.visitsFit S.depthFit cap
      argsA.visit argsA.depths argsA.output argsA.length
      (by rw [dataA]; exact visits) (by rw [dataA]; exact depths)
  have argsG := GatherArgs.keep argsA keep
  have initG : Initialized N base g.data := Initialized.keep initialized
    (fun i => by rw [gatherFrame _ (Or.inl (by have := i.isLt; omega)), dataA])
    (fun i => by rw [gatherFrame _ (Or.inr (by omega)), dataA])
  obtain ⟨e, prepare, setup, dataE⟩ := run_eulerSetup wide input g S pos uses room fit argsG initG
  have initE : Initialized N base e.data := by rw [dataE]; exact initG
  obtain ⟨macroCtrl, microCtrl⟩ := initE.worker_controls S pos uses room
  obtain ⟨widthFits, _, cursorFits, maxWidth⟩ := RamStaticTreeBanks.word_dimensions pos fit
  have macroFit : B.euler.macroBank.base + RamMacroMinimum.payloadWords K (Nat.log2 K + 1) < 2 ^ bits := by
    change P.macroBase + RamMacroMinimum.payloadWords K (Nat.log2 K + 1) < 2 ^ bits
    dsimp [P, placement] at fit ⊢
    omega
  have actualDepths (i : Fin E) :
      (e.data[B.euler.metadata.source + i.val]?).map Fin.val = some (depth (vertices i)) := by
    rw [← sourceBefore, dataE]
    exact gathered i
  let four : 4 < 2 ^ bits := by omega
  obtain ⟨z, _, tableWork, tableCost, tables, _, _, filled, returnPtr, tableFrame⟩ :=
    RamStaticEulerTables.run_tablesPhase four input B _ e (blockWidth_pos E) (tour_positive pos)
      widthFits cursorFits macroFit maxWidth setup.source setup.start setup.desc setup.md setup.mp
      setup.size setup.span macroCtrl microCtrl actualDepths
  have budget := RamStaticEulerTables.tables_work_linear E (tour_positive pos) (RamStaticTreeBanks.logLevels_fit pos)
  let total := 13 + ((9 * E + 4) + (17 + (tableWork + 1)))
  have execution : PhasesRun input (phases wide) s (Phase.initial z) total :=
    .cons arrange (.cons gather (.cons prepare (.cons tables .nil)))
  obtain ⟨t, states, regsFinal, data, ran, trace, peak⟩ := run_pipeline execution
  have budget' : tableWork ≤ 3028 * (E + 1) + 41 := Nat.le_trans tableCost budget
  have bound : total ≤ 3037 * (E + 1) + 67 := by dsimp only [total]; omega
  have macroBase : B.euler.macroBank.base = P.macroBase := rfl
  have descBase : B.euler.metadata.descriptor = P.blockDesc := rfl
  have eulerCtl : B.euler.control = ctl := by
    change (placement N S.limit).blockDesc + 4 * K = _
    rw [uses]
    rfl
  have minBase : B.micro.base = P.minTable := rfl
  have minHeights : B.micro.heights = P.minHeights := rfl
  have minDesc : B.micro.descriptor = P.minControl := rfl
  have preserved (a : Nat) (okay : a < S.limit ∨ ctl ≤ a ∧ a < ctl + 7) :
      t.data[a]? = e.data[a]? := by
    rw [data, Phase.initial_data]
    have beforeMacro : a < B.euler.macroBank.base := by rw [macroBase, ← macroAfter]; omega
    have afterDesc : S.limit + 2 * E = P.blockDesc := rfl
    have da : B.euler.macroBank.base ≤ B.euler.macroBank.depthBase := by
      unfold RamMacroMinimum.Banks.depthBase RamMacroMinimum.Banks.directoryBase
        RamMacroMinimum.Banks.powerBase
      omega
    have pa : B.euler.macroBank.depthBase ≤ B.euler.macroBank.positionBase := by
      unfold RamMacroMinimum.Banks.positionBase
      omega
    have beforeP : a < P.macroBase := by rwa [macroBase] at beforeMacro
    have minBefore : a < P.minTable := Nat.lt_of_lt_of_le beforeP (Nat.le_add_right _ _)
    have minHeightBefore : a < P.minHeights := by dsimp [P, placement] at minBefore ⊢; omega
    have minDescBefore : a < P.minControl := by dsimp [P, placement] at minHeightBefore ⊢; omega
    exact tableFrame a (by rw [← sourceBefore]; omega) (by rw [descBase, eulerCtl]; omega)
      (RamStaticMacroTables.outside_before B.euler.macroBank beforeMacro)
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by rwa [minBase])) (Or.inl (by rwa [minHeights])) (Or.inl (by rwa [minDesc]))
  refine ⟨t, total, states, bound, ran, trace, peak, ?_, ?_, ?_, ?_, ?_⟩
  · rw [data, Phase.initial_data]
    exact filled
  · exact (congrArg Fin.val (MicroTableBuild.linked_register_eq regsFinal 14)).trans returnPtr
  · exact Initialized.keep initE (fun i => preserved _ (Or.inl (by have := i.isLt; omega)))
      (fun i => preserved _ (Or.inr ⟨Nat.le_add_right _ _, by have := i.isLt; exact Nat.add_lt_add_left this _⟩))
  · intro a h
    rw [preserved a (Or.inl h), dataE, gatherFrame a (Or.inl h), dataA]
  · intro a suffix
    rw [data, Phase.initial_data]
    have macroPast : B.euler.macroBank.base +
        RamMacroMinimum.payloadWords K (Nat.log2 K + 1) ≤ a := by
      rw [macroBase]
      dsimp [P, placement] at suffix ⊢
      omega
    have high := macroPast
    unfold RamMacroMinimum.payloadWords at high
    have outside : RamStaticMacroTables.Outside B.euler.macroBank a := by
      unfold RamStaticMacroTables.Outside MacroSparseBuild.SparseFrame
        RamMacroMinimum.Banks.rowsBase RamMacroMinimum.Banks.positionBase RamMacroMinimum.Banks.depthBase
        RamMacroMinimum.Banks.directoryBase RamMacroMinimum.Banks.powerBase
      exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    have minPast : P.minTable + RamMicroMinimum.payloadWords W ≤ a := by
      dsimp [P, placement] at suffix ⊢
      omega
    have descPast : P.minControl + 5 ≤ a := suffix
    have lg : S.limit + 2 * E ≤ a := by dsimp [P, placement] at suffix; omega
    have laterDepth : B.euler.macroBank.depthBase + K ≤ a := by
      unfold RamMacroMinimum.Banks.depthBase RamMacroMinimum.Banks.directoryBase RamMacroMinimum.Banks.powerBase
      omega
    have laterPos : B.euler.macroBank.positionBase + K ≤ a := by
      unfold RamMacroMinimum.Banks.positionBase RamMacroMinimum.Banks.depthBase
        RamMacroMinimum.Banks.directoryBase RamMacroMinimum.Banks.powerBase
      omega
    have laterHeights : B.micro.heights + W ≤ a := by
      rw [minHeights]
      have localBound : P.minControl = P.minHeights + W := rfl
      omega
    rw [tableFrame a (Or.inr (by rw [← sourceBefore]; exact lg))
      (Or.inr (by rw [eulerCtl]; rw [macroBase] at macroPast; omega)) outside
      (Or.inr laterDepth) (Or.inr laterPos) (Or.inr (by rwa [minBase])) (Or.inr laterHeights)
      (Or.inr (by rwa [minDesc])), dataE, gatherFrame _ (Or.inr (by omega)), dataA]


/-- Reuse two cells that the Euler worker leaves untouched. Each cell
    follows a five-word microtable descriptor, so a returning worker
    can recover the layout directory from its descriptor register.
    The next worker may reuse the consumed cell as scratch. -/
structure ResumeWords (n base : Nat) (data : Array (Word bits)) : Prop where
  afterMinimum : atCell data (placement n (base + directoryWords)).levelHeights base
  afterLevel : atCell data (placement n (base + directoryWords)).jumpControl base

private def resumeOps (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.constant 7 ⟨12, Nat.lt_trans (by decide : 12 < 16) wide⟩, .add 7 1 7, .read 7 7, .store 7 1,
    .constant 7 ⟨14, Nat.lt_trans (by decide : 14 < 16) wide⟩, .add 7 1 7, .read 7 7, .store 7 1]

set_option linter.unusedSimpArgs false in
private theorem run_resumeWords (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (directory : (reg s 1).val = base) (initialized : Initialized N base s.data)
    (room : (placement N (base + directoryWords)).endOfArena ≤ workCap)
    (fit : (placement N (base + directoryWords)).endOfArena < 2 ^ bits) :
    let P := placement N (base + directoryWords)
    ∃ t, run (phase (hi := hi) (hw := hw) (resumeOps wide)).code input 9 (Phase.initial s) = some ⟨t, 9⟩ ∧
      ResumeWords N base t.data ∧
      (∀ r : Fin 15, r ≠ 7 → reg t r = reg s r) ∧
      (∀ a, a ≠ P.levelHeights → a ≠ P.jumpControl → t.data[a]? = s.data[a]?) := by
  intro P
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have exact12 : I.cell (base + 12) = some P.levelHeights := initialized.addresses ⟨12, by decide⟩
  have exact14 : I.cell (base + 14) = some P.jumpControl := initialized.addresses ⟨14, by decide⟩
  have dir₀ : I.reg 1 = base := directory
  have firstAfter : base + directoryWords ≤ P.levelHeights := by dsimp [P, placement]; omega
  have slots : P.levelHeights < P.jumpControl := by dsimp [P, placement]; omega
  have high : P.jumpControl < workCap := by dsimp [P, placement]; dsimp [placement] at room; omega
  have never : base + 14 ≠ P.levelHeights := by unfold directoryWords at firstAfter; omega
  have del : I.cell (base + 14) = some P.jumpControl := exact14
  have safe : Fits workCap (resumeOps wide) I := by
    simp (disch := decide) only [resumeOps, Fits, Op.fits, Op.eval,
      reg_same, reg_other, cell_same, Image.setCell, dir₀, exact12, del, never, Fin.val_mk,
      Option.isSome_some, Option.getD_some, true_and, and_true, ite_eq_right]
    dsimp [placement] at fit
    unfold directoryWords at firstAfter
    omega
  have before : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (resumeOps wide) before safe
  have memory (a : Nat) : (t.data[a]?).map Fin.val =
      if a = P.jumpControl then some base else if a = P.levelHeights then some base else I.cell a := by
    rw [out.2]
    simp (disch := decide) only [resumeOps, eval, List.foldl_cons, List.foldl_nil, Op.eval,
      reg_same, reg_other, cell_same, Image.setCell, dir₀, exact12, del, never, Fin.val_mk,
      Option.getD_some, ite_eq_right]
  refine ⟨t, ran, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold atCell
    rw [memory, ite_eq_right (Nat.ne_of_lt slots), ite_eq_left rfl]
  · unfold atCell
    rw [memory, ite_eq_left rfl]
  · intro r h
    apply Fin.ext
    rw [out.1, RamLayoutStraight.eval_reg_eq _ _ r]
    simp [resumeOps, Op.destination, h]
  · intro a a₁ a₂
    apply map_word_injective
    rw [memory, ite_eq_right a₂, ite_eq_right a₁]

def buildPhases (wide : 16 < 2 ^ bits) : List (Phase M) :=
  phase (RamTreeLayoutInit.ops wide) :: phase (resumeOps wide) :: phases wide

/-- Link address initialization, the source gather, and the actual
    Euler table builders. All source columns before the directory
    survive, and both control and address directories remain valid. -/
theorem run_initializeAndBuild (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    (n : (reg s 0).val = N) (directory : (reg s 1).val = base)
    (dims : RamTreeDimensions.Measured N s) (sizes : RamTreeTableSizes.Sized N s)
    (source : SourcesAt S base s.data)
    (vertices : Fin E → Fin N) (depth : Fin N → Nat)
    (visits : ∀ i : Fin E, atCell s.data (S.visits + i.val) (vertices i).val)
    (depths : ∀ v : Fin N, atCell s.data (S.depth + v.val) (depth v)) :
    ∃ t work states, work ≤ 3037 * (E + 1) + 164 ∧
      run (pipeline (buildPhases (hi := hi) (hw := hw) wide)) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (pipeline (buildPhases (hi := hi) (hw := hw) wide)) input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      RamStaticEulerTables.Filled (banks S pos room).euler (fun i => depth (vertices i))
        (blockWidth_pos E) (tour_positive pos) t.data ∧
      (reg t 14).val = (placement N S.limit).minControl ∧
      Initialized N base t.data ∧ ResumeWords N base t.data ∧
      (∀ a < base, t.data[a]? = s.data[a]?) := by
  let p := phase (hi := hi) (hw := hw) (RamTreeLayoutInit.ops wide)
  obtain ⟨a, _, init, _, _, initialized, regs, frame⟩ :=
    RamTreeLayoutInit.run_initialize wide input s n directory dims sizes (by rwa [← uses]) (by rwa [← uses])
  have initRun : run p.code input 88 (Phase.initial s) = some ⟨a, 88⟩ := by
    simpa only [RamTreeLayoutInit.instruction_count] using init
  have blockDescAfter : base ≤ controlBase N (base + directoryWords) := by
    change base ≤ (base + directoryWords + 2 * E) + 4 * K
    omega

  obtain ⟨resume, resumeRun, installed, keepRegs, resumeFrame⟩ :=
    run_resumeWords wide input a (by rw [regs 1 (Or.inl (by decide)), directory])
      initialized (by rwa [← uses]) (by rwa [← uses])
  let P := placement N S.limit
  have slotsOrder : controlBase N (base + directoryWords) + 7 ≤
      (placement N (base + directoryWords)).levelHeights := by
    change (base + directoryWords + 2 * E + 4 * K) + 7 ≤ _
    dsimp [placement]
    omega
  have firstSlot : base + directoryWords ≤ (placement N (base + directoryWords)).levelHeights := by
    dsimp [placement]
    omega
  have laterSlot : (placement N (base + directoryWords)).levelHeights <
      (placement N (base + directoryWords)).jumpControl := by dsimp [placement]; omega
  have belowSlots (j : Nat) (below : j < (placement N (base + directoryWords)).levelHeights) :
      resume.data[j]? = a.data[j]? :=
    resumeFrame j (Nat.ne_of_lt below) (Nat.ne_of_lt (Nat.lt_trans below laterSlot))
  have initialResume := Initialized.keep initialized
    (fun i => belowSlots _ (by have := i.isLt; omega)) (fun i => belowSlots _ (by have := i.isLt; omega))
  have preserves (r : Fin 15) (live : r.val < 7 ∨ r = 8) : reg resume r = reg s r := by
    have notSeven : r ≠ 7 := by
      intro eq
      subst r
      rcases live with bad | bad
      · exact (by decide : ¬ 7 < 7) bad
      · exact (by decide : (7 : Fin 15) ≠ 8) bad
    rw [keepRegs r notSeven, regs r live]
  have beforeInit (j : Nat) (below : j < base) : a.data[j]? = s.data[j]? :=
    frame j (Or.inl below) (Or.inl (Nat.lt_of_lt_of_le below blockDescAfter))
  have old (j : Nat) (below : j < base) : resume.data[j]? = s.data[j]? :=
    (belowSlots j (by omega)).trans (beforeInit j below)
  have measured : InputDimensions N resume := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [preserves 2 (Or.inl (by decide)), dims.length]
    · rw [preserves 3 (Or.inl (by decide)), dims.width]
    · rw [preserves 4 (Or.inl (by decide)), dims.blocks]
    · rw [preserves 5 (Or.inl (by decide)), dims.slots]
    · rw [preserves 6 (Or.inl (by decide)), dims.levels]
    · rw [preserves 8 (Or.inr rfl), dims.one]
  have visitsA (i : Fin E) : atCell resume.data (S.visits + i.val) (vertices i).val := by
    unfold atCell
    rw [old _ (by have := i.isLt; have := source.visitsFit; omega)]
    exact visits i
  have depthsA (v : Fin N) : atCell resume.data (S.depth + v.val) (depth v) := by
    unfold atCell
    rw [old _ (by have := v.isLt; have := source.depthFit; omega)]
    exact depths v
  obtain ⟨b, work, _, cost, built, _, _, ready, returnPtr, initializedB, keepPrefix, suffix⟩ :=
    run_prepared wide input resume S pos uses room fit
      (by rw [preserves 0 (Or.inl (by decide)), n]) (by rw [preserves 1 (Or.inl (by decide)), directory])
      measured initialResume (source.keep old) vertices depth visitsA depthsA
  let prep := phase (hi := hi) (hw := hw) (resumeOps wide)
  obtain ⟨u, _, regsU, dataU, ranU, _, _⟩ :=
    run_linked_pair prep (pipeline (phases wide)) (pipeline_nonempty _) resumeRun built
  obtain ⟨t, states, regsFinal, data, ran, trace, peak⟩ :=
    run_linked_pair p (pipeline (prep :: phases wide)) (pipeline_nonempty _) initRun ranU
  have sameData := data.trans dataU
  have sameRegs := regsFinal.trans regsU
  refine ⟨t, 88 + (9 + work), states, by omega, ran, trace, peak, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sameData]
    exact ready
  · rw [MicroTableBuild.linked_register_eq sameRegs, returnPtr]
  · rw [sameData]
    exact initializedB
  · have first := installed.afterMinimum
    have next := installed.afterLevel
    have follow : P.levelHeights ≤ P.jumpControl := by rw [show P = placement N (base+directoryWords) by dsimp [P]; rw [uses]]; omega
    have firstEq : (placement N (base+directoryWords)).levelHeights = P.levelHeights := by dsimp [P]; rw [uses]
    have nextEq : (placement N (base+directoryWords)).jumpControl = P.jumpControl := by dsimp [P]; rw [uses]
    refine ⟨?_, ?_⟩
    · unfold atCell
      rw [sameData, suffix _ (by rw [firstEq]; exact Nat.le_refl _)]
      exact first
    · unfold atCell
      rw [sameData, suffix _ (by rwa [nextEq])]
      exact next
  · intro j below
    rw [sameData, keepPrefix _ (by omega), old _ below]

end PaperB.StaticLookup.RamEulerTableBuild
