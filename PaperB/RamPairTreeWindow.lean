module

public import PaperB.RamTreeBuildCapacity
public import PaperB.RamPairTreeBuild
public import PaperB.RamQuotientCopyOps

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamPairTreeWindow

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram.DepthSeek (Records)
open RamLayoutStraight (Op Image Fits eval)
open RamWeightedSlices (outerLayout Slot Pointer subLayout subInput program exitAt programSize programExit)
open RamQuotientSeed (image opsPhase run_ops copyPhase run_copy)
open RamLadder (atCell)
open RamTreeSourceDirectory (source)
open RamStaticTreeBanks (placement)
open RamPairTreeBuild (arenaWords banks arena_fits parent_earlier)
open OracleContract (L one_le_L)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Window (n cap : Nat) where
  base : Nat
  fits : base + arenaWords n ≤ cap

def Window.slot (W : Window n workCap) : Slot workCap :=
  ⟨W.base, arenaWords n, W.fits⟩

structure Pointers (bits : Nat) where
  empty : Word bits
  tree : Word bits

private theorem litFit (wide : 16 < 2^bits) (k : Nat) (small : k ≤ 3) : k < 2^bits :=
  Nat.lt_of_le_of_lt small (Nat.lt_trans (by decide : 3 < 16) wide)

private def lit (wide : 16 < 2^bits) (k : Nat) (small : k ≤ 3) : Word bits :=
  ⟨k, litFit wide k small⟩

private def seedOps (wide : 16 < 2^bits) (p : Pointers bits) : List (Op bits) :=
  [.constant 10 p.empty, .constant 14 0, .store 10 14,
    .constant 10 p.tree, .store 10 9,
    .constant 10 (lit wide 2 (by decide)), .add 14 9 10, .store 14 0,
    .constant 10 (lit wide 3 (by decide)), .add 12 9 10,
    .copy 11 2, .add 13 0 0, .add 13 13 0, .add 13 11 13,
    .constant 1 (lit wide 1 (by decide))]

private def seed (wide : 16 < 2^bits) (p : Pointers bits) : Phase M :=
  opsPhase (seedOps wide p)

structure InputAt (W : Window n workCap) (records : Nat) (s : State M) : Prop where
  count : (image s).reg 0 = n
  rows : (image s).reg 2 = records
  base : (image s).reg 9 = W.base

private theorem run_seed (W : Window n workCap) (p : Pointers bits) (positive : 0 < n)
    (wide : 16 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) {records : Nat}
    (rawBefore : records+3*n ≤ W.base) (p0 : p.empty.val < records)
    (p1 : p.tree.val < records) (distinct : p.empty.val ≠ p.tree.val)
    (regs : InputAt W records s) :
    ∃ t, run (seed wide p).code input 16 (Phase.initial s) = some ⟨t,16⟩ ∧
      (image t).reg 1 = 1 ∧ (image t).reg 11 = records ∧ (image t).reg 12 = W.base+3 ∧
      (image t).reg 13 = records+3*n ∧
      atCell t.data p.empty.val 0 ∧ atCell t.data p.tree.val W.base ∧
      atCell t.data (W.base+2) n ∧
      (∀ j, j ≠ p.empty.val → j ≠ p.tree.val → j ≠ W.base+2 → t.data[j]? = s.data[j]?) := by
  have room := W.fits
  have h0 := regs.count
  have h2 := regs.rows
  have h9 := regs.base
  unfold arenaWords at room
  have safe : Fits workCap (seedOps wide p) (image s) := by
    simp [seedOps, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell, lit, h0, h2, h9]
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s (seedOps wide p) safe
  have cells (j : Nat) : (image t).cell j = (eval (seedOps wide p) (image s)).cell j :=
    congrArg (fun I : Image => I.cell j) eq
  have dis0 : p.empty.val ≠ W.base+2 := by omega
  have dis1 : p.tree.val ≠ W.base+2 := by omega
  refine ⟨t,ran,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq]; rfl
  · rw [eq]; exact h2
  · rw [eq]
    simp [eval, seedOps, Op.eval, Image.setReg, Image.setCell, lit, h9]
  · rw [eq]
    simp [eval, seedOps, Op.eval, Image.setReg, Image.setCell, h0, h2]
    omega
  · change (image t).cell p.empty.val = _
    rw [cells]
    simp [eval, seedOps, Op.eval, Image.setReg, Image.setCell, lit, h9, h0, distinct, dis0]
  · change (image t).cell p.tree.val = _
    rw [cells]
    simp [eval, seedOps, Op.eval, Image.setReg, Image.setCell, lit, h9, h0, dis1]
  · change (image t).cell (W.base+2) = _
    rw [cells]
    simp [eval, seedOps, Op.eval, Image.setReg, Image.setCell, lit, h9, h0]
  · intro j zero tree count
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    change (image t).cell j = _
    rw [cells]
    simp [eval, seedOps, Op.eval, Image.setReg, Image.setCell, lit, h9, h0, zero, tree, count]
    rfl

private def beforeLift (wide : 16 < 2^bits) (p : Pointers bits) : Phase M :=
  (seed wide p).link copyPhase

private def throughWindow (init : Phase M) (p : Pointers bits)
    (worker : Array (Instr bits 15)) : Program M :=
  join init.code (RamDataSliceAdapter.liftCode p.empty p.tree worker) init.haltPC init.haltFits

def build (n : Nat) (wide : 16 < 2^bits) (fit : arenaWords n ≤ 2^bits)
    (p : Pointers bits) : Program M :=
  throughWindow (beforeLift wide p) p
    (RamPairTreeBuild.build (hi := Nat.zero_le _) (hw := fit) wide).code

section Capacity

variable {x y : Nat} {hx : x ≤ 2^bits} {hy : y ≤ 2^bits}

open RamTreeBuildCapacity (pipeCons euler_capacity static_code_capacity)

private theorem ordered_capacity (wide : 16 < 2^bits) :
    (RamOrderedTreeBuild.build (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamOrderedTreeBuild.build (hi := Nat.zero_le _) (hw := hy) wide).code := by
  unfold RamOrderedTreeBuild.build
  exact pipeCons rfl (pipeCons (euler_capacity _) (pipeCons (static_code_capacity wide) rfl))

private theorem ordinary_capacity (wide : 16 < 2^bits) :
    (RamPairTreeBuild.build (hi := Nat.zero_le _) (hw := hx) wide).code =
      (RamPairTreeBuild.build (hi := Nat.zero_le _) (hw := hy) wide).code := by
  unfold RamPairTreeBuild.build
  exact pipeCons rfl (pipeCons rfl (pipeCons rfl (pipeCons (ordered_capacity wide) rfl)))

end Capacity

/-- The work window is supplied in registers, so resizing it changes
the memory interpretation but leaves the linked instructions fixed. -/
theorem build_capacity {u v : Nat} (wide : 16 < 2^bits)
    (uFit : arenaWords u ≤ 2^bits) (vFit : arenaWords v ≤ 2^bits) (p : Pointers bits) :
    build (hi := hi) (hw := hw) u wide uFit p = build (hi := hi) (hw := hw) v wide vFit p :=
  congrArg (throughWindow (beforeLift wide p) p) (ordinary_capacity (hx := uFit) (hy := vFit) wide)

def haltPC (n : Nat) (wide : 16 < 2^bits) (fit : arenaWords n ≤ 2^bits)
    (p : Pointers bits) : Nat :=
  (beforeLift (hi := hi) (hw := hw) wide p).code.size +
    exitAt (RamPairTreeBuild.build (hi := Nat.zero_le _) (hw := fit) wide).code

private theorem throughWindow_size (init : Phase M) (p : Pointers bits)
    (worker : Array (Instr bits 15)) :
    (throughWindow init p worker).size = init.code.size + 4*worker.size + 1 := by
  simp only [throughWindow, join, Array.size_append, Array.size_set]
  change init.code.size +
    ((RamDataSliceAdapter.liftCode p.empty p.tree worker).map (relocateInstr init.code.size)).size = _
  rw [Array.size_map, RamDataSliceAdapter.liftCode_size]
  omega

theorem codeSize (n : Nat) (wide : 16 < 2^bits) (fit : arenaWords n ≤ 2^bits)
    (p : Pointers bits) :
    (build (hi := hi) (hw := hw) n wide fit p).size = haltPC (hi := hi) (hw := hw) n wide fit p+1 :=
  throughWindow_size (beforeLift wide p) p _

theorem haltFits (n : Nat) (wide : 16 < 2^bits) (fit : arenaWords n ≤ 2^bits)
    (p : Pointers bits) :
    haltPC (hi := hi) (hw := hw) n wide fit p < (build (hi := hi) (hw := hw) n wide fit p).size :=
  (codeSize n wide fit p).symm ▸ Nat.lt_succ_self _

private theorem throughWindow_halt (init : Phase M) (p : Pointers bits)
    (worker : Array (Instr bits 15)) :
    (throughWindow init p worker)[init.code.size+4*worker.size]? = some .halt :=
  relocated_right init.code (RamDataSliceAdapter.liftCode p.empty p.tree worker)
      init.haltFits _ .halt (RamDataSliceAdapter.liftCode_exit p.empty p.tree worker)

theorem haltAt (n : Nat) (wide : 16 < 2^bits) (fit : arenaWords n ≤ 2^bits)
    (p : Pointers bits) :
    (build (hi := hi) (hw := hw) n wide fit p)[haltPC (hi := hi) (hw := hw) n wide fit p]? =
      some .halt :=
  throughWindow_halt (beforeLift wide p) p _

private theorem liftedProgram_eq {words : Nat} {fits : words ≤ 2^bits}
    (pin ptr : Word bits) (worker : Program (subLayout words fits)) :
    program (hi := hi) (hw := hw) words fits pin ptr worker =
      RamDataSliceAdapter.liftCode pin ptr worker := rfl

/-- Initialize the ordinary window from the original jump rows and build
both read-only tables directly inside that window. -/
theorem run_build {F : JumpForest} (valid : ValidJumpForest F) (positive : 0 < F.size)
    (W : Window F.size workCap) (p : Pointers bits)
    (wide : 16 < 2^bits) (word : workCap < 2^bits)
    {records : Nat} (rawBefore : records+3*F.size ≤ W.base)
    (p0 : p.empty.val < records) (p1 : p.tree.val < records) (distinct : p.empty.val ≠ p.tree.val)
    (input : Input M) (s : State M) (regs : InputAt W records s) (raw : Records records F s.data)
    {queryCap : Nat} (queryFit : queryCap ≤ 2^bits) :
    let fit : arenaWords F.size < 2^bits := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) W.fits) word
    let localFit := Nat.lt_of_le_of_lt (arena_fits positive) fit
    ∃ t work states, work ≤ 87000*(F.size*L F.size) ∧
      run (build F.size wide (Nat.le_of_lt fit) p) input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (build F.size wide (Nat.le_of_lt fit) p) input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧
      t.pc = haltPC (hi := hi) (hw := hw) F.size wide (Nat.le_of_lt fit) p ∧
      atCell t.data p.empty.val 0 ∧ atCell t.data p.tree.val W.base ∧
      RamTreeStaticBuild.Resident (banks F.size positive) (arena_fits positive) localFit
        (RamDropWeightInputs.validTree valid positive) (parent_earlier valid positive) queryFit (W.slot.view t.data) ∧
      (∀ j, j ≠ p.empty.val → j ≠ p.tree.val →
        j < W.base ∨ W.base+arenaWords F.size ≤ j → t.data[j]? = s.data[j]?) := by
  intro fit localFit
  let n := F.size
  let S := W.slot
  have r := W.fits
  have space : W.base+3+3*n ≤ workCap := by unfold arenaWords at r; omega
  obtain ⟨a, ra, one, src, dst, lim, zeroA, ptrA, countA, frameA⟩ :=
    run_seed W p positive wide word input s rawBefore p0 p1 distinct regs
  have sourceFit : records+3*n ≤ workCap := by omega
  obtain ⟨b, rb, copied, frameB, _⟩ := run_copy input a word sourceFit space (by omega) one src dst lim
  have liftPin : p.empty.val < S.base ∧ atCell b.data p.empty.val 0 := by
    refine ⟨by change _ < W.base; omega, ?_⟩
    unfold atCell
    rw [frameB _ (.inl (by omega))]
    exact zeroA
  have liftPtr : Pointer S p.tree b.data := by
    refine ⟨by change _ < W.base; omega, ?_⟩
    unfold atCell
    rw [frameB _ (.inl (by omega))]
    exact ptrA
  have wordRead (j : Nat) (inside : j < 3*n) :
      (S.view b.data)[3+j]? = s.data[records+j]? := by
    have h : 3+j < S.words := by change _ < arenaWords n; unfold arenaWords; omega
    rw [S.viewRead b.data_size h, ← Nat.add_assoc]
    change b.data[W.base+3+j]? = _
    rw [copied j inside,
      frameA _ (by omega) (by omega) (by omega)]
  have counts : atCell (S.view b.data) 2 n := by
    have small : 2 < S.words := by change _ < arenaWords n; unfold arenaWords; omega
    unfold atCell
    rw [S.viewRead b.data_size small, frameB _ (.inl (by change W.base+2 < W.base+3; omega))]
    exact countA
  have native : Records 3 F (S.view b.data) := by
    refine ⟨raw.valid, ?_, ?_, ?_, ?_⟩
    · rw [S.viewSize b.data_size]
      change _ ≤ arenaWords n
      unfold arenaWords
      omega
    · intro v bound
      rw [wordRead (3*v) (by omega)]
      exact raw.parent v bound
    · intro v bound
      rw [Nat.add_assoc, wordRead (1+3*v) (by omega), ← Nat.add_assoc]
      exact raw.depth v bound
    · intro v bound
      rw [Nat.add_assoc, wordRead (2+3*v) (by omega), ← Nat.add_assoc]
      exact raw.jump v bound
  let bound := 21730*(n*L n)
  let localCode : Program (subLayout S.words (Nat.le_of_lt fit)) := (RamPairTreeBuild.build
    (hi := Nat.zero_le _) (hw := Nat.le_of_lt fit) wide).code
  let Built (data : Array (Word bits)) :=
    RamTreeStaticBuild.Resident (banks n positive) (arena_fits positive) localFit
      (RamDropWeightInputs.validTree valid positive) (parent_earlier valid positive) queryFit data
  have localRun (u : State (subLayout S.words (Nat.le_of_lt fit))) (data : u.data = S.view b.data) :
      ∃ v work, work ≤ bound ∧ run localCode subInput work (Phase.initial u) = some ⟨v,work⟩ ∧
        Built v.data := by
    obtain ⟨v,w,_,cost,verified,_,_,resident⟩ := RamPairTreeBuild.run_build valid positive wide
      fit subInput u (data.symm ▸ counts) (data.symm ▸ native) queryFit
    exact ⟨v,w,cost,verified,resident⟩
  have baseFit : S.base < 2^bits := Nat.lt_of_le_of_lt (by have := S.fits; omega) word
  obtain ⟨c,w,_,cost,pc,rc,_,_,built,frameC⟩ :=
    RamWeightedSlices.run_inSlot input b S (Nat.le_of_lt fit) baseFit p.empty p.tree liftPin liftPtr
      localCode bound Built localRun
  let init := beforeLift (hi := hi) (hw := hw) wide p
  obtain ⟨d,_,same,memD,rd,_,_⟩ :=
    run_linked_pair (seed wide p) copyPhase.code (Nat.zero_lt_of_lt copyPhase.haltFits) ra rb
  have ranInit : run init.code input (16+(6*(3*n)+2)) (Phase.initial s) = some ⟨d,16+(6*(3*n)+2)⟩ := rd
  let liftedCode : Program M := RamDataSliceAdapter.liftCode p.empty p.tree localCode
  have positiveCode : 0 < liftedCode.size := by
    change 0 < (RamDataSliceAdapter.liftCode p.empty p.tree localCode).size
    rw [RamDataSliceAdapter.liftCode_size]
    omega
  have start : Phase.initial d = Phase.initial b := by
    cases d
    cases b
    simp [Phase.initial] at memD same ⊢
    exact ⟨same,memD⟩
  have rc' : run liftedCode input w (Phase.initial d) = some ⟨c,w⟩ := by
    have exactCode : liftedCode = program (hi := hi) (hw := hw) S.words (Nat.le_of_lt fit) p.empty p.tree localCode :=
      (liftedProgram_eq p.empty p.tree localCode).symm
    rw [start, exactCode]
    exact rc
  have atInit : d.pc = init.haltPC := by
    obtain ⟨_, last, _, h, _⟩ := run_has_steps_then_halt ranInit
    obtain ⟨fetch, same⟩ := halted_fetch_and_state h
    change d = last at same
    rw [same]
    exact init.uniqueHalt _ fetch
  obtain ⟨t,states,endPC,_,mem,ran,trace,peak⟩ :=
    run_join_at init.haltFits init.haltAt positiveCode ranInit atInit rc'
  let total := 16+(6*(3*n)+2)+w
  have nL : n ≤ n*L n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (one_le_L n)
  have budget : total ≤ 87000*(n*L n) := by dsimp [total,bound] at *; omega
  refine ⟨t,total,states,budget,ran,trace,peak,?_,?_,?_,?_,?_⟩
  · rw [endPC, pc]
    rfl
  · unfold atCell
    rw [mem, frameC _ (.inl liftPin.1)]
    exact liftPin.2
  · unfold atCell
    rw [mem, frameC _ (.inl liftPtr.1)]
    exact liftPtr.2
  · rwa [mem]
  · intro j h0 h1 outside
    have bypass : j < W.base+3 ∨ W.base+3+3*n ≤ j := by
      rcases outside with before | after
      · exact .inl (by omega)
      · right
        unfold arenaWords at after
        omega
    rw [mem, frameC j outside, frameB j bypass,
      frameA j h0 h1 (by rcases outside with before | after <;> unfold arenaWords at * <;> omega)]


/-- The ordinary builder's retained prefix can be queried in its final
location. Its raw records and other tables may remain in place. -/
theorem reader_ready {F : JumpForest} {valid : ValidJumpForest F} (positive : 0 < F.size)
    (W : Window F.size workCap) (p : Pointers bits) (word : workCap < 2^bits)
    (board : RamDropControl.Board bits workCap) (records : Nat) (scratch : Word bits)
    (before : W.base + RamPairBuiltTables.words (F := F) (banks F.size positive) ≤ board.base.val)
    (pBefore : p.tree.val < board.base.val) (sBefore : scratch.val < board.base.val)
    (s : State M)
    (built : RamTreeStaticBuild.Resident (banks F.size positive) (arena_fits positive)
      (Nat.lt_of_le_of_lt (Nat.le_trans (arena_fits positive)
        (Nat.le_trans (Nat.le_add_left _ _) W.fits)) word)
      (RamDropWeightInputs.validTree valid positive) (parent_earlier valid positive)
      (queryCap := board.scratch.slot.words)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) board.scratch.slot.fits) hw) (W.slot.view s.data))
    (packed : Records records F s.data) (recordsBefore : records + 3*F.size ≤ board.base.val)
    (readPtr : atCell s.data p.tree.val W.base) (boardPtr : atCell s.data scratch.val board.scratch.base) :
    let B := banks F.size positive
    let search := RamPairBuiltTables.readLayout B board W.base records p.tree scratch before pBefore sBefore
    let P := placement F.size (source B).limit
    let E := RamStaticTreeBanks.tourWords F.size
    ∃ R : RamPairCandidate.Resident search valid positive s,
      R.tables.length = E ∧ R.tables.firstBase = (source B).first ∧
      R.tables.visitBase = (source B).visits ∧ R.tables.header = P.header ∧
      R.tables.banks.euler.metadata.source = P.tourDepth ∧
      R.tables.banks.micro.base = P.minTable ∧
      R.tables.banks.euler.control = P.blockDesc+4*blockCount E (blockWidth E) := by
  intro B search P E
  let S := W.slot
  let len := RamPairBuiltTables.words (F := F) B
  have prefixFits : len ≤ S.words :=
    Nat.le_trans (RamStaticTreeBanks.retained_le_arena (source B)) (arena_fits positive)
  have prefixView : search.window.view s.data = (S.view s.data).extract 0 len := by
    apply Array.ext_getElem?
    intro j
    have size := S.viewSize s.data_size
    by_cases h : j < len
    · rw [search.window.viewRead s.data_size (show j < search.window.words from h), Array.getElem?_extract,
        size, Nat.min_eq_left prefixFits, Nat.sub_zero, ite_eq_left h, Nat.zero_add,
        S.viewRead s.data_size (Nat.lt_of_lt_of_le h prefixFits)]
      rfl
    · rw [Array.getElem?_eq_none (by rw [search.window.viewSize s.data_size]; exact Nat.le_of_not_gt h),
        Array.getElem?_extract, size, Nat.min_eq_left prefixFits, Nat.sub_zero, ite_eq_right h]
  exact RamPairBuiltTables.installed B (arena_fits positive)
    (Nat.lt_of_le_of_lt (Nat.le_trans (arena_fits positive)
      (Nat.le_trans (Nat.le_add_left _ _) W.fits)) word)
    positive board W.base records p.tree scratch before pBefore sBefore (parent_earlier valid positive)
    s (S.view s.data) built prefixView packed recordsBefore readPtr boardPtr


end PaperB.StaticLookup.RamPairTreeWindow
