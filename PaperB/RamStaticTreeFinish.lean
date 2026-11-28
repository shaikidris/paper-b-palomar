module

public import PaperB.RamJumpTableBuild

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

namespace PaperB.StaticLookup.RamStaticTreeFinish

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamStaticTreeBanks (Source banks ladderBanks placement tourWords)
open RamTreeLayoutInit (Initialized controlBase directoryWords)
open RamLayoutStraight (Op Image Fits eval phase)
open OracleContract (L)
open LabelledQuotient (ValidDepthTree)

variable {bits inputCap workCap N base : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw
local notation "E" => tourWords N
local notation "W" => blockWidth E
local notation "K" => blockCount E W
local notation "D" => Nat.log2 K + 1

/-- The final reader and ladder setup use the same six-word source
    directory as the other tree constructors. -/
structure SourceAddresses (S : Source N) (base : Nat) (data : Array (Word bits)) : Prop where
  rank : atCell data (base - 6) S.rank
  parent : atCell data (base - 5) S.parent
  depth : atCell data (base - 4) S.depth
  first : atCell data (base - 2) S.first
  visits : atCell data (base - 1) S.visits

private def lit (wide : 16 < 2 ^ bits) (n : Nat) (bound : n < 16) : Word bits :=
  ⟨n, Nat.lt_trans bound wide⟩

private def field (wide : 16 < 2 ^ bits) (slot : Nat) (valid : slot < 16) (dest : Fin 15) : List (Op bits) :=
  [.constant 14 (lit wide slot valid), .add 14 12 14, .read dest 14]

private def sourceField (wide : 16 < 2 ^ bits) (slot : Nat) (valid : slot < 16) (dest : Fin 15) : List (Op bits) :=
  [.constant 14 (lit wide slot valid), .subtract 14 12 14, .read dest 14]

private def macroPosition (wide : 16 < 2 ^ bits) : List (Op bits) :=
  field wide 2 (by decide) 5 ++
  [.constant 14 (lit wide 6 (by decide)), .subtract 14 5 14, .read 1 14,
    .constant 14 (lit wide 5 (by decide)), .subtract 14 5 14, .read 0 14,
    .add 5 5 1, .add 5 5 1, .add 5 5 0, .add 5 5 0,
    .constant 14 (lit wide 1 (by decide)), .subtract 5 5 14]

/-- Prepare both the header fields and the directory register that the
    header writer preserves for the ladder. -/
private def headerOps (wide : 16 < 2 ^ bits) : List (Op bits) :=
  [.constant 14 (lit wide 1 (by decide)), .subtract 14 4 14, .read 12 14] ++
  macroPosition wide ++ sourceField wide 2 (by decide) 0 ++ field wide 0 (by decide) 2 ++
  field wide 4 (by decide) 3 ++ field wide 10 (by decide) 7 ++ field wide 11 (by decide) 4 ++
  [.subtract 4 4 7] ++
  sourceField wide 1 (by decide) 6 ++ sourceField wide 4 (by decide) 8 ++
  field wide 5 (by decide) 9 ++ field wide 8 (by decide) 10 ++ field wide 6 (by decide) 11 ++
  field wide 9 (by decide) 13 ++
  [.subtract 7 13 10, .add 1 7 7, .add 7 9 1, .constant 14 (lit wide 1 (by decide)),
    .subtract 1 1 14, .add 1 2 1]

def headerSetup (wide : 16 < 2 ^ bits) : Phase M := phase (headerOps wide)

private theorem reg_same (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem reg_other (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem cell_same (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem array_congr {a b : Array (Word bits)}
    (same : ∀ p : Nat, (a[p]?).map Fin.val = (b[p]?).map Fin.val) : a = b := by
  apply Array.ext_getElem?
  intro p
  exact Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h) (same p)

set_option linter.unusedSimpArgs false in
theorem run_headerSetup (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords) (baseFit : 6 ≤ base)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    (ctrl : (reg s 4).val = (placement N S.limit).jumpControl)
    (saved : atCell s.data ((placement N S.limit).levelControl + 4) base)
    (initialized : Initialized N base s.data) (source : SourceAddresses S base s.data) :
    let B := banks S pos room
    ∃ t, run (headerSetup wide).code input 59 (Phase.initial s) = some ⟨t, 59⟩ ∧
      (reg t 12).val = base ∧ (reg t 13).val = B.header ∧ (reg t 14).val = 1 ∧
      (∀ i, (reg t (RamLevelDescriptor.fieldReg i)).val = B.fields i) ∧ t.data = s.data := by
  intro B
  let P := placement N S.limit
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have back : I.reg 4 = P.jumpControl := ctrl
  have slot : P.jumpControl - 1 = P.levelControl + 4 := rfl
  have link : I.cell (P.levelControl + 4) = some base := saved
  have coord : placement N (base + directoryWords) = P := congrArg (placement N) uses.symm
  have a0 : I.cell base = some P.tourDepth := by
    have h := initialized.addresses ⟨0, by decide⟩; rw [coord] at h; exact h
  have a2 : I.cell (base + 2) = some P.macroBase := by
    have h := initialized.addresses ⟨2, by decide⟩; rw [coord] at h; exact h
  have a4 : I.cell (base + 4) = some P.levelTable := by
    have h := initialized.addresses ⟨4, by decide⟩; rw [coord] at h; exact h
  have a5 : I.cell (base + 5) = some P.bottom := by
    have h := initialized.addresses ⟨5, by decide⟩; rw [coord] at h; exact h
  have a6 : I.cell (base + 6) = some P.jumpDir := by
    have h := initialized.addresses ⟨6, by decide⟩; rw [coord] at h; exact h
  have a8 : I.cell (base + 8) = some P.log := by
    have h := initialized.addresses ⟨8, by decide⟩; rw [coord] at h; exact h
  have a9 : I.cell (base + 9) = some P.header := by
    have h := initialized.addresses ⟨9, by decide⟩; rw [coord] at h; exact h
  have a10 : I.cell (base + 10) = some P.minHeights := by
    have h := initialized.addresses ⟨10, by decide⟩; rw [coord] at h; exact h
  have a11 : I.cell (base + 11) = some P.minControl := by
    have h := initialized.addresses ⟨11, by decide⟩; rw [coord] at h; exact h
  have c6 : I.cell (P.macroBase - 6) = some (K + 1) := by
    have h := initialized.controls ⟨1, by decide⟩
    have addr : P.macroBase - 6 = controlBase N (base + directoryWords) + 1 := by
      change P.macroBase - 6 = base + directoryWords + 2 * E + 4 * K + 1
      dsimp [P, placement]; omega
    rw [addr]; exact h
  have c5 : I.cell (P.macroBase - 5) = some D := by
    have h := initialized.controls ⟨2, by decide⟩
    have addr : P.macroBase - 5 = controlBase N (base + directoryWords) + 2 := by
      change P.macroBase - 5 = base + directoryWords + 2 * E + 4 * K + 2
      dsimp [P, placement]; omega
    rw [addr]; exact h
  have f1 : I.cell (base - 1) = some S.visits := source.visits
  have f2 : I.cell (base - 2) = some S.first := source.first
  have f4 : I.cell (base - 4) = some S.depth := source.depth
  have size : P.header - P.log = N := Nat.add_sub_cancel_left _ _
  have span : P.minControl - P.minHeights = W := Nat.add_sub_cancel_left _ _
  have length : N + N - 1 = E := by unfold tourWords; omega
  have lo := S.firstFit
  have visits := S.visitsFit
  have depth := S.depthFit
  have endCap : P.endOfArena ≤ workCap := room
  have endFit : P.endOfArena < 2 ^ bits := fit
  have blockPos : 0 < K := by simp [blockCount]
  have cells : P.macroBase + (2 * (K + 1) + 2 * D) ≤ P.minTable := by
    dsimp [P, placement, RamMacroMinimum.payloadWords]
    omega
  have tourFit : P.tourDepth + E < P.endOfArena := by dsimp [P, placement]; omega
  have ladderFit : P.bottom + (N + N) < P.endOfArena := by dsimp [P, placement]; omega
  have endHeaders : P.header + 12 < P.endOfArena := by dsimp [P, placement]; omega
  have lastControl : P.jumpControl < P.endOfArena := by dsimp [P, placement]; omega
  have widthOrder : P.minHeights ≤ P.minControl := by dsimp [P, placement]; omega
  have sizeOrder : P.log ≤ P.header := by dsimp [P, placement]; omega
  have placementOrder : base + 15 < P.tourDepth ∧ P.tourDepth + 7 ≤ P.macroBase ∧
      P.macroBase ≤ P.minTable ∧ P.minTable ≤ P.levelTable ∧ P.levelTable ≤ P.bottom ∧
      P.bottom ≤ P.jumpDir ∧ P.jumpDir ≤ P.log ∧ P.header ≤ P.minHeights ∧
      P.minHeights ≤ P.minControl ∧ P.minControl ≤ P.jumpControl := by
    dsimp [P, placement, directoryWords] at uses ⊢
    omega
  have safe : Fits workCap (headerOps wide) I := by
    simp (disch := decide) only [headerOps, macroPosition, field, sourceField, lit, List.cons_append,
      List.nil_append, Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same, Fin.val_mk,
      back, slot, link, a0, a2, a4, a5, a6, a8, a9, a10, a11, c6, c5, f1, f2, f4,
      span, size, length, Nat.add_zero, Option.isSome_some, Option.getD_some, true_and, and_true]
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := placementOrder
    omega
  obtain ⟨t, _, ran, _, _, built⟩ := RamLayoutStraight.run_phase input s (headerOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  have positionEq : P.macroBase + (K + 1) + (K + 1) + D + D - 1 =
      B.euler.euler.metadata.positionMinimum := by
    change _ = P.macroBase + (K + 1) + D + D + K
    omega
  have bottomEq : P.bottom + (N + N) = B.ladder.directory := by
    change _ = P.bottom + N + N
    omega
  have ready (i : Fin 12) : (reg t (RamLevelDescriptor.fieldReg i)).val = B.fields i := by
    have within := i.isLt
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [built.1]
      simp (disch := decide) only [eval, headerOps, macroPosition, field, sourceField, lit,
        List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, Op.eval, reg_same,
        reg_other, cell_same, Fin.val_mk, RamLevelDescriptor.fieldReg, back, slot, link,
        a0, a2, a4, a5, a6, a8, a9, a10, a11, c6, c5, f1, f2, f4,
        span, size, length, Option.getD_some, positionEq, bottomEq, Nat.add_zero]
      try rfl
  refine ⟨t, ran, ?_, ?_, ?_, ready, array_congr built.2⟩
  all_goals
    rw [built.1]
    simp (disch := decide) only [eval, headerOps, macroPosition, field, sourceField, lit,
      List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, Op.eval, reg_same,
      reg_other, cell_same, Fin.val_mk, back, slot, link, a9, Option.getD_some]
    try rfl

private def ladderOps (wide : 16 < 2 ^ bits) : List (Op bits) :=
  sourceField wide 6 (by decide) 0 ++ sourceField wide 5 (by decide) 1 ++
  sourceField wide 4 (by decide) 2 ++ field wide 5 (by decide) 3 ++
  field wide 8 (by decide) 5 ++ field wide 9 (by decide) 6 ++
  [.subtract 6 6 5, .add 4 3 6, .constant 5 0,
    .constant 7 (lit wide 1 (by decide)), .constant 8 0, .read 14 0]

def ladderSetup (wide : 16 < 2 ^ bits) : Phase M := phase (ladderOps wide)

set_option linter.unusedSimpArgs false in
theorem run_ladderSetup (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords) (baseFit : 6 ≤ base)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    {order : LadderHeights.Order root parent}
    (dir : (reg s 12).val = base) (initialized : Initialized N base s.data)
    (source : SourceAddresses S base s.data)
    (tree : RamLadder.TreeAt (ladderBanks S room) root parent depth order s.data) :
    ∃ t, run (ladderSetup wide).code input 25 (Phase.initial s) = some ⟨t, 25⟩ ∧
      RamLadder.BasesAt (ladderBanks S room) t ∧ (reg t 6).val = N ∧ (reg t 5).val = 0 ∧
      (reg t 7).val = 1 ∧ (reg t 14).val = root.val ∧ (reg t 8).val = 0 ∧ t.data = s.data := by
  let P := placement N S.limit
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have directory : I.reg 12 = base := dir
  have coord : placement N (base + directoryWords) = P := congrArg (placement N) uses.symm
  have a5 : I.cell (base + 5) = some P.bottom := by
    have h := initialized.addresses ⟨5, by decide⟩; rw [coord] at h; exact h
  have a8 : I.cell (base + 8) = some P.log := by
    have h := initialized.addresses ⟨8, by decide⟩; rw [coord] at h; exact h
  have a9 : I.cell (base + 9) = some P.header := by
    have h := initialized.addresses ⟨9, by decide⟩; rw [coord] at h; exact h
  have f6 : I.cell (base - 6) = some S.rank := source.rank
  have f5 : I.cell (base - 5) = some S.parent := source.parent
  have f4 : I.cell (base - 4) = some S.depth := source.depth
  have rootAtZero : order.atRank ⟨0, pos⟩ = root := by
    by_cases eq : order.atRank ⟨0, pos⟩ = root
    · exact eq
    · have earlier := order.parent_before _ eq
      rw [order.rank_at] at earlier
      exact (Nat.not_lt_zero _ earlier).elim
  have first : I.cell S.rank = some root.val := by
    have h := tree.atRank ⟨0, pos⟩
    rw [rootAtZero] at h
    exact h
  have nValue : P.header - P.log = N := Nat.add_sub_cancel_left _ _
  have lo := S.rankFit
  have endCap : P.endOfArena ≤ workCap := room
  have endFit : P.endOfArena < 2 ^ bits := fit
  have orderAddr : base + 9 < S.limit ∧ S.limit ≤ P.bottom ∧ P.bottom + N < P.endOfArena ∧
      P.log ≤ P.header := by dsimp [P, placement, directoryWords] at uses ⊢; omega
  have safe : Fits workCap (ladderOps wide) I := by
    simp (disch := decide) only [ladderOps, field, sourceField, lit, List.cons_append, List.nil_append,
      Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same, Fin.val_mk, directory,
      a5, a8, a9, f6, f5, f4, first, nValue, Option.isSome_some, Option.getD_some, true_and, and_true]
    obtain ⟨_, _, _, _⟩ := orderAddr
    omega
  obtain ⟨t, _, ran, _, _, built⟩ := RamLayoutStraight.run_phase input s (ladderOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, array_congr built.2⟩
  all_goals
    rw [built.1]
    simp (disch := decide) only [eval, ladderOps, field, sourceField, lit, List.cons_append,
      List.nil_append, List.foldl_cons, List.foldl_nil, Op.eval, reg_same, reg_other, cell_same,
      Fin.val_mk, directory, a5, a8, a9, f6, f5, f4, first, nValue, Option.getD_some]
    try rfl

open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

private theorem tour_positive (pos : 0 < N) : 0 < E := by unfold tourWords; omega

def phases (wide : 16 < 2 ^ bits) : List (Phase M) :=
  [headerSetup wide, RamLevelDescriptor.writePhase, ladderSetup wide, RamLadder.ladderBuildPhase]

/-- Write the descriptor while the jump continuation is available. The
    ladder uses the preserved directory register and writes in a disjoint
    region, so the final payload has the same header and earlier tables. -/
theorem run_afterJump (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords) (baseFit : 6 ≤ base)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tour : EulerColumns root parent E) (order : LadderHeights.Order root parent)
    (tree : ValidDepthTree root parent depth)
    (source : SourceAddresses S base s.data)
    (cols : RamEulerLCA.Columns tour S.first S.visits s.data)
    (ladderSource : RamLadder.TreeAt (ladderBanks S room) root parent depth order s.data)
    (F : JumpForest) (valid : ValidJumpForest F) (model : RamBoundaryLevel.JumpTree F parent depth)
    (tables : RamJumpTableBuild.Tables S pos room base F tour.vertex
      (fun i => depth (tour.vertex i)) s.data)
    (ctrl : (reg s 4).val = (placement N S.limit).jumpControl) :
    let B := banks S pos room
    ∃ t work states, work ≤ 67 * N + 120 ∧
      run (pipeline (phases (hi := hi) (hw := hw) wide)) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (pipeline (phases (hi := hi) (hw := hw) wide)) input (Phase.initial s) states
        ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      RamLevelSeal.Finished (depth := depth) B tour order (blockWidth_pos E) (tour_positive pos) F t.data ∧
      RamLevelDescriptor.Retained t.data B.header B.fields ∧
      RamTreeLayoutInit.AddressWords N base t.data ∧
      (∀ addr < base, t.data[addr]? = s.data[addr]?) := by
  intro B
  let P := placement N S.limit
  let T := ladderBanks S room
  have dirBefore : base + directoryWords ≤ P.bottom := by dsimp [P, placement]; omega
  have controlBefore : controlBase N (base + directoryWords) + 7 ≤ P.bottom := by
    change (base + directoryWords + 2 * E + 4 * K) + 7 ≤ _
    dsimp [P, placement]
    omega
  obtain ⟨a, runA, dirA, header, one, fields, memoryA⟩ :=
    run_headerSetup wide input s S pos uses baseFit room fit ctrl tables.sampled.resume
      tables.sampled.directory source
  have headerCap : B.header + 12 ≤ workCap := by
    change P.header + 12 ≤ _
    exact Nat.le_trans (RamStaticTreeBanks.retained_le_arena S) room
  have headerWord : B.header + 12 < 2 ^ bits :=
    Nat.lt_of_le_of_lt (RamStaticTreeBanks.retained_le_arena S) fit
  obtain ⟨b, _, runB, _, _, wrote, frameB, registersB⟩ :=
    RamLevelDescriptor.run_write input a headerCap headerWord header one fields
  have dirB : (reg b 12).val = base := (congrArg Fin.val (registersB 12 (by change (12 : Fin 15) ≠ 13; decide))).trans dirA
  have oldBefore (addr : Nat) (early : addr < B.header) : b.data[addr]? = s.data[addr]? := by
    rw [frameB _ (Or.inl early), memoryA]
  have left : P.bottom ≤ B.header := by change _ ≤ P.header; dsimp [P, placement]; omega
  have addressesB : SourceAddresses S base b.data := by
    constructor
    all_goals
      unfold atCell
      rw [oldBefore _ (by omega)]
      first | exact source.rank | exact source.parent | exact source.depth | exact source.first | exact source.visits
  have directoryB : Initialized N base b.data := by
    constructor
    · intro i
      rw [oldBefore _ (by have := i.isLt; omega)]
      exact tables.sampled.directory.addresses i
    · intro i
      rw [oldBefore _ (by have := i.isLt; omega)]
      exact tables.sampled.directory.controls i
  have treeB : RamLadder.TreeAt T root parent depth order b.data :=
    ladderSource.keep (fun x h => oldBefore x (by change x < P.bottom at h; omega))
  obtain ⟨c, runC, setup, count, zero, unit, rootWord, start, memoryC⟩ :=
    run_ladderSetup wide input b S pos uses baseFit room fit dirB directoryB addressesB treeB
  have roomT : T.childBase + 4 * N ≤ workCap := RamStaticTreeBanks.ladder_room S room
  have jumpEnd : T.childBase + 4 * N = P.jumpDir := by
    change P.bottom + N + 4 * N = P.bottom + 5 * N
    omega
  have wordT : T.childBase + 4 * N < 2 ^ bits := by
    rw [jumpEnd]
    apply Nat.lt_of_le_of_lt _ fit
    dsimp [P, placement]
    omega
  have contiguous : T.childBase = T.bottomBase + N := rfl
  obtain ⟨d, ladderWork, _, ladderCost, runD, _, _, _, ladder, frameD⟩ :=
    RamLadder.run_ladderBuild input tree roomT wordT contiguous c setup count zero unit rootWord start
      (by rw [memoryC]; exact treeB)
  have untouched (addr : Nat) (safe : addr < P.bottom ∨ P.jumpDir ≤ addr) :
      d.data[addr]? = b.data[addr]? := by
    rw [frameD _ (by
      change addr < P.bottom ∨ P.bottom + N + 2 * N + 2 * N ≤ addr
      dsimp [P, placement] at safe ⊢
      omega), memoryC]
  have oldCells (addr : Nat) (safe : addr < P.bottom ∨ P.jumpDir ≤ addr ∧ addr < P.header) :
      d.data[addr]? = s.data[addr]? := by
    rcases safe with early | tail
    · rw [untouched _ (Or.inl early), oldBefore _ (by omega)]
    · rw [untouched _ (Or.inr tail.1), oldBefore _ tail.2]
  have entire : RamLevelSeal.Finished (depth := depth) B tour order
      (blockWidth_pos E) (tour_positive pos) F d.data := by
    constructor
    · have firstBound := S.firstFit
      have visitBound := S.visitsFit
      exact cols.retained P.bottom (by dsimp [P, placement]; omega) (by dsimp [P, placement]; omega)
        (fun a h => oldCells a (Or.inl h))
    · apply RamStaticEulerSeal.filled_prefix tables.euler
      intro x h
      change x < P.levelTable at h
      exact oldCells x (Or.inl (by dsimp [P, placement] at h ⊢; omega))
    · apply RamJumpTableBuild.preserveMicroTable tables.micro
      intro x h
      change x < P.bottom at h
      exact oldCells x (Or.inl h)
    · exact ladder
    · constructor
      · intro i h
        rw [oldCells _ (Or.inr (by
          change P.jumpDir ≤ P.jumpDir + i.val ∧ P.jumpDir + i.val < P.header
          dsimp [P, placement]
          have hi := i.isLt
          omega))]
        exact tables.sampled.jumps.directory i h
      · intro i k h hk
        rw [oldCells _ (Or.inr (by
          change P.jumpDir ≤ P.jumpRows + i.val * L E + k ∧ P.jumpRows + i.val * L E + k < P.header
          have rowLimit := Nat.mul_le_mul_right (L E) (Nat.succ_le_of_lt i.isLt)
          rw [Nat.succ_mul] at rowLimit
          dsimp [P, placement]
          omega))]
        exact tables.sampled.jumps.rows i k h hk
    · intro j hj
      unfold atCell
      change (d.data[P.log + j]?).map Fin.val = _
      rw [oldCells _ (Or.inr (by dsimp [P, placement]; omega))]
      exact tables.logs j hj
    · exact model
    · exact valid
    · exact RamStaticTreeBanks.slots_cover pos
  have retained : RamLevelDescriptor.Retained d.data B.header B.fields := by
    intro i
    unfold atCell
    rw [untouched _ (Or.inr (by change P.jumpDir ≤ P.header + i.val; dsimp [P, placement]; omega))]
    exact wrote i
  let work := 59 + (24 + (25 + (ladderWork + 1)))
  have execution : PhasesRun input (phases wide) s (Phase.initial d) work :=
    .cons runA (.cons runB (.cons runC (.cons runD .nil)))
  obtain ⟨t, states, _, same, ran, trace, peak⟩ := run_pipeline execution
  refine ⟨t, work, states, by dsimp only [work]; omega, ran, trace, peak, ?_, ?_, ?_, ?_⟩
  · rw [same, Phase.initial_data]
    exact entire
  · rw [same, Phase.initial_data]
    exact retained
  · intro i
    rw [same, Phase.initial_data, oldCells _ (Or.inl (by have := i.isLt; omega))]
    exact tables.sampled.directory.addresses i
  · intro x h
    rw [same, Phase.initial_data]
    exact oldCells x (Or.inl (by omega))

open RamForestProgram.DepthSeek (Records)

/-- These packed columns precede the address directory that construction
    fills. The other two source bounds are supplied by the Euler entry. -/
structure SourceBounds (S : Source N) (base : Nat) : Prop where
  rank : S.rank + N ≤ base
  parent : S.parent + N ≤ base
  first : S.first + N ≤ base
  records : S.records + 3 * N ≤ base

def buildPhase (wide : 16 < 2 ^ bits) : Phase M :=
  (RamJumpTableBuild.buildPhase wide).link (pipelinePhase (phases wide))

/-- One static-tree construction trace from the measured, packed source
    columns. The exact same retained prefix serves both constant-time
    readers with their own query scratch capacity. -/
theorem run_build (wide : 16 < 2 ^ bits) (input : Input M) (s : State M)
    (S : Source N) (pos : 0 < N) (uses : S.limit = base + directoryWords)
    (room : (placement N S.limit).endOfArena ≤ workCap)
    (fit : (placement N S.limit).endOfArena < 2 ^ bits)
    (n : (reg s 0).val = N) (directory : (reg s 1).val = base)
    (dims : RamTreeDimensions.Measured N s) (sizes : RamTreeTableSizes.Sized N s)
    (source : RamEulerTableBuild.SourcesAt S base s.data) (bounds : SourceBounds S base)
    (addresses : SourceAddresses S base s.data) (recordsAt : atCell s.data (base - 3) S.records)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tour : EulerColumns root parent E) (order : LadderHeights.Order root parent)
    (tree : ValidDepthTree root parent depth) (F : JumpForest) (model : RamBoundaryLevel.JumpTree F parent depth)
    (records : Records S.records F s.data)
    (cols : RamEulerLCA.Columns tour S.first S.visits s.data)
    (ladderSource : RamLadder.TreeAt (ladderBanks S room) root parent depth order s.data)
    {queryCap : Nat} (queryFit : queryCap ≤ 2 ^ bits) :
    let B := banks S pos room
    let retainedWords := B.header + 12
    let retainedFit : retainedWords ≤ 2 ^ bits :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt (RamStaticTreeBanks.retained_le_arena S) fit)
    ∃ t work states, work ≤ 21200 * (N * L N) ∧
      run (buildPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ x < base, t.data[x]? = s.data[x]?) ∧
      RamTreeLayoutInit.AddressWords N base t.data ∧
      ∃ fits : retainedWords ≤ t.data.size,
        let retained := RamStaticEulerSeal.prefixInput (hi := retainedFit) (hw := queryFit) t.data fits
        Nonempty (RamLevelQuery.Payload (depth := depth) retained B.header tour order
          (blockWidth_pos E) (tour_positive pos)) ∧
        RamStaticEulerTables.QueryPayload B.euler retained (fun i => depth (tour.vertex i))
          (blockWidth_pos E) (Fin.pos (tour.first root)) ∧
        RamEulerLCA.Columns tour B.firstBase B.visitBase retained.words := by
  intro B retainedWords retainedFit
  let first := RamJumpTableBuild.buildPhase (hi := hi) (hw := hw) wide
  let suffix := pipelinePhase (phases (hi := hi) (hw := hw) wide)
  obtain ⟨a, jumpWork, _, jumpCost, ranA, _, _, tables, ctrl, sourceFrame⟩ :=
    RamJumpTableBuild.run_build wide input s S pos uses room fit n directory dims sizes source
      bounds.records recordsAt F model.size records tour.vertex depth cols.visit ladderSource.depth
  have addressA : SourceAddresses S base a.data := by
    have b := source.baseFit
    constructor
    all_goals
      unfold atCell
      rw [sourceFrame _ (by omega)]
      first | exact addresses.rank | exact addresses.parent | exact addresses.depth |
        exact addresses.first | exact addresses.visits
  have colsA := cols.retained base bounds.first (by have := source.visitsFit; omega) sourceFrame
  have treeA : RamLadder.TreeAt (ladderBanks S room) root parent depth order a.data := by
    constructor
    · intro j
      change atCell a.data (S.rank + j.val) _
      unfold atCell
      rw [sourceFrame _ (by have := bounds.rank; have := j.isLt; omega)]
      exact ladderSource.atRank j
    · intro j
      change atCell a.data (S.parent + j.val) _
      unfold atCell
      rw [sourceFrame _ (by have := bounds.parent; have := j.isLt; omega)]
      exact ladderSource.parent j
    · intro j
      change atCell a.data (S.depth + j.val) _
      unfold atCell
      rw [sourceFrame _ (by have := source.depthFit; have := j.isLt; omega)]
      exact ladderSource.depth j
  obtain ⟨b, finishWork, _, finishCost, ranB, _, _, complete, header, directoryB, earlier⟩ :=
    run_afterJump wide input a S pos uses source.baseFit room fit tour order tree addressA colsA treeA
      F records.valid model tables ctrl
  have suffixRun : run suffix.code input finishWork (Phase.initial a) = some ⟨b, finishWork⟩ := by
    simpa only [suffix, pipelinePhase_code] using ranB
  obtain ⟨t, states, _, data, ran, trace, peak⟩ := run_linked_pair first suffix.code
    (Nat.zero_lt_of_lt suffix.haltFits) ranA suffixRun
  have logN : N ≤ N * L N := Nat.le_mul_of_pos_right N (OracleContract.one_le_L N)
  have cost : jumpWork + finishWork ≤ 21200 * (N * L N) := by omega
  have finishes : RamLevelSeal.Finished (depth := depth) B tour order
      (blockWidth_pos E) (tour_positive pos) F t.data := by rw [data]; exact complete
  have headerT : RamLevelDescriptor.Retained t.data B.header B.fields := by rw [data]; exact header
  have fits : retainedWords ≤ t.data.size := by
    rw [t.data_size]
    exact Nat.le_trans (RamStaticTreeBanks.retained_le_arena S) room
  have below := RamStaticTreeBanks.below_header S pos room tree order
  refine ⟨t, jumpWork + finishWork, states, cost, ran, trace, peak, ?_, ?_, fits, ?_, ?_⟩
  · intro x h
    rw [data, earlier _ h, sourceFrame _ h]
  · rwa [data]
  · exact ⟨RamLevelSeal.payload finishes below fits (Nat.le_refl _) (fun _ _ => rfl) headerT⟩
  · exact RamLevelSeal.lca_payload finishes below fits (Nat.le_add_right _ _) (fun _ _ => rfl)
      (fun _ positive available => RamStaticTreeBanks.levels_cover positive available)

end PaperB.StaticLookup.RamStaticTreeFinish
