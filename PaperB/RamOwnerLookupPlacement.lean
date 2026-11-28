module

public import PaperB.RamQuotientArena

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamOwnerLookupPlacement

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamLayoutStraight (Op Image Fits eval)
open RamQuotientSeed (image opsPhase run_ops)
open RamWeightedSlices (outerLayout sliceWords totalWords)
open RamForestProgram.RawBuild (ranksBase orderBase stampsBase indegBase csrArenaWords)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- Owner-dependent constructor operands. Cells 0 through 21 are used by
the original constructor and the rank column starts at or above cell 34. -/
def firstCell : Nat := 22

def cellCount : Nat := 11

def occurrence (floor n : Nat) : Nat := floor + 4 + 5 * n

def dropDirectory (floor n : Nat) : Nat := occurrence floor n + 4 + 16 * n

def occurrenceDirectory (floor n : Nat) : Nat := dropDirectory floor n + 9

def dropWindow (floor n : Nat) : Nat := occurrenceDirectory floor n + 9

def lowerWindow (floor n : Nat) : Nat := dropWindow floor n + sliceWords n

def upperWindow (floor n : Nat) : Nat := lowerWindow floor n + sliceWords (4 * n + 1)

def scratch (floor n : Nat) : Nat :=
  upperWindow floor n + sliceWords (4 * n + 1) + RamPairTreeBuild.arenaWords n + 8

/-- Exact values of the words consumed by the owner-local constructor. -/
def operands (n floor records bases top : Nat) : List (Nat × Nat) :=
  [(22, floor), (23, records), (24, occurrence floor n), (25, dropWindow floor n),
   (26, lowerWindow floor n), (27, upperWindow floor n), (28, top),
   (29, dropDirectory floor n), (30, occurrenceDirectory floor n), (31, bases),
   (32, scratch floor n)]

def TableAt (data : Array (Word bits)) (n floor records bases top : Nat) : Prop :=
  ∀ row ∈ operands n floor records bases top, (data[row.1]?).map Fin.val = some row.2

theorem table_before_ranks {n m : Nat} (large : 3 ≤ n) :
    firstCell + cellCount ≤ ranksBase n m := by
  unfold firstCell cellCount ranksBase orderBase stampsBase indegBase csrArenaWords
  omega

private def lit (wide : 2500 < 2 ^ bits) (v : Nat) (h : v ≤ 2500) : Word bits :=
  ⟨v, Nat.lt_of_le_of_lt h wide⟩

/-- Registers 0 through 4 supply the count, arena floor, map-record
address, sealed-base address and rank ceiling. The arithmetic schedule
uses doubling for all fixed multipliers. -/
private def calculate (wide : 2500 < 2 ^ bits) : List (Op bits) :=
  [.add 14 0 0, .add 14 14 14, .add 14 14 0,
   .constant 6 (lit wide 4 (by decide)), .add 7 1 6, .add 7 7 14,
   .add 5 0 0, .add 5 5 5, .add 5 5 5, .add 5 5 5,
   .add 8 7 6, .add 8 8 5,
   .constant 6 (lit wide 9 (by decide)), .add 9 8 6, .add 10 9 6,
   .add 5 14 14, .add 5 5 5, .add 5 5 14] ++
  List.replicate 6 (.add 5 5 5) ++
  [.constant 6 (lit wide 900 (by decide)), .add 11 10 5, .add 11 11 6,
   .add 6 5 5, .add 6 6 6, .constant 14 (lit wide 2500 (by decide)),
   .add 6 6 14, .add 12 11 6, .add 13 12 6, .add 13 13 5,
   .constant 14 (lit wide 8 (by decide)), .add 13 13 14]

private def stores (wide : 2500 < 2 ^ bits) : List (Op bits) :=
  [.constant 6 (lit wide 22 (by decide)), .store 6 1,
   .constant 6 (lit wide 23 (by decide)), .store 6 2,
   .constant 6 (lit wide 24 (by decide)), .store 6 7,
   .constant 6 (lit wide 25 (by decide)), .store 6 10,
   .constant 6 (lit wide 26 (by decide)), .store 6 11,
   .constant 6 (lit wide 27 (by decide)), .store 6 12,
   .constant 6 (lit wide 28 (by decide)), .store 6 4,
   .constant 6 (lit wide 29 (by decide)), .store 6 8,
   .constant 6 (lit wide 30 (by decide)), .store 6 9,
   .constant 6 (lit wide 31 (by decide)), .store 6 3,
   .constant 6 (lit wide 32 (by decide)), .store 6 13]

/-- A fixed ROM, independent of the current owner's sizes and offsets. -/
def prepare (wide : 2500 < 2 ^ bits) : Phase M :=
  opsPhase (calculate wide ++ stores wide)

structure Registers (s : State M) (n floor records bases top : Nat) : Prop where
  count : (image s).reg 0 = n
  floor : (image s).reg 1 = floor
  records : (image s).reg 2 = records
  bases : (image s).reg 3 = bases
  top : (image s).reg 4 = top

private theorem calculate_fits (wide : 2500 < 2 ^ bits) (I : Image)
    (room : I.reg 1 + RamQuotientArena.extraWords (I.reg 0) ≤ workCap)
    (word : workCap < 2 ^ bits) :
    Fits workCap (calculate wide) I := by
  unfold RamQuotientArena.extraWords at room
  rw [RamWeightedSlices.totalWords_eq] at room
  unfold RamPairTreeBuild.arenaWords at room
  simp [calculate, List.replicate_succ, Fits, Op.fits, Op.eval, Image.setReg, lit] <;> omega

private theorem stores_fits (wide : 2500 < 2 ^ bits) (I : Image) (room : 33 ≤ workCap) :
    Fits workCap (stores wide) I := by
  simp [stores, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell, lit] <;> omega

private theorem fits_append (ops more : List (Op bits)) (I : Image)
    (first : Fits workCap ops I) (last : Fits workCap more (eval ops I)) :
    Fits workCap (ops ++ more) I := by
  induction ops generalizing I with
  | nil => exact last
  | cons op tail ih => exact ⟨first.1, ih (op.eval I) first.2 last⟩

private theorem calculate_values (wide : 2500 < 2 ^ bits) (I : Image) :
    let E := eval (calculate wide) I
    E.reg 0 = I.reg 0 ∧ E.reg 1 = I.reg 1 ∧ E.reg 2 = I.reg 2 ∧
    E.reg 3 = I.reg 3 ∧ E.reg 4 = I.reg 4 ∧
    E.reg 7 = occurrence (I.reg 1) (I.reg 0) ∧
    E.reg 8 = dropDirectory (I.reg 1) (I.reg 0) ∧
    E.reg 9 = occurrenceDirectory (I.reg 1) (I.reg 0) ∧
    E.reg 10 = dropWindow (I.reg 1) (I.reg 0) ∧
    E.reg 11 = lowerWindow (I.reg 1) (I.reg 0) ∧
    E.reg 12 = upperWindow (I.reg 1) (I.reg 0) ∧
    E.reg 13 = scratch (I.reg 1) (I.reg 0) := by
  simp [calculate, List.replicate_succ, eval, Op.eval, Image.setReg, lit,
    occurrence, dropDirectory, occurrenceDirectory, dropWindow, lowerWindow, upperWindow,
    scratch, sliceWords, RamPairTreeBuild.arenaWords] <;> omega

private theorem calculate_cell (wide : 2500 < 2 ^ bits) (I : Image) (j : Nat) :
    (eval (calculate wide) I).cell j = I.cell j := rfl

private theorem store_frame (wide : 2500 < 2 ^ bits) (I : Image) {j : Nat}
    (outside : j < firstCell ∨ firstCell + cellCount ≤ j) :
    (eval (stores wide) I).cell j = I.cell j := by
  have out (k : Nat) (lo : 22 ≤ k) (hi : k ≤ 32) : j ≠ k := by
    unfold firstCell cellCount at outside
    omega
  simp [stores, eval, Op.eval, Image.setReg, Image.setCell, lit,
    out 22 (by decide) (by decide), out 23 (by decide) (by decide),
    out 24 (by decide) (by decide), out 25 (by decide) (by decide),
    out 26 (by decide) (by decide), out 27 (by decide) (by decide),
    out 28 (by decide) (by decide), out 29 (by decide) (by decide),
    out 30 (by decide) (by decide), out 31 (by decide) (by decide),
    out 32 (by decide) (by decide)]

private theorem store_values (wide : 2500 < 2 ^ bits) (I : Image)
    {row : Nat × Nat}
    (inside : row ∈ operands (I.reg 0) (I.reg 1) (I.reg 2) (I.reg 3) (I.reg 4)) :
    (eval (stores wide) (eval (calculate wide) I)).cell row.1 = some row.2 := by
  obtain ⟨_, fl, records, bases, top, occ, dd, od, dw, low, high, sc⟩ :=
    calculate_values wide I
  simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stores, eval, Op.eval, Image.setReg, Image.setCell, lit]
  · exact fl
  · exact records
  · exact occ
  · exact dw
  · exact low
  · exact high
  · exact top
  · exact dd
  · exact od
  · exact bases
  · exact sc

/-- Compute the complete table in a constant number of instructions.
The forest and exit-bank words are outside the written range. -/
theorem run_prepare (wide : 2500 < 2 ^ bits) (input : Input M) (s : State M)
    {n floor records bases top : Nat} (args : Registers s n floor records bases top)
    (tableRoom : 33 ≤ workCap) (room : floor + RamQuotientArena.extraWords n ≤ workCap)
    (word : workCap < 2 ^ bits) :
    ∃ t states,
      run (prepare wide).code input 59 (Phase.initial s) = some ⟨t, 59⟩ ∧
      SuccessfulTrace (prepare wide).code input (Phase.initial s) states ⟨t, 59⟩ ∧
      tracePeakWords input states = footprint M ∧ TableAt t.data n floor records bases top ∧
      (∀ j, j < firstCell ∨ firstCell + cellCount ≤ j → t.data[j]? = s.data[j]?) := by
  have first : Fits workCap (calculate wide) (image s) :=
    calculate_fits wide (image s) (by rw [args.floor, args.count]; exact room) word
  obtain ⟨t, ran, effect⟩ := run_ops input s (calculate wide ++ stores wide)
    (fits_append _ _ _ first (stores_fits wide _ tableRoom))
  have exactWork : (calculate wide ++ stores wide).length + 1 = 59 := rfl
  rw [exactWork] at ran
  obtain ⟨states, checked⟩ := run_has_successfulTrace ran
  have appendEval : eval (calculate wide ++ stores wide) (image s) =
      eval (stores wide) (eval (calculate wide) (image s)) :=
    List.foldl_append
  rw [appendEval] at effect
  refine ⟨t, states, ran, checked, checked.peak_eq, ?_, ?_⟩
  · intro row inside
    change (image t).cell row.1 = some row.2
    rw [effect]
    apply store_values
    rwa [args.count, args.floor, args.records, args.bases, args.top]
  · intro j outside
    have val : (t.data[j]?).map Fin.val = (s.data[j]?).map Fin.val := by
      change (image t).cell j = (image s).cell j
      rw [effect, store_frame wide _ outside, calculate_cell]
    cases ht : t.data[j]? <;> cases hs : s.data[j]? <;>
      simp only [ht, hs, Option.map_none, Option.map_some, Option.some.injEq] at val ⊢
    · contradiction
    · contradiction
    · exact Fin.ext val


/-- The runtime geometry equals the placement used in the certified
quotient constructor. No logical layout choice depends on the proof
of arena capacity or on the actual data stored in a quotient. -/
theorem matches_fromFloor (H : LabelledQuotient) (F : JumpForest)
    (floor bases mapsAt cap : Nat) (top : Word bits)
    (large : 3 ≤ H.vertexCount) (positive : 0 < F.size) (size : F.size ≤ H.vertexCount + 1)
    (columns : RamForestProgram.RawBuild.labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ floor)
    (maps : mapsAt + 18 * F.size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases + 6 * H.vertexCount ≤ floor)
    (capacity : floor + RamQuotientArena.extraWords F.size ≤ cap)
    (word : cap < 2 ^ bits) :
    let X := RamQuotientArena.fromFloor H F floor bases mapsAt large positive size columns maps
      baseLo baseHi capacity word
    let P := X.place top word
    P.occurrence.val = occurrence floor F.size ∧
    P.dropWindow.val = dropWindow floor F.size ∧
    P.lowerWindow.val = lowerWindow floor F.size ∧
    P.upperWindow.val = upperWindow floor F.size ∧
    P.top = top ∧
    P.dropDirectory.val = dropDirectory floor F.size ∧
    P.occurrenceDirectory.val = occurrenceDirectory floor F.size ∧
    P.bases.val = bases ∧
    P.scratch.val = scratch floor F.size := by
  intro X P
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change dropWindow floor F.size + totalWords F.size + RamPairTreeBuild.arenaWords F.size + 8 =
    scratch floor F.size
  unfold scratch upperWindow lowerWindow totalWords
  omega

open RamLadder (atCell)
open RamForestProgram.Sweep (slNext)
open RamDataSliceAdapter (liftReg)

private theorem cell_fits {s : State M} {address value : Nat}
    (cell : atCell s.data address value) : address < workCap := by
  have size := s.data_size
  unfold atCell at cell
  by_cases hi : address < workCap
  · exact hi
  · have cap : s.data.size = workCap := size
    have out : s.data[address]? = none := Array.getElem?_eq_none (by rw [cap]; omega)
    rw [out] at cell
    contradiction

private def occArgs (wide : 2500 < 2 ^ bits) : List (Op bits) :=
  [.constant 1 (lit wide slNext (by decide)), .read 1 1,
   .constant 11 (lit wide 23 (by decide)), .read 11 11,
   .constant 14 (lit wide 24 (by decide)), .read 14 14]

/-- Load the three source-reader registers from the restored count
and the runtime table using a fixed program. -/
def loadOccurrence (wide : 2500 < 2 ^ bits) : Phase M := opsPhase (occArgs wide)

theorem run_loadOccurrence (wide : 2500 < 2 ^ bits) (input : Input M) (s : State M)
    {n floor records bases top : Nat} (table : TableAt s.data n floor records bases top)
    (count : atCell s.data slNext n) :
    ∃ t states, run (loadOccurrence wide).code input 7 (Phase.initial s) = some ⟨t, 7⟩ ∧
      SuccessfulTrace (loadOccurrence wide).code input (Phase.initial s) states ⟨t, 7⟩ ∧
      tracePeakWords input states = footprint M ∧
      (reg t (liftReg 1)).val = n ∧ (reg t (liftReg 11)).val = records ∧
      (reg t (liftReg 14)).val = occurrence floor n ∧ t.data = s.data := by
  have mapWord : atCell s.data 23 records := table (23, records) (by simp [operands])
  have outputWord : atCell s.data 24 (occurrence floor n) :=
    table (24, occurrence floor n) (by simp [operands])
  have mr : (image s).cell 23 = some records := mapWord
  have ro : (image s).cell 24 = some (occurrence floor n) := outputWord
  have rc : (image s).cell slNext = some n := count
  have fits : Fits workCap (occArgs wide) (image s) := by
    simp [occArgs, Fits, Op.fits, Op.eval, Image.setReg, lit, mr, ro, rc,
      cell_fits count, cell_fits mapWord, cell_fits outputWord]
  obtain ⟨t, ran, effect⟩ := run_ops input s (occArgs wide) fits
  change run (loadOccurrence wide).code input 7 (Phase.initial s) = some ⟨t, 7⟩ at ran
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  have kept : t.data = s.data :=
    RamDecodeDrops.memory_eq effect (fun _ => rfl)
  refine ⟨t, states, ran, trace, trace.peak_eq, ?_, ?_, ?_, kept⟩
  · change (image t).reg 1 = n
    rw [effect]
    simp [occArgs, eval, Op.eval, Image.setReg, lit, rc]
  · change (image t).reg 11 = records
    rw [effect]
    simp [occArgs, eval, Op.eval, Image.setReg, lit, mr]
  · change (image t).reg 14 = occurrence floor n
    rw [effect]
    simp [occArgs, eval, Op.eval, Image.setReg, lit, ro]

open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract (ActualBuiltBank)
open ExitMap.JumpMapRoute.StoredExit (Region DecodedOccupied)
open RamQuotientSources (smallInput smallState embedded run_embedded reg_small)

def occurrenceProgram (wide : 2500 < 2 ^ bits) : Phase M :=
  (loadOccurrence wide).link
    (embedded (Occurrence.Scan.buildPhase (Nat.lt_trans (by decide : 18 < 2500) wide)))

/-- Run the existing occurrence scan using the computed addresses.
The instruction stream is fixed for all owner sizes and placements. -/
theorem run_occurrenceProgram (wide : 2500 < 2 ^ bits)
    (input : Input M) (s : State M)
    {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {p : ForestDictionary.Rows H} {order : Array (Vertex H)} {orderSize : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
    {r : OrderedReaderResult p order orderSize rank large}
    {entryRank : Fin H.origVertexCount → Nat}
    {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
    {flat : H.IsFlat} {endpoints : Nat}
    (A : ActualBuiltBank H p order orderSize rank large r entryRank rankArc flat bits endpoints)
    (R : Region bits s.data.size)
    (decoded : DecodedOccupied s.data R A.bundle.F A.ref A.wFit.tags A.live)
    (B : Occurrence.Scan.Banks A.bundle.F.size workCap)
    (mapAt : B.records = R.base.val)
    {floor bases top : Nat} (outAt : B.output = occurrence floor A.bundle.F.size)
    (table : TableAt s.data A.bundle.F.size floor B.records bases top)
    (count : atCell s.data slNext A.bundle.F.size)
    (endWord : B.row A.bundle.F.size < 2 ^ bits) :
    ∃ t work states, work ≤ 313 * A.bundle.F.size + 21 ∧
      run (occurrenceProgram wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (occurrenceProgram wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      Occurrence.Scan.PackedTree (Occurrence.ActualBuiltBank.occurrenceForest A) B.output t.data ∧
      (∀ j, j < B.output ∨ B.row A.bundle.F.size ≤ j → t.data[j]? = s.data[j]?) := by
  let Q : Phase (RamForestProgram.layout bits inputCap workCap hi hw) :=
    Occurrence.Scan.buildPhase (Nat.lt_trans (by decide : 18 < 2500) wide)
  obtain ⟨u, _, ranU, _, _, nodes, records, dest, memU⟩ :=
    run_loadOccurrence wide input s table count
  have transport {data : Array (Word bits)} (same : data = s.data) :
      ∃ Ru : Region bits data.size, Ru.base.val = R.base.val ∧
        DecodedOccupied data Ru A.bundle.F A.ref A.wFit.tags A.live := by
    subst data
    exact ⟨R, rfl, decoded⟩
  obtain ⟨Ru, baseU, decU⟩ := transport memU
  obtain ⟨v, w, _, bound, ranV, _, _, tree, frame⟩ :=
    Occurrence.Scan.run_from_actual (Nat.lt_trans (by decide : 18 < 2500) wide)
      (smallInput input) (smallState u) A Ru decU B (mapAt.trans baseU.symm)
      (by rw [reg_small]; exact nodes) (by rw [reg_small]; exact records)
      (by rw [reg_small]; exact dest.trans outAt.symm) endWord
  obtain ⟨b, ranB, memB⟩ := run_embedded input u Q ranV
  obtain ⟨t, states, _, mem, ran, trace, peak⟩ :=
    run_linked_pair (loadOccurrence wide) (embedded Q).code
      (Nat.zero_lt_of_lt (embedded Q).haltFits) ranU ranB
  refine ⟨t, 7 + w, states, by omega, ran, trace, peak, ?_, ?_⟩
  · rw [mem, memB]
    exact tree
  · intro j outside
    rw [mem, memB, frame j outside]
    exact congrArg (fun a : Array (Word bits) => a[j]?) memU

private def reloadOps (wide : 2500 < 2 ^ bits) : List (Op bits) :=
  [.constant 0 (lit wide 22 (by decide)), .read 0 0, .read 2 0,
   .constant 14 (lit wide 1 (by decide)), .add 1 0 14, .read 1 1,
   .constant 14 (lit wide 2 (by decide)), .add 9 0 14, .read 9 9,
   .constant 14 (lit wide 3 (by decide)), .add 3 0 14, .read 3 3,
   .constant 4 (lit wide 24 (by decide)), .read 4 4,
   .constant 5 (lit wide 25 (by decide)), .read 5 5,
   .constant 6 (lit wide 26 (by decide)), .read 6 6,
   .constant 7 (lit wide 27 (by decide)), .read 7 7,
   .constant 8 (lit wide 28 (by decide)), .read 8 8,
   .constant 10 (lit wide 29 (by decide)), .read 10 10,
   .constant 11 (lit wide 30 (by decide)), .read 11 11,
   .constant 12 (lit wide 31 (by decide)), .read 12 12,
   .constant 13 (lit wide 32 (by decide)), .read 13 13,
   .constant 0 (lit wide slNext (by decide)), .read 0 0]

/-- Reload the weighted-constructor registers and the query metadata
from the runtime placement table and the emitted drop descriptor. -/
def reload (wide : 2500 < 2 ^ bits) : Phase M := opsPhase (reloadOps wide)

set_option maxHeartbeats 2000000 in
theorem run_reload (wide : 2500 < 2 ^ bits) (input : Input M) (s : State M)
    {n floor records bases top : Nat}
    (C : RamQuotientWindows.Windows n workCap) (S : RamQuotientSeed.Sources n C.weighted.base)
    (K : RamEndpointRows.Banks n workCap) (descriptor : K.descriptor = floor)
    (sourceAt : S.records = K.records ∧ S.drops = K.rows ∧ S.occurrence = occurrence floor n)
    (windows : C.weighted.drops.base = dropWindow floor n ∧
      C.weighted.lower.base = lowerWindow floor n ∧ C.weighted.upper.base = upperWindow floor n)
    (table : TableAt s.data n floor records bases top)
    (count : atCell s.data slNext n) (directory : RamDecodeDrops.Directory K s.data) :
    ∃ t states, run (reload wide).code input 33 (Phase.initial s) = some ⟨t, 33⟩ ∧
      SuccessfulTrace (reload wide).code input (Phase.initial s) states ⟨t, 33⟩ ∧
      tracePeakWords input states = footprint M ∧
      RamQuotientSeed.Registers C.weighted S top t ∧
      RamQuotientHeader.Values ⟨K.left,K.records,dropDirectory floor n,occurrenceDirectory floor n,top,bases⟩
        K.right (scratch floor n) t ∧ t.data = s.data := by
  let I := image s
  have p22 : I.cell 22 = some floor := table (22, floor) (by simp [operands])
  have p24 : I.cell 24 = some (occurrence floor n) := table (24, occurrence floor n) (by simp [operands])
  have p25 : I.cell 25 = some (dropWindow floor n) := table (25, dropWindow floor n) (by simp [operands])
  have p26 : I.cell 26 = some (lowerWindow floor n) := table (26, lowerWindow floor n) (by simp [operands])
  have p27 : I.cell 27 = some (upperWindow floor n) := table (27, upperWindow floor n) (by simp [operands])
  have p28 : I.cell 28 = some top := table (28, top) (by simp [operands])
  have p29 : I.cell 29 = some (dropDirectory floor n) := table (29, dropDirectory floor n) (by simp [operands])
  have p30 : I.cell 30 = some (occurrenceDirectory floor n) := table (30, occurrenceDirectory floor n) (by simp [operands])
  have p31 : I.cell 31 = some bases := table (31, bases) (by simp [operands])
  have p32 : I.cell 32 = some (scratch floor n) := table (32, scratch floor n) (by simp [operands])
  have pNext : I.cell slNext = some n := count
  have pRecords : I.cell floor = some K.records := descriptor ▸ directory.records
  have pLeft : I.cell (floor+1) = some K.left := descriptor ▸ directory.left
  have pRight : I.cell (floor+2) = some K.right := descriptor ▸ directory.right
  have pRows : I.cell (floor+3) = some K.rows := descriptor ▸ directory.rows
  have f22 : 22 < workCap := cell_fits p22
  have f32 : 32 < workCap := cell_fits p32
  have fRows : floor+3 < workCap := cell_fits pRows
  have safe : Fits workCap (reloadOps wide) I := by
    simp [reloadOps, Fits, Op.fits, Op.eval, Image.setReg, lit, p22, p24, p25, p26, p27, p28,
      p29, p30, p31, p32, pNext, pRecords, pLeft, pRight, pRows]
    unfold slNext
    omega
  obtain ⟨t, ran, effect⟩ := run_ops input s (reloadOps wide) safe
  change run (reload wide).code input 33 (Phase.initial s) = some ⟨t, 33⟩ at ran
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  have kept : t.data = s.data := RamDecodeDrops.memory_eq effect (fun _ => rfl)
  change image t = eval (reloadOps wide) I at effect
  refine ⟨t, states, ran, trace, trace.peak_eq, ?_, ?_, kept⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [effect] <;>
      simp [reloadOps, eval, Op.eval, Image.setReg, lit, p22, p24, p25, p26, p27, p28, pNext,
        pRecords, pLeft, pRight, pRows, sourceAt.1, sourceAt.2.1, sourceAt.2.2, windows.1,
        windows.2.1, windows.2.2]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [effect] <;>
      simp [reloadOps, eval, Op.eval, Image.setReg, lit, p22, p24, p25, p26, p27, p28, p29,
        p30, p31, p32, pNext, pRecords, pLeft, pRight, pRows]

open RamCanonicalDrops (PackedDrops NumberedColumns)
open RamForestProgram.RawBuild (RawQuotientInput ForestColumns labelsBase)
open RamQuotientSources (numbering_of_keys)

def dropProgram (wide : 2500 < 2 ^ bits) : Phase M :=
  embedded (RamForestDropColumns.appendFromCell (Nat.lt_trans (by decide : 8 < 2500) wide)
    (lit wide 22 (by decide)))

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : ForestDictionary.Rows H} {order : Array (Vertex H)} {orderSize : order.size = H.vertexCount}
variable {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
variable {r : OrderedReaderResult p order orderSize rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}

theorem run_dropProgram (wide : 2500 < 2 ^ bits) (input : Input M)
    (raw : RawQuotientInput (smallInput input) H) (s : State M)
    (B : ActualBuiltBank H p order orderSize rank large r entryRank rankArc flat bits endpoints)
    (forest : ForestColumns H rank B.bundle.F s.data)
    (number : NumberedColumns (Occurrence.ActualBuiltBank.numbering B) s.data)
    {floor records bases top : Nat}
    (table : TableAt s.data B.bundle.F.size floor records bases top)
    (above : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ floor)
    (room : floor + 4 + 5 * B.bundle.F.size ≤ workCap)
    (word : workCap < 2 ^ bits) :
    let K := RamCanonicalDropPack.banks H.vertexCount H.arcCount B.bundle.F.size floor workCap
      forest.occupied above room
    ∃ t work states, work ≤ 113 * B.bundle.F.size + 69 ∧
      run (dropProgram wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (dropProgram wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      RamPairLabels.Columns (Occurrence.ActualBuiltBank.numbering B)
        (ranksBase H.vertexCount H.arcCount) (labelsBase H.vertexCount H.arcCount) t.data ∧
      RamDropSlots.KeyColumns (Occurrence.ActualBuiltBank.numbering B) K t.data ∧
      RamDecodeDrops.Directory K t.data ∧
      PackedDrops (Occurrence.ActualBuiltBank.numbering B) K t.data ∧
      (∀ j, j < floor ∨ floor + 4 + 5 * B.bundle.F.size ≤ j → t.data[j]? = s.data[j]?) := by
  intro K
  let w := Nat.lt_trans (by decide : 8 < 2500) wide
  let slot := lit wide 22 (by decide)
  let Q := RamForestDropColumns.appendFromCell (hi := hi) (hw := hw) w slot
  have cell : (s.data[22]?).map Fin.val = some floor := table (22, floor) (by simp [operands])
  obtain ⟨out, stored, value⟩ := RamForestProgram.Sweep.word_mem_eq_of_map_val cell
  have exactOut : out.val = floor := value
  obtain ⟨u, steps, _, D, cost, ranU, _, _, packed, keys, header, frame⟩ :=
    RamForestDropColumns.run_appendFromCell w slot out (smallInput input) raw (smallState s) stored forest
      (by rw [exactOut]; exact above) (by rw [exactOut]; exact room) word
  obtain ⟨t, ran, mem⟩ := run_embedded input s Q ranU
  have desc :
      RamCanonicalDropPack.banks H.vertexCount H.arcCount B.bundle.F.size out.val workCap
        forest.occupied (by omega) (by omega) = K := by
    subst floor
    rfl
  rw [desc] at packed header
  have kept (j : Nat) (outside : j < floor ∨ floor + 4 + 5 * B.bundle.F.size ≤ j) :
      t.data[j]? = s.data[j]? := by
    rw [mem, frame j (by rwa [exactOut])]
    rfl
  have native (j : Nat) (before : j < labelsBase H.vertexCount H.arcCount + H.vertexCount) :
      t.data[j]? = s.data[j]? := kept j (.inl (Nat.lt_of_lt_of_le before above))
  have nativeKeys : NumberedColumns D t.data := mem.symm ▸ keys
  have fixedNumber :=
    numbering_of_keys B D (number.keep forest.occupied native) nativeKeys
  have cols := RamForestDropColumns.keepColumns forest (by rw [t.data_size, s.data_size]) native
  have head : RamCanonicalDropPack.PackedHeader K t.data := mem.symm ▸ header
  have ⟨labels, keys', directory⟩ := RamForestDropColumns.reader_fields cols above K.fits D nativeKeys head
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  have drops : PackedDrops D K t.data := mem.symm ▸ packed
  exact ⟨t, steps, states, cost, ran, trace, trace.peak_eq,
    fixedNumber ▸ labels, fixedNumber ▸ keys', directory, fixedNumber ▸ drops, kept⟩
end PaperB.StaticLookup.RamOwnerLookupPlacement
