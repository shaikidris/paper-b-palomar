module

public import PaperB.RamOccurrenceBase
public import PaperB.RamOccurrenceBoard
public import PaperB.RamOccurrenceExtrema

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Occurrence.RamRead

open Machine (Word)
open ExitMap
open ExitMap.Retention (RankBound)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout Slot sliceWords WeightedAt)
open RamWeightedWindow (retainedWords retainedSlot CallDirectory)
open RamDropControl (Board)
open RamDataSliceAdapter (liftReg)
open RamQuotientSeed (image)
open RamDecodeDrops (regEq)
open RamLadder (atCell)

variable {n bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Layout (n bits cap : Nat) where
  board : Board bits cap
  lower : Slot cap
  upper : Slot cap
  lowPin : Word bits
  highPin : Word bits
  scratchPtr : Word bits
  directory : Nat
  lowRoom : retainedWords (4*n+1) ≤ lower.words
  highRoom : retainedWords (4*n+1) ≤ upper.words
  lowSeparate : board.Separate lower.base lower.words
  highSeparate : board.Separate upper.base upper.words
  lowPointer : board.Outside lowPin.val
  highPointer : board.Outside highPin.val
  scratchPointer : board.Outside scratchPtr.val
  dirSeparate : board.Separate directory 9
  dirFits : directory+9 ≤ cap

/-- The writable board is disjoint from the physical resident slices,
the pointer cells, and the shared weighted-call directory. -/
structure Ready (L : Layout n bits workCap) (O : Forest n)
    (wide : 16 < 2^bits) (fit : sliceWords (4*n+1) < 2^bits) (top : Nat) (s : State M) : Prop where
  lower : WeightedAt wide fit (Weights.validTree O) true top
    (Weights.weight false top O) (L.lower.view s.data)
  upper : WeightedAt wide fit (Weights.validTree O) false top
    (Weights.weight true top O) (L.upper.view s.data)
  lowAt : atCell s.data L.lowPin.val L.lower.base
  highAt : atCell s.data L.highPin.val L.upper.base
  scratchAt : atCell s.data L.scratchPtr.val L.board.scratch.base
  directory : CallDirectory (4*n+1) L.directory s.data

private theorem at_frame {C : Board bits workCap} {source target : Array (Word bits)}
    (frame : C.Frame source target) {i v : Nat} (outside : C.Outside i)
    (value : atCell source i v) : atCell target i v := by
  unfold atCell at *
  rw [frame i outside]
  exact value

private theorem Ready.keep {L : Layout n bits workCap} {O : Forest n}
    {wide : 16 < 2^bits} {fit : sliceWords (4*n+1) < 2^bits} {top : Nat}
    {s t : State M} (ready : Ready L O wide fit top s) (frame : L.board.Frame s.data t.data) :
    Ready L O wide fit top t := by
  have lowerEq := L.lower.viewFrame t.data_size s.data_size
    (fun _ h => frame _ (L.lowSeparate.outside h))
  have upperEq := L.upper.viewFrame t.data_size s.data_size
    (fun _ h => frame _ (L.highSeparate.outside h))
  refine ⟨by rw [lowerEq]; exact ready.lower, by rw [upperEq]; exact ready.upper,
    at_frame frame L.lowPointer ready.lowAt, at_frame frame L.highPointer ready.highAt,
    at_frame frame L.scratchPointer ready.scratchAt, ?_⟩
  intro i
  exact at_frame frame (L.dirSeparate.outside i.isLt) (ready.directory i)

private theorem scratchFrame {B : Board bits workCap} {source target : Array (Word bits)}
    (f : ∀ j, j < B.scratch.base ∨ B.scratch.base+4 ≤ j → target[j]? = source[j]?) :
    B.Frame source target := by
  intro j h
  apply f
  obtain h | h := h
  · exact Or.inl (by change j < B.base.val+8; omega)
  · exact Or.inr h

private theorem outsideScratch {B : Board bits workCap} {j : Nat} (h : B.Outside j) :
    j < B.scratch.base ∨ B.scratch.base+4 ≤ j := by
  rcases h with h | h
  · exact .inl (by change j < B.base.val+8; omega)
  · exact .inr h

private theorem placement {B : Board bits workCap} {S : Slot workCap} {pin ptr : Word bits}
    {space : retainedWords (4*n+1) ≤ S.words} {s : State M}
    (apart : B.Separate S.base S.words)
    (pinOut : B.Outside pin.val) (ptrOut : B.Outside ptr.val)
    (pinAt : atCell s.data pin.val S.base) (ptrAt : atCell s.data ptr.val B.scratch.base) :
    RamReadWindow.Placement (retainedSlot S (4*n+1) space) B.scratch.slot pin ptr s := by
  refine ⟨pinAt, ptrAt, outsideScratch pinOut, outsideScratch ptrOut, ?_⟩
  change S.base + retainedWords (4*n+1) ≤ B.base.val+8 ∨ B.base.val+12 ≤ S.base
  rcases apart with left | right
  · exact .inl (by omega)
  · exact .inr right

/-- The retained base is already stored in the target's row. Dropped
endpoints use no slot and no base reads. -/
def BaseAt (L : Layout n bits workCap) (data : Array (Word bits))
    (row slot : Nat) (Q : Interval) : Prop :=
  if slot = 0 then Q = .empty
  else row+6 ≤ workCap ∧ slot ≤ 2 ∧ L.board.Separate row 6 ∧
    RamBase.WordsAt data (row+3*(slot-1)) Q

private theorem BaseAt.keep {L : Layout n bits workCap} {source target : Array (Word bits)}
    {row slot : Nat} {Q : Interval} (base : BaseAt L source row slot Q)
    (frame : L.board.Frame source target) : BaseAt L target row slot Q := by
  unfold BaseAt at *
  by_cases absent : slot = 0
  · simpa only [ite_eq_left absent] using base
  · rw [ite_eq_right absent] at base ⊢
    obtain ⟨room, bound, sep, words⟩ := base
    refine ⟨room, bound, sep, ?_⟩
    have at_offset (j : Nat) (hj : j ≤ 2) : L.board.Outside (row+3*(slot-1)+j) := by
      rw [Nat.add_assoc]
      apply sep.outside
      omega
    exact ⟨at_frame frame (at_offset 0 (by decide)) words.tag,
      at_frame frame (at_offset 1 (by decide)) words.lower,
      at_frame frame (at_offset 2 (by decide)) words.upper⟩

private theorem BaseAt.to_words {L : Layout n bits workCap} {data : Array (Word bits)}
    {row slot : Nat} {Q : Interval} (base : BaseAt L data row slot Q) :
    if slot = 0 then Q = .empty
    else row+3*(slot-1)+2 < workCap ∧ RamBase.WordsAt data (row+3*(slot-1)) Q := by
  unfold BaseAt at base
  by_cases absent : slot = 0
  · simpa only [ite_eq_left absent] using base
  · rw [ite_eq_right absent] at base ⊢
    obtain ⟨room, bound, _, words⟩ := base
    exact ⟨by omega, words⟩

private def phases (L : Layout n bits workCap) (wide : 16 < 2^bits)
    (word : workCap < 2^bits) : List (Phase M) :=
  [RamBoard.save L.board word,
   RamExtrema.phase false (by omega) L.lower L.lowRoom L.board.scratch L.lowPin L.scratchPtr,
   RamBoard.setupUpper L.board word,
   RamExtrema.phase true (by omega) L.upper L.highRoom L.board.scratch L.highPin L.scratchPtr,
   RamBoard.finish L.board word, RamBase.phase (by omega)]

private def linked : List (Phase M) → Phase M
  | [] => Phase.ofLast #[.halt] 0 rfl rfl rfl
  | p :: ps => p.link (linked ps)

private theorem linked_code (ps : List (Phase M)) : (linked ps).code = pipeline ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change join p.code (linked ps).code p.haltPC p.haltFits = _
    rw [ih]
    rfl

/-- Read an endpoint's complete interval from its chosen occurrence
path and optional base triple, using the same board for both lookups. -/
def phase (L : Layout n bits workCap) (wide : 16 < 2^bits)
    (word : workCap < 2^bits) : Phase M :=
  linked (phases L wide word)

theorem run_phase (L : Layout n bits workCap) (wide : 16 < 2^bits)
    (word : workCap < 2^bits) (fit : sliceWords (4*n+1) < 2^bits)
    (input : Input M) (s : State M) {O : Forest n} {top row slot : Nat}
    (ranks : ∀ z, RankBound top (O.entering z).2)
    (ready : Ready L O wide fit top s) {x z : Site n} {P Q : Interval}
    (path : Path O x z P) (base : BaseAt L s.data row slot Q) (baseRank : RankBound top Q)
    (left : (image s).reg 10 = x.id.val) (right : (image s).reg 11 = z.id.val)
    (start : (image s).reg 2 = row) (chosen : (image s).reg 12 = slot)
    (atTop : (image s).reg 8 = top) (atDir : (image s).reg 9 = L.directory) :
    ∃ t work states, work ≤ 1444 ∧
      run (phase L wide word).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (phase L wide word).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ L.board.Frame s.data t.data ∧
      (image t).reg 0 = Weights.encode false top (P.join Q) ∧
      (image t).reg 1 = Weights.encode true top (P.join Q) := by
  obtain ⟨a, ranA, sa, stable, fa⟩ := RamBoard.run_save L.board word input s
  rw [left, right, start, chosen, atTop, atDir] at sa
  have ka := ready.keep fa
  have loPlace := placement (n := n) (space := L.lowRoom) L.lowSeparate L.lowPointer L.scratchPointer ka.lowAt ka.scratchAt
  obtain ⟨b, wb, cb, ranB, lower, fb⟩ := RamExtrema.run_phase false top ranks wide word fit input
    a L.lower L.lowRoom L.board.scratch L.lowPin L.scratchPtr loPlace ka.lower path L.dirFits
    ((stable 9 (by decide)).trans atDir) ka.directory ((stable 10 (by decide)).trans left)
    ((stable 11 (by decide)).trans right) ((stable 8 (by decide)).trans atTop)
  have sb := sa.keep (fun _ h => fb _ (Or.inl h))
  obtain ⟨c, ranC, cx, cz, ct, cd, cl, fc⟩ := RamBoard.run_setupUpper L.board word input b sb
  have middle : L.board.Frame a.data c.data := (scratchFrame fb).trans (fun i outside =>
    fc i (by rcases outside with before | after <;> omega))
  have kc := ka.keep middle
  have hiPlace := placement (n := n) (space := L.highRoom) L.highSeparate L.highPointer L.scratchPointer kc.highAt kc.scratchAt
  obtain ⟨d, wd, cb', ranD, upper, fd⟩ := RamExtrema.run_phase true top ranks wide word fit input
    c L.upper L.highRoom L.board.scratch L.highPin L.scratchPtr hiPlace kc.upper path L.dirFits
    cd kc.directory cx cz ct
  have all : L.board.Frame s.data d.data := fa.trans (middle.trans (scratchFrame fd))
  have savedRow : atCell d.data (L.board.base.val+2) row := by
    unfold atCell at *
    rw [fd _ (Or.inl (by change L.board.base.val+2 < L.board.base.val+8; omega)), fc _ (by omega)]
    exact sb.baseRow
  have savedSlot : atCell d.data (L.board.base.val+3) slot := by
    unfold atCell at *
    rw [fd _ (Or.inl (by change L.board.base.val+3 < L.board.base.val+8; omega)), fc _ (by omega)]
    exact sb.baseSlot
  have savedLow : atCell d.data (L.board.base.val+5) (Weights.encode false top P) := by
    unfold atCell at *
    rw [fd _ (Or.inl (by change L.board.base.val+5 < L.board.base.val+8; omega)), ← lower]
    exact cl
  obtain ⟨e, ranE, lowE, hiE, rowE, slotE, zeroE, ef⟩ :=
    RamBoard.run_finish L.board word input d savedLow savedRow savedSlot
  have keepBase := (base.keep all).to_words
  rw [← ef] at keepBase
  obtain ⟨f, wf, bound, ranF, out0, out1, ff⟩ := RamBase.run_phase (by omega) word input e
    rowE slotE zeroE keepBase (path.rankBound ranks) baseRank lowE (hiE.trans upper)
  have trace : PhasesRun input (phases L wide word) s (Phase.initial f) (13+(wb+(11+(wd+(8+(wf+1)))))) :=
    .cons ranA (.cons ranB (.cons ranC (.cons ranD (.cons ranE (.cons ranF .nil)))))
  obtain ⟨t, states, regs, td, ran, stepped, peak⟩ := run_pipeline trace
  refine ⟨t, 13+(wb+(11+(wd+(8+(wf+1))))), states, by omega, ?_, ?_, peak, ?_, (regEq regs 0).trans out0, (regEq regs 1).trans out1⟩
  · simpa only [phase, linked_code] using ran
  · simpa only [phase, linked_code] using stepped
  · rw [td]
    change L.board.Frame s.data f.data
    rw [ff, ef]
    exact all

end PaperB.StaticLookup.Occurrence.RamRead
