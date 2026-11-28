module

public import PaperB.RamKnownExitLink
public import PaperB.RamDataSliceAdapter
public import PaperB.RamOccurrenceWeights

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace PaperB.StaticLookup.RamWeightedSlices

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter
open RamLadder (atCell)
open Reconstruction.UnionForest.RamMerge
open Reconstruction.UnionForest (nodeCount)

def sliceWords (n : Nat) : Nat := 1600*n+900

/-- Extend the existing packed weighted builder's arena with the columns
and workspace for the resident static tree. Addresses stay slice-relative. -/
def arena (n : Nat) : Build.Arena n (sliceWords n) :=
  let B := Build.Arena.packed n
  have fits : Build.arenaWords n ≤ sliceWords n :=
    Nat.le_trans (Build.arenaWords_le n) (by unfold sliceWords; omega)
  let weights := Reconstruction.WeightedSort.Prepare.Source.mk B.weights.base B.weights.above
    (Nat.le_trans B.weights.fits fits)
  let columns := Banks.mk B.columns.base (Nat.le_trans B.columns.fits fits)
  let edges := Scan.EdgeBank.mk (B := columns) B.edges.base B.edges.before
  let parents := Gather.Source.mk (S := edges) B.parents.parents B.parents.aboveSort B.parents.before
  ⟨weights, columns, edges, parents, B.apart, Nat.le_trans B.room fits⟩

theorem recordRoom (n : Nat) : (arena n).columns.limit+5*nodeCount n ≤ sliceWords n := by
  have a : (arena n).columns.limit = (Build.Arena.packed n).columns.limit := rfl
  have b := (Build.Arena.packed n).columns.limit_le
  have c := Build.arenaWords_le n
  rw [a]
  unfold sliceWords nodeCount
  omega

theorem weightedRoom (n : Nat) (pos : 0 < n) :
    WeightedStatic.arenaEnd (arena n) (recordRoom n) ≤ sliceWords n := by
  have bound := WeightedStatic.arenaEnd_le (arena n) (recordRoom n) pos
  have a : (arena n).columns.limit = (Build.Arena.packed n).columns.limit := rfl
  have b := (Build.Arena.packed n).columns.limit_le
  have c := Build.arenaWords_le n
  rw [a] at bound
  unfold sliceWords
  exact Nat.le_trans bound (by omega)

structure Slot (cap : Nat) where
  base : Nat
  words : Nat
  fits : base+words ≤ cap

def Slot.view {bits cap : Nat} (S : Slot cap) (data : Array (Word bits)) : Array (Word bits) :=
  data.extract S.base (S.base+S.words)

theorem Slot.viewSize {bits cap : Nat} (S : Slot cap) {data : Array (Word bits)} (size : data.size = cap) :
    (S.view data).size = S.words := by
  unfold Slot.view
  rw [Array.size_extract, Nat.min_eq_left (by rw [size]; exact S.fits)]
  omega

theorem Slot.viewRead {bits cap : Nat} (S : Slot cap) {data : Array (Word bits)} (size : data.size = cap)
    {i : Nat} (inside : i < S.words) : (S.view data)[i]? = data[S.base+i]? := by
  unfold Slot.view
  rw [Array.getElem?_extract, Nat.min_eq_left (by rw [size]; exact S.fits)]
  have h : i < S.base+S.words-S.base := by omega
  rw [ite_eq_left h]

theorem Slot.viewFrame {bits cap : Nat} (S : Slot cap) {x y : Array (Word bits)}
    (sizeX : x.size = cap) (sizeY : y.size = cap)
    (frame : ∀ i < S.words, x[S.base+i]? = y[S.base+i]?) :
    S.view x = S.view y := by
  apply Array.ext_getElem?
  intro i
  by_cases inside : i < S.words
  · rw [S.viewRead sizeX inside, S.viewRead sizeY inside, frame i inside]
  · rw [Array.getElem?_eq_none (by rw [S.viewSize sizeX]; omega),
      Array.getElem?_eq_none (by rw [S.viewSize sizeY]; omega)]

def totalWords (n : Nat) : Nat := sliceWords n+2*sliceWords (4*n+1)

theorem totalWords_eq (n : Nat) : totalWords n = 14400*n+5900 := by
  unfold totalWords sliceWords
  omega

structure Placement (n cap : Nat) where
  base : Nat
  fit : base + totalWords n ≤ cap

def Placement.drops {n cap : Nat} (P : Placement n cap) : Slot cap :=
  ⟨P.base, sliceWords n, by have := P.fit; unfold totalWords at *; omega⟩

def Placement.lower {n cap : Nat} (P : Placement n cap) : Slot cap :=
  ⟨P.base+sliceWords n, sliceWords (4*n+1), by have := P.fit; unfold totalWords at *; omega⟩

def Placement.upper {n cap : Nat} (P : Placement n cap) : Slot cap :=
  ⟨P.base+sliceWords n+sliceWords (4*n+1), sliceWords (4*n+1),
    by have := P.fit; unfold totalWords at *; omega⟩

theorem Placement.dropLower {n cap : Nat} (P : Placement n cap) :
    P.drops.base+P.drops.words = P.lower.base := rfl

theorem Placement.lowerUpper {n cap : Nat} (P : Placement n cap) :
    P.lower.base+P.lower.words = P.upper.base := rfl

theorem Placement.upperEnd {n cap : Nat} (P : Placement n cap) :
    P.upper.base+P.upper.words = P.base+totalWords n := by
  dsimp [Placement.upper, totalWords]
  omega

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}

def outerLayout (bits inputCap workCap : Nat) (hi : inputCap ≤ 2^bits) (hw : workCap ≤ 2^bits) :
    Layout bits := ⟨16, inputCap, workCap, hi, hw⟩

local notation "M" => outerLayout bits inputCap workCap hi hw

def subLayout (words : Nat) (fits : words ≤ 2^bits) : Layout bits :=
  RamForestProgram.layout bits 0 words (Nat.zero_le _) fits

def subInput {words : Nat} {fits : words ≤ 2^bits} :
    Input (subLayout words fits) := ⟨#[], rfl⟩

private def subStart (S : Slot workCap) (s : State M) : State (subLayout (bits := bits) S.words (by have := S.fits; omega)) where
  regs := s.regs.extract 0 15
  data := S.view s.data
  pc := 0
  regs_size := by
    have count : s.regs.size = 16 := s.regs_size
    rw [Array.size_extract, count]
    rfl
  data_size := S.viewSize s.data_size

/-- Bind a slice's program to its stored pointer. The simulation uses
the substate solely to describe the existing physical window. -/
def program (words : Nat) (fits : words ≤ 2^bits) (pin ptr : Word bits)
    (localCode : Program (subLayout words fits)) : Program M :=
  liftProgram rfl rfl pin ptr localCode

def exitAt {words : Nat} {fits : words ≤ 2^bits} (code : Program (subLayout words fits)) : Nat :=
  4 * code.size

theorem programSize {words : Nat} {fits : words ≤ 2^bits} (pin ptr : Word bits)
    (code : Program (subLayout words fits)) :
    (program (hi := hi) (hw := hw) words fits pin ptr code).size = exitAt code+1 :=
  liftProgram_size rfl rfl pin ptr code

theorem programExit {words : Nat} {fits : words ≤ 2^bits} (pin ptr : Word bits)
    (code : Program (subLayout words fits)) :
    (program (hi := hi) (hw := hw) words fits pin ptr code)[exitAt code]? = some .halt :=
  liftProgram_exit rfl rfl pin ptr code

def Pointer {cap : Nat} (slot : Slot cap) (addr : Word bits) (data : Array (Word bits)) : Prop :=
  addr.val < slot.base ∧ atCell data addr.val slot.base

theorem run_inSlot (input : Input M) (s : State M) (S : Slot workCap)
    (fit : S.words ≤ 2^bits) (baseFits : S.base < 2^bits)
    (pin ptr : Word bits)
    (empty : pin.val < S.base ∧ atCell s.data pin.val 0)
    (pointer : Pointer S ptr s.data)
    (localCode : Program (subLayout S.words fit)) (bound : Nat)
    (post : Array (Word bits) → Prop)
    (localRun : ∀ u : State (subLayout S.words fit), u.data = S.view s.data →
      ∃ t work, work ≤ bound ∧ run localCode subInput work (Phase.initial u) = some ⟨t, work⟩ ∧ post t.data) :
    ∃ t work states, work ≤ 4*bound+1 ∧ t.pc = exitAt localCode ∧
      run (program S.words fit pin ptr localCode) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (program S.words fit pin ptr localCode) input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ post (S.view t.data) ∧
      (∀ j, j < S.base ∨ S.base+S.words ≤ j → t.data[j]? = s.data[j]?) := by
  let u : State (subLayout S.words fit) := subStart S s
  obtain ⟨v, w, wBound, verified, correct⟩ := localRun u rfl
  obtain ⟨vIn, inAt, inValue⟩ := RamForestProgram.Sweep.word_mem_eq_of_map_val empty.2
  obtain ⟨vData, dataAt, dataValue⟩ := RamForestProgram.Sweep.word_mem_eq_of_map_val pointer.2
  let localInput : Input (subLayout S.words fit) := subInput
  have cfg : SliceConfig (subLayout S.words fit) M pin ptr 0 S.base localInput (Phase.initial s).data := by
    have room := S.fits
    have core : S.base ≤ workCap := by omega
    refine ⟨Nat.one_le_two_pow, baseFits, Nat.lt_of_lt_of_le empty.1 core,
      Nat.lt_of_lt_of_le pointer.1 core, Nat.zero_le _, room,
      ?_, ?_, Or.inl empty.1, Or.inl pointer.1, Or.inl (Nat.zero_le _), ?_⟩
    · rw [Phase.initial_data, inAt, show vIn = ⟨0, Nat.one_le_two_pow⟩ from Fin.ext inValue]
    · rw [Phase.initial_data, dataAt, show vData = ⟨S.base, baseFits⟩ from Fin.ext dataValue]
    · intro j invalid
      exact False.elim (Nat.not_lt_zero j invalid)
  have sim : SliceSim (subL := subLayout S.words fit) (bigL := M) rfl rfl S.base 0
      (Phase.initial s).data (Phase.initial u) (Phase.initial s) := by
    refine ⟨rfl, ?_, ?_, fun _ _ => rfl⟩
    · intro i
      change s.regs[i.val]? = (s.regs.extract 0 15)[i.val]?
      have count : s.regs.size = 16 := s.regs_size
      have saved : i.val < 15 := i.isLt
      rw [Array.getElem?_extract, count, Nat.min_eq_left (by decide : 15 ≤ 16), Nat.sub_zero,
        ite_eq_left saved, Nat.zero_add]
    · intro j inside
      exact (S.viewRead s.data_size inside).symm
  obtain ⟨steps, t, trace, cost, ran, useTrace, peak, exit, _, words, frame⟩ :=
    liftProgram_run rfl rfl localCode localInput input pin ptr 0 S.base w
      (Phase.initial u) ⟨v, w⟩ (Phase.initial s) verified cfg sim
  have projection : S.view t.data = v.data := by
    apply Array.ext_getElem?
    intro j
    by_cases hit : j < S.words
    · rw [S.viewRead t.data_size hit, words j hit]
    · rw [Array.getElem?_eq_none (by rw [S.viewSize t.data_size]; omega)]
      have dim : v.data.size = S.words := v.data_size
      exact (Array.getElem?_eq_none (by rw [dim]; omega)).symm
  change steps ≤ 4*w+1 at cost
  exact ⟨t, steps, trace, by omega, exit, ran, useTrace, peak, by rw [projection]; exact correct, frame⟩

/-- A validated constructor, ready to be installed in its own window.
The input and output predicates refer to the physical slice contents. -/
structure Stage (bits : Nat) {cap : Nat} (S : Slot cap) where
  wordsFit : S.words ≤ 2^bits
  baseFits : S.base < 2^bits
  code : Program (subLayout S.words wordsFit)
  bound : Nat
  ready : Array (Word bits) → Prop
  built : Array (Word bits) → Prop
  run_local : ∀ s : State (subLayout S.words wordsFit), ready s.data →
    ∃ t work, work ≤ bound ∧
      run code subInput work (Phase.initial s) = some ⟨t, work⟩ ∧ built t.data

def Stage.outer {S : Slot workCap} (J : Stage bits S) (pin ptr : Word bits) : Program M :=
  program S.words J.wordsFit pin ptr J.code

theorem Stage.exitFits {S : Slot workCap} (J : Stage bits S) (pin ptr : Word bits) :
    exitAt J.code < (J.outer (hi := hi) (hw := hw) pin ptr).size := by
  unfold Stage.outer
  rw [programSize]
  omega

theorem Stage.exit {S : Slot workCap} (J : Stage bits S) (pin ptr : Word bits) :
    (J.outer (hi := hi) (hw := hw) pin ptr)[exitAt J.code]? = some .halt :=
  programExit pin ptr J.code

theorem Stage.outer_nonempty {S : Slot workCap} (J : Stage bits S) (pin ptr : Word bits) :
    0 < (J.outer (hi := hi) (hw := hw) pin ptr).size :=
  Nat.zero_lt_of_lt (J.exitFits pin ptr)

private theorem Stage.run_outer {S : Slot workCap} (J : Stage bits S)
    (input : Input M) (s : State M) (pin ptr : Word bits)
    (empty : pin.val < S.base ∧ atCell s.data pin.val 0)
    (pointer : Pointer S ptr s.data) (ready : J.ready (S.view s.data)) :
    ∃ t work, work ≤ 4*J.bound+1 ∧ t.pc = exitAt J.code ∧
      run (J.outer pin ptr) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      J.built (S.view t.data) ∧ (∀ j, j < S.base ∨ S.base+S.words ≤ j → t.data[j]? = s.data[j]?) := by
  obtain ⟨t, work, _, cost, atExit, ran, _, _, built, frame⟩ :=
    run_inSlot input s S J.wordsFit J.baseFits pin ptr empty pointer J.code J.bound J.built
      (fun u mem => J.run_local u (by rw [mem]; exact ready))
  exact ⟨t, work, cost, atExit, ran, built, frame⟩

/-- Link the three instruction arrays. Slice capacities determine the
simulation premises and are read from the enclosing arena by the code. -/
def tripleCode (drop lower upper : Array (Instr bits 15))
    (pin d l u : Word bits) : Program M :=
  have lowerExit : 4 * lower.size < (liftCode pin l lower).size := by
    rw [liftCode_size]
    exact Nat.lt_succ_self _
  have dropExit : 4 * drop.size < (liftCode pin d drop).size := by
    rw [liftCode_size]
    exact Nat.lt_succ_self _
  join (liftCode pin d drop)
    (join (liftCode pin l lower) (liftCode pin u upper) (4 * lower.size) lowerExit)
    (4 * drop.size) dropExit

/-- The stage contracts carry the capacities needed for the proof. -/
def triple {n : Nat} {P : Placement n workCap}
    (D : Stage bits P.drops) (L : Stage bits P.lower) (U : Stage bits P.upper)
    (pin d l u : Word bits) : Program M :=
  tripleCode D.code L.code U.code pin d l u

theorem run_triple {n : Nat} (P : Placement n workCap)
    (D : Stage bits P.drops) (L : Stage bits P.lower) (U : Stage bits P.upper)
    (input : Input M) (s : State M) (pin d l u : Word bits)
    (pinBefore : pin.val < P.base) (dBefore : d.val < P.base)
    (lBefore : l.val < P.base) (uBefore : u.val < P.base)
    (empty : atCell s.data pin.val 0) (dAt : atCell s.data d.val P.drops.base)
    (lAt : atCell s.data l.val P.lower.base) (uAt : atCell s.data u.val P.upper.base)
    (dReady : D.ready (P.drops.view s.data)) (lReady : L.ready (P.lower.view s.data))
    (uReady : U.ready (P.upper.view s.data)) :
    ∃ t work states, work ≤ 4*(D.bound+L.bound+U.bound)+3 ∧
      run (triple D L U pin d l u) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (triple D L U pin d l u) input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ t.pc+1 = (triple (hi := hi) (hw := hw) D L U pin d l u).size ∧
      D.built (P.drops.view t.data) ∧ L.built (P.lower.view t.data) ∧ U.built (P.upper.view t.data) ∧
      (∀ j, j < P.base ∨ P.base+totalWords n ≤ j → t.data[j]? = s.data[j]?) := by
  have dFirst : P.drops.base = P.base := rfl
  have dl := P.dropLower
  have lu := P.lowerUpper
  have endU := P.upperEnd
  obtain ⟨a, wd, cd, pd, rd, bd, fd⟩ :=
    D.run_outer input s pin d ⟨by omega, empty⟩ ⟨by omega, dAt⟩ dReady
  have lowerInput : P.lower.view a.data = P.lower.view s.data :=
    P.lower.viewFrame a.data_size s.data_size (fun _ _ => fd _ (Or.inr (by omega)))
  obtain ⟨b, wl, cl, pl, rl, bl, fl⟩ := L.run_outer input a pin l
    ⟨by omega, by unfold atCell; rw [fd _ (Or.inl (by omega))]; exact empty⟩
    ⟨by omega, by unfold atCell; rw [fd _ (Or.inl (by omega))]; exact lAt⟩
    (by rw [lowerInput]; exact lReady)
  have upperInput : P.upper.view b.data = P.upper.view s.data :=
    P.upper.viewFrame b.data_size s.data_size (fun j _ => by rw [fl _ (Or.inr (by omega)), fd _ (Or.inr (by omega))])
  obtain ⟨c, wu, cu, pu, ru, bu, fu⟩ := U.run_outer input b pin u
    ⟨by omega, by unfold atCell; rw [fl _ (Or.inl (by omega)), fd _ (Or.inl (by omega))]; exact empty⟩
    ⟨by omega, by unfold atCell; rw [fl _ (Or.inl (by omega)), fd _ (Or.inl (by omega))]; exact uAt⟩
    (by rw [upperInput]; exact uReady)
  obtain ⟨v, _, pcV, _, memV, rlu, _, _⟩ :=
    run_join_at (L.exitFits pin l) (L.exit pin l) (U.outer_nonempty pin u) rl pl ru
  have more : 0 < (join (L.outer (hi := hi) (hw := hw) pin l) (U.outer pin u) (exitAt L.code)
      (L.exitFits pin l)).size := by
    unfold join
    rw [Array.size_append, Array.size_set, Array.size_map]
    have := L.outer_nonempty (hi := hi) (hw := hw) pin l
    omega
  obtain ⟨t, states, pcT, _, memT, ran, trace, peak⟩ :=
    run_join_at (D.exitFits pin d) (D.exit pin d) more rd pd rlu
  refine ⟨t, _, states, by omega, ran, trace, peak, ?_, ?_, ?_, ?_, ?_⟩
  · have endU : (U.outer (hi := hi) (hw := hw) pin u).size = exitAt U.code+1 :=
      programSize pin u U.code
    rw [pcT, pcV, pu]
    change _ = (join (D.outer pin d)
      (join (L.outer pin l) (U.outer pin u) (exitAt L.code) (L.exitFits pin l))
      (exitAt D.code) (D.exitFits pin d)).size
    simp only [join, Array.size_append, Array.size_set, Array.size_map]
    omega
  · rw [memT, memV]
    have same : P.drops.view c.data = P.drops.view a.data :=
      P.drops.viewFrame c.data_size a.data_size (fun j inside => by
        rw [fu _ (Or.inl (by omega)), fl _ (Or.inl (by omega))])
    rw [same]; exact bd
  · rw [memT, memV]
    have same : P.lower.view c.data = P.lower.view b.data :=
      P.lower.viewFrame c.data_size b.data_size (fun j inside => fu _ (Or.inl (by omega)))
    rw [same]; exact bl
  · rw [memT, memV]; exact bu
  · intro j outside
    rw [memT, memV, fu _ (by omega), fl _ (by omega), fd _ (by omega)]

end PaperB.StaticLookup.RamWeightedSlices
