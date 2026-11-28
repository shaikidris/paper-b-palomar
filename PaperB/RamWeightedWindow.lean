module

public import PaperB.RamReadWindow
public import PaperB.RamWeightedQuotientBuild
public import PaperB.RamWeightedStaticQuery

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace PaperB.StaticLookup.RamWeightedWindow

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout Slot sliceWords arena recordRoom weightedRoom WeightedAt)
open Reconstruction (Separates)
open Reconstruction.UnionForest (nodeCount final_tree final_parent_earlier)
open Reconstruction.UnionForest.RamMerge.TreeRecords (recordBanks)
open Reconstruction.UnionForest.RamMerge.WeightedQuery (run_fromResident)
open RamTreeSourceDirectory (source)
open RamStaticTreeBanks (placement tourWords)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

def treeSource (n : Nat) : RamStaticTreeBanks.Source (nodeCount n) :=
  source (recordBanks (arena n) (recordRoom n))

def treePlacement (n : Nat) : RamStaticTreeBanks.Placement :=
  placement (nodeCount n) (treeSource n).limit

def retainedWords (n : Nat) : Nat := (treePlacement n).header+12

theorem retained_fits (n : Nat) (pos : 0 < n) : retainedWords n ≤ sliceWords n :=
  Nat.le_trans (RamStaticTreeBanks.retained_le_arena (treeSource n))
    (Nat.le_trans (Nat.le_max_right _ _) (weightedRoom n pos))

def retainedSlot (S : Slot workCap) (n : Nat) (room : retainedWords n ≤ S.words) : Slot workCap :=
  ⟨S.base, retainedWords n, Nat.le_trans (Nat.add_le_add_left room _) S.fits⟩

/-- Query registers loaded from the chosen resident window's directory.
Only the two vertex IDs vary between range queries on the same window. -/
structure Call (n : Nat) (x y : Fin n) (s : State M) : Prop where
  count : (reg s (liftReg 7)).val = n
  left : (reg s (liftReg 10)).val = x.val
  right : (reg s (liftReg 11)).val = y.val
  first : (reg s (liftReg 2)).val = (treeSource n).first
  visits : (reg s (liftReg 3)).val = (treeSource n).visits
  labels : (reg s (liftReg 5)).val = (arena n).columns.labels
  weights : (reg s (liftReg 6)).val = (arena n).weights.base
  owner : (reg s (liftReg 0)).val = (treePlacement n).tourDepth + tourWords (nodeCount n)
  micro : (reg s (liftReg 12)).val = (treePlacement n).minTable
  control : (reg s (liftReg 13)).val =
    (treePlacement n).blockDesc + 4*blockCount (tourWords (nodeCount n)) (blockWidth (tourWords (nodeCount n)))
  depths : (reg s (liftReg 14)).val = (treePlacement n).tourDepth

private theorem prefix_view (S : Slot workCap) (n : Nat) (room : retainedWords n ≤ S.words)
    (s : State M) :
    ((retainedSlot S n room).view s.data) = (S.view s.data).extract 0 (retainedWords n) := by
  apply Array.ext_getElem?
  intro j
  have size := S.viewSize s.data_size
  have retainedSize : ((retainedSlot S n room).view s.data).size = retainedWords n :=
    (retainedSlot S n room).viewSize s.data_size
  by_cases hit : j < retainedWords n
  · rw [(retainedSlot S n room).viewRead s.data_size (show j < (retainedSlot S n room).words from hit), Array.getElem?_extract, size,
      Nat.min_eq_left room, Nat.sub_zero, ite_eq_left hit, Nat.zero_add,
      S.viewRead s.data_size (Nat.lt_of_lt_of_le hit room)]
    rfl
  · have past : retainedWords n ≤ j := by omega
    rw [Array.getElem?_eq_none (by rw [retainedSize]; exact past),
      Array.getElem?_extract, size, Nat.min_eq_left room, Nat.sub_zero, ite_eq_right hit]

/-- Only these four words may change during a weighted read. -/
structure Scratch (cap : Nat) where
  base : Nat
  fits : base+4 ≤ cap

def Scratch.slot (s : Scratch workCap) : Slot workCap :=
  ⟨s.base, 4, s.fits⟩

def code (wide : 3 < 2^bits) (S : Slot workCap) (room : retainedWords n ≤ S.words)
    (scratch : Scratch workCap) (pin ptr : Word bits) : Program M :=
  RamReadWindow.code (read := retainedSlot S n room) (scratch := scratch.slot) pin ptr
    (Reconstruction.UnionForest.RamMerge.WeightedQuery.query wide).code

theorem run_fromWeightedAt (wide : 16 < 2^bits) (word : workCap < 2^bits)
    (fit : sliceWords n < 2^bits) (input : Input M) (s : State M) (S : Slot workCap)
    (room : retainedWords n ≤ S.words) (scratch : Scratch workCap) (pin ptr : Word bits)
    (P : RamReadWindow.Placement (retainedSlot S n room) scratch.slot pin ptr s)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) {reverse : Bool} {top : Nat} {weight : Fin n → Nat}
    (bounded : ∀ e, weight e ≤ top)
    (resident : WeightedAt wide fit T reverse top weight (S.view s.data))
    (x y : Fin n) (distinct : x ≠ y) (call : Call n x y s) :
    let narrow : 3 < 2^bits := by omega
    let program := code narrow S room scratch pin ptr
    ∃ t used states, ∃ edge : Fin n, used ≤ 673 ∧
      run program input used (Phase.initial s) = some ⟨t, used⟩ ∧
      SuccessfulTrace program input (Phase.initial s) states ⟨t, used⟩ ∧
      tracePeakWords input states = footprint M ∧
      t.pc+1 = program.size ∧ (reg t (liftReg 0)).val = edge.val ∧
      (reg t (liftReg 1)).val = weight edge ∧ edge ≠ root ∧ Separates parent edge x y ∧
      (∀ e, e ≠ root → Separates parent e x y →
        if reverse then weight edge ≤ weight e else weight e ≤ weight edge) ∧
      (∀ j, j < scratch.base ∨ scratch.base+4 ≤ j → t.data[j]? = s.data[j]?) := by
  intro narrow program
  let read := retainedSlot S n room
  let R := recordBanks (arena n) (recordRoom n)
  let G := treeSource n
  let cand := treePlacement n
  have pos := Nat.zero_lt_of_lt root.isLt
  have space : cand.endOfArena ≤ sliceWords n :=
    Nat.le_trans (Nat.le_max_right _ _) (weightedRoom n pos)
  have roomWord := Nat.lt_of_le_of_lt space fit
  have queryFit : 4 ≤ 2^bits := by omega
  obtain ⟨⟨xs, sorted, columns, tables⟩, weights⟩ := resident
  let queryState := RamReadWindow.localState read scratch.slot s
  obtain ⟨live, args⟩ := run_fromResident narrow (arena n) (recordRoom n) T sorted bounded
    queryFit (by decide : 3 < 4) columns weights x y distinct space roomWord tables
  have iEq : RamReadWindow.localInput read scratch.slot s =
      RamStaticEulerSeal.prefixInput (hi := (RamReadWindow.localLayout read scratch.slot hw).inputFits)
        (hw := queryFit) (S.view s.data) live := by
    have sameInput {I J : Input (RamReadWindow.localLayout read scratch.slot hw)}
        (same : I.words = J.words) : I = J := by
      cases I with
      | mk left leftFit =>
        cases J with
        | mk right rightFit =>
          change left = right at same
          subst right
          rfl
    exact sameInput (prefix_view S n room s)
  have eqReg (r : Fin 15) := congrArg Fin.val (RamReadWindow.localState_reg read scratch.slot s r)
  obtain ⟨t, _, w, edge, cost, ran, _, _, got, ew, real, separates, best⟩ :=
    args queryState ((eqReg 7).trans call.count) ((eqReg 10).trans call.left) ((eqReg 11).trans call.right)
      ((eqReg 2).trans call.first) ((eqReg 3).trans call.visits) ((eqReg 5).trans call.labels)
      ((eqReg 6).trans call.weights) ((eqReg 0).trans call.owner) ((eqReg 12).trans call.micro)
      ((eqReg 13).trans call.control) ((eqReg 14).trans call.depths)
  obtain ⟨v, used, states, total, exit, runBig, trace, peak, regs, frame⟩ :=
    RamReadWindow.run_inWindow word input s read scratch.slot pin ptr P _ (by
      rw [iEq]
      exact ran)
  refine ⟨v, used, states, edge, by omega, runBig, trace, peak, ?_, ?_, ?_, real, separates, best, frame⟩
  · rw [exit]
    exact (RamReadWindow.code_size pin ptr _).symm
  · exact (congrArg Fin.val (regs 0)).trans got
  · exact (congrArg Fin.val (regs 1)).trans ew

end PaperB.StaticLookup.RamWeightedWindow
