module

public import PaperB.RamCanonicalDrops

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace PaperB.StaticLookup.RamCanonicalDropPack

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (slNext)
open RamForestProgram.RawBuild
open RamEndpointRows (Banks)
open RamCanonicalDrops (Numbering PackedDrops)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval phase)

/-- The output section starts beyond the existing labels. It reserves
    exactly four directory words and five words per occupied pair node. -/
def banks (n m nodes descriptor cap : Nat) (occupied : nodes ≤ n+1)
    (before : labelsBase n m + n ≤ descriptor) (room : descriptor + 4 + 5 * nodes ≤ cap) : Banks nodes cap := by
  have a : jumpBase n m + 3 * nodes ≤ backFstBase n m := by unfold backFstBase; omega
  have b : backFstBase n m + nodes ≤ backSndBase n m := by unfold backSndBase; omega
  have c : backSndBase n m + nodes ≤ labelsBase n m := by unfold labelsBase; omega
  exact ⟨descriptor, jumpBase n m, backFstBase n m, backSndBase n m, descriptor+4,
    Nat.le_refl _, by omega, by omega, by omega, room⟩

/-- The four descriptor words consumed by the drop-edge reader. -/
structure PackedHeader {n cap bits : Nat} (B : Banks n cap) (data : Array (Word bits)) : Prop where
  records : atCell data B.descriptor B.records
  left : atCell data (B.descriptor+1) B.left
  right : atCell data (B.descriptor+2) B.right
  rows : atCell data (B.descriptor+3) B.rows

private theorem jump_formula (n m : Nat) : jumpBase n m = 19*n + 7*m + 8 := by
  unfold jumpBase dictBase candSndBBase candFstBBase candSndABase candFstABase predBufBase
    rowEndBase rowStartBase ranksBase orderBase stampsBase indegBase csrArenaWords
  omega

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def lit (wide : 8 < 2 ^ bits) (value : Nat) (small : value ≤ 8) : Word bits :=
  ⟨value, Nat.lt_of_le_of_lt small wide⟩

/-- Compute the existing packed addresses from the quotient dimensions
    in registers 0 and 4, then read the actual occupied count. -/
private def setupOps (wide : 8 < 2 ^ bits) : List (Op bits) :=
  [.add 2 0 0, .add 3 2 2, .add 5 3 3, .add 6 5 5, .add 6 6 2, .add 6 6 0,
    .add 2 4 4, .add 3 2 2, .add 3 3 2, .add 3 3 4, .add 6 6 3,
    .constant 2 (lit wide 8 (by decide)), .add 6 6 2,
    .constant 2 (lit wide 1 (by decide)), .add 3 0 2, .add 5 3 3, .add 5 5 3,
    .add 7 6 5, .add 8 7 3, .copy 9 14, .store 9 6, .add 9 9 2,
    .store 9 7, .add 9 9 2, .store 9 8, .add 9 9 2,
    .constant 12 (lit wide 4 (by decide)), .add 13 14 12, .store 9 13,
    .constant 2 (lit wide 2 (by decide)), .read 1 2]

def setupPhase (wide : 8 < 2 ^ bits) : Phase M := phase (setupOps wide)

private theorem reg_same (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem reg_other (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem cell_same (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem reg_store (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

set_option linter.unusedSimpArgs false in
theorem run_setup (wide : 8 < 2 ^ bits) (input : Input M) (s : State M)
    {n m nodes descriptor : Nat} (occupied : nodes ≤ n+1)
    (before : labelsBase n m + n ≤ descriptor) (room : descriptor + 4 + 5 * nodes ≤ workCap)
    (limits : descriptor + 4 + 5 * nodes < 2 ^ bits)
    (nWord : (reg s 0).val = n) (mWord : (reg s 4).val = m)
    (dWord : (reg s 14).val = descriptor) (count : atCell s.data slNext nodes) :
    let B := banks n m nodes descriptor workCap occupied before room
    ∃ t, run (setupPhase wide).code input 32 (Phase.initial s) = some ⟨t, 32⟩ ∧
      (reg t 1).val = nodes ∧ (reg t 14).val = descriptor ∧
      atCell t.data B.descriptor B.records ∧ atCell t.data (B.descriptor + 1) B.left ∧
      atCell t.data (B.descriptor + 2) B.right ∧ atCell t.data (B.descriptor + 3) B.rows ∧
      (∀ a, a < descriptor ∨ descriptor + 4 ≤ a → t.data[a]? = s.data[a]?) := by
  intro B
  let I : Image := ⟨fun r => (reg s r).val, fun p => (s.data[p]?).map Fin.val⟩
  have nVal : I.reg 0 = n := nWord
  have mVal : I.reg 4 = m := mWord
  have dVal : I.reg 14 = descriptor := dWord
  have countVal : I.cell 2 = some nodes := count
  have sourceLimit : 19*n + 7*m + 8 + 4*(n+1) ≤ descriptor := by
    unfold labelsBase backSndBase backFstBase at before
    rw [jump_formula] at before
    omega
  have d0 : (2 : Nat) ≠ descriptor := by omega
  have d1 : (2 : Nat) ≠ descriptor+1 := by omega
  have d2 : (2 : Nat) ≠ descriptor+2 := by omega
  have d3 : (2 : Nat) ≠ descriptor+3 := by omega
  have third : descriptor + 1 + 1 + 1 = descriptor + 3 := by omega
  have second : descriptor + 1 + 1 = descriptor + 2 := by omega
  have ne23 : descriptor+2 ≠ descriptor+3 := by omega
  have ne12 : descriptor+1 ≠ descriptor+2 := by omega
  have ne13 : descriptor+1 ≠ descriptor+3 := by omega
  have ne01 : descriptor ≠ descriptor+1 := by omega
  have ne02 : descriptor ≠ descriptor+2 := by omega
  have ne03 : descriptor ≠ descriptor+3 := by omega
  have safe : Fits workCap (setupOps wide) I := by
    simp (config := { maxSteps := 300000 }) (disch := decide) only [setupOps, lit, Fits, Op.fits, Op.eval, reg_same, reg_other, cell_same,
      reg_store, Image.setCell, Fin.val_mk, nVal, mVal, dVal, countVal, d0, d1, d2, d3,
      Option.isSome_some, Option.getD_some, true_and, and_true, ite_false, third, second]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (setupOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  have contents (a : Nat) : (t.data[a]?).map Fin.val =
    if a = descriptor + 3 then some B.rows else if a = descriptor + 2 then some B.right else
    if a = descriptor + 1 then some B.left else if a = descriptor then some B.records else I.cell a := by
    rw [out.2]
    simp (config := { maxSteps := 300000 }) (disch := decide) only [eval, setupOps, lit, List.foldl_cons, List.foldl_nil, Op.eval,
      reg_same, reg_other, reg_store, cell_same, Fin.val_mk, nVal, mVal, dVal, Image.setCell,
      third, second]
    by_cases last : a = descriptor + 3
    · simp only [last, ite_true, Option.some.injEq]
      try rfl
    · by_cases right : a = descriptor + 2
      · simp only [last, right, ne23, ite_false, ite_true, Option.some.injEq]
        change _ = backSndBase n m
        unfold backSndBase backFstBase
        rw [jump_formula]; omega
      · by_cases left : a = descriptor + 1
        · simp only [last, right, left, ne12, ne13, ite_false, ite_true, Option.some.injEq]
          change _ = backFstBase n m
          unfold backFstBase
          rw [jump_formula]; omega
        · by_cases first : a = descriptor
          · simp only [last, right, left, first, ne01, ne02, ne03, ite_false, ite_true, Option.some.injEq]
            change _ = jumpBase n m
            rw [jump_formula]; omega
          · simp only [last, right, left, first, ite_false]
  refine ⟨t, ran, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [out.1]
    simp (config := { maxSteps := 300000 }) (disch := decide) only [eval, setupOps, lit, List.foldl_cons, List.foldl_nil,
      Op.eval, reg_same, reg_other, reg_store, cell_same, Fin.val_mk, nVal, mVal, dVal,
      Image.setCell, countVal, d0, d1, d2, d3, Option.getD_some, ite_false, third, second]
  · rw [out.1, RamLayoutStraight.eval_reg_eq (setupOps wide) I 14 (by simp [setupOps, Op.destination]), dVal]
  · change (t.data[descriptor]?).map Fin.val = _
    rw [contents]
    simp (disch := omega)
  · change (t.data[descriptor+1]?).map Fin.val = _
    rw [contents]
    simp (disch := omega)
  · change (t.data[descriptor+2]?).map Fin.val = _
    rw [contents]
    simp (disch := omega)
  · change (t.data[descriptor+3]?).map Fin.val = _
    rw [contents]
    simp
  · intro a outside
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    rw [contents]
    have a0 : a ≠ descriptor := by omega
    have a1 : a ≠ descriptor + 1 := by omega
    have a2 : a ≠ descriptor + 2 := by omega
    have a3 : a ≠ descriptor + 3 := by omega
    simp only [a0, a1, a2, a3, ite_false]
    rfl

def buildPhase (wide : 8 < 2 ^ bits) : Phase M :=
  (setupPhase wide).link (RamEndpointScan.buildPhase (by omega))

/-- The native forest columns feed the exact drop scanner. The RAM
    writes its directory, loads the occupied count from the forest's
    root record area, and fills the verified canonical drop cells. -/
theorem run_fromForest (wide : 8 < 2 ^ bits) (input : Input M) (s : State M)
    {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat} {F : JumpForest}
    (forest : ForestColumns H rank F s.data) (descriptor : Nat)
    (before : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ descriptor)
    (room : descriptor + 4 + 5 * F.size ≤ workCap)
    (limits : descriptor + 4 + 5 * F.size < 2 ^ bits)
    (nWord : (reg s 0).val = H.vertexCount) (mWord : (reg s 4).val = H.arcCount)
    (dWord : (reg s 14).val = descriptor) :
    let B := banks H.vertexCount H.arcCount F.size descriptor workCap forest.occupied before room
    ∃ t work states, ∃ D : Numbering H rank F forest.records.valid, work ≤ 113 * F.size + 61 ∧
      run (buildPhase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ PackedDrops D B t.data ∧
      RamCanonicalDrops.NumberedColumns D t.data ∧ PackedHeader B t.data ∧
      (∀ addr, addr < descriptor ∨ descriptor + 4 + 5 * F.size ≤ addr → t.data[addr]? = s.data[addr]?) := by
  intro B
  obtain ⟨a, ra, countA, baseA, recA, leftA, rightA, outputA, frameA⟩ :=
    run_setup wide input s forest.occupied before room limits nWord mWord dWord forest.count
  have keyFit : H.vertexCount < 2 ^ bits := by
    unfold labelsBase backSndBase backFstBase at before
    rw [jump_formula] at before
    omega
  have prefixFrame (addr : Nat) (inside : addr < labelsBase H.vertexCount H.arcCount) :
      a.data[addr]? = s.data[addr]? := frameA addr (Or.inl (by omega))
  obtain ⟨b, wb, _, D, cost, rb, _, _, ready, numbered, frameB⟩ :=
    RamCanonicalDrops.run_columns (by omega) input s a forest B prefixFrame rfl rfl rfl countA baseA
      recA leftA rightA outputA limits keyFit
  let last := RamEndpointScan.buildPhase (hi := hi) (hw := hw) (show 4 < 2 ^ bits by omega)
  obtain ⟨t, states, _, data, ran, trace, peak⟩ := run_linked_pair (setupPhase (hi := hi) (hw := hw) wide)
    last.code (Nat.zero_lt_of_lt last.haltFits) ra rb
  refine ⟨t, 32 + wb, states, D, by omega, ran, trace, peak, ?_, ?_, ?_, ?_⟩
  · rw [data]; exact ready
  · exact numbered.keep forest.occupied (fun i hi => by
      rw [data, frameB i (.inl (by change i < descriptor + 4; omega)),
        frameA i (.inl (by omega))])
  · have dir : PackedHeader B a.data := ⟨recA,leftA,rightA,outputA⟩
    have endDir : B.rows = B.descriptor+4 := rfl
    have live (j : Nat) (bound : j < B.rows) : t.data[j]? = a.data[j]? := by
      rw [data, frameB j (.inl bound)]
    constructor
    · unfold atCell
      rw [live (B.descriptor) (by omega)]
      exact dir.records
    · unfold atCell
      rw [live (B.descriptor+1) (by omega)]
      exact dir.left
    · unfold atCell
      rw [live (B.descriptor+2) (by omega)]
      exact dir.right
    · unfold atCell
      rw [live (B.descriptor+3) (by omega)]
      exact dir.rows
  · intro addr frame
    have unchanged : addr < B.rows ∨ B.rows + 5 * F.size ≤ addr := by
      change addr < descriptor + 4 ∨ descriptor + 4 + 5 * F.size ≤ addr
      omega
    rw [data, frameB _ unchanged, frameA _ (by omega)]

end PaperB.StaticLookup.RamCanonicalDropPack
