module

public import PaperB.RamOwnerRetainedView

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace PaperB.StaticLookup.RamOwnerRetention

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)
open RamForestProgram.RawBuild
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def literal (wide : 5950 < 2^bits) (r : Fin 15) (value : Nat)
    (fits : value ≤ 5950) : Op bits :=
  .constant r ⟨value, Nat.lt_of_le_of_lt fits wide⟩

private def columnOps (wide : 5950 < 2^bits) : List (Op bits) :=
  -- Inverse rank column and forest-bank offsets.
  [.add 8 3 3, .add 9 8 8, .add 8 8 9,
   .add 9 1 1, .add 10 9 9, .add 12 10 10, .add 12 12 1,
   .add 8 8 12, literal wide 7 7 (by decide), .add 8 8 7,
   literal wide 7 1 (by decide), .add 9 12 1, .add 9 9 3, .add 9 9 8, .add 9 9 7,
   .add 12 1 7, .add 10 12 12, .add 10 10 12, .add 10 10 9,
   .add 11 10 12, .add 12 11 12,
   .add 3 4 4, .add 3 3 4,
   .add 13 1 1, .add 7 13 13, .add 13 13 7]

private def scaleBits : List Bool :=
  [true,true,true,true,false,true,false,false,true,false,true,false,true]

private def bitOps {bits : Nat} (b : Bool) : List (Op bits) :=
  if b then [.add 14 14 14, .add 14 14 4] else [.add 14 14 14]

private def scaleValue (k : Nat) : List Bool → Nat → Nat
  | [], x => x
  | b::bs, x => scaleValue k bs (x+x + if b then k else 0)

private theorem scaleValue_ge (k : Nat) (bs : List Bool) (x : Nat) : x ≤ scaleValue k bs x := by
  induction bs generalizing x with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    unfold scaleValue
    exact Nat.le_trans (by omega) (ih _)

private theorem scaleValue_mul (bs : List Bool) (k c : Nat) :
    scaleValue k bs (c*k) = scaleValue 1 bs c * k := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [scaleValue, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
    · simpa only [Nat.add_mul] using ih (c+c)
    · simpa only [Nat.add_mul, Nat.one_mul] using ih (c+c+1)

private theorem setReg_self (I : Image) (r : Fin 15) : I.setReg r (I.reg r) = I := by
  cases I with
  | mk f mem =>
    simp only [Image.setReg, Image.mk.injEq, and_true]
    funext j
    by_cases h : j = r <;> simp [h]

private theorem setReg_twice (I : Image) (r : Fin 15) (a b : Nat) :
    (I.setReg r a).setReg r b = I.setReg r b := by
  cases I with
  | mk f mem =>
    simp only [Image.setReg, Image.mk.injEq, and_true]
    funext j
    by_cases h : j = r <;> simp [h]

private theorem bit_view (bs : List Bool) (I : Image) :
    eval (bs.flatMap (bitOps (bits := bits))) I =
      I.setReg 14 (scaleValue (I.reg 4) bs (I.reg 14)) := by
  induction bs generalizing I with
  | nil => exact (setReg_self I 14).symm
  | cons b bs ih =>
    let doubled := I.setReg 14 (I.reg 14 + I.reg 14)
    cases b
    · change eval (bs.flatMap bitOps) doubled = _
      rw [ih, setReg_twice]
      simp [doubled, Image.setReg, scaleValue]
    · let added := doubled.setReg 14 (doubled.reg 14+doubled.reg 4)
      change eval (bs.flatMap bitOps) added = _
      rw [ih]
      change ((I.setReg 14 (I.reg 14 + I.reg 14)).setReg 14
        (I.reg 14+I.reg 14+I.reg 4)).setReg 14 _ = _
      rw [setReg_twice, setReg_twice]
      simp [added, doubled, Image.setReg, scaleValue]

private theorem bit_fits (bs : List Bool) (I : Image)
    (bound : scaleValue (I.reg 4) bs (I.reg 14) < 2^bits) :
    Fits workCap (bs.flatMap (bitOps (bits := bits))) I := by
  induction bs generalizing I with
  | nil => trivial
  | cons b bs ih =>
    have final := scaleValue_ge (I.reg 4) bs (I.reg 14+I.reg 14 + if b then I.reg 4 else 0)
    cases b <;> simp only [scaleValue, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at bound final
    · change I.reg 14 + I.reg 14 < _ ∧ Fits workCap (bs.flatMap bitOps) ((Op.add 14 14 14).eval I)
      exact ⟨by omega, ih _ (by simpa [Op.eval, Image.setReg, Nat.two_mul] using bound)⟩
    · change _ ∧ _ ∧ Fits workCap (bs.flatMap bitOps) ((Op.add 14 14 4).eval ((Op.add 14 14 14).eval I))
      refine ⟨?_, ?_, ih _ (by simpa [Op.eval, Image.setReg, Nat.two_mul] using bound)⟩ <;>
        simp only [Op.fits, Op.eval, Image.setReg, Fin.reduceEq, ite_true, ite_false] <;> omega

private def sizePrefix {bits : Nat} : List (Op bits) :=
  [.copy 14 4] ++ scaleBits.flatMap bitOps

private theorem prefix_view (I : Image) :
    eval (sizePrefix (bits := bits)) I = I.setReg 14 (16021*I.reg 4) := by
  change eval (scaleBits.flatMap (bitOps (bits := bits))) (I.setReg 14 (I.reg 4)) = _
  rw [bit_view]
  change (I.setReg 14 (I.reg 4)).setReg 14 (scaleValue (I.reg 4) scaleBits (I.reg 4)) = _
  rw [setReg_twice]
  have v := scaleValue_mul scaleBits (I.reg 4) 1
  rw [Nat.one_mul] at v
  exact congrArg (I.setReg 14) v

private def sizeSuffix (wide : 5950 < 2^bits) : List (Op bits) :=
  [literal wide 7 5950 (by decide), .add 14 14 7]

private def sizeOps (wide : 5950 < 2^bits) : List (Op bits) :=
  sizePrefix ++ sizeSuffix wide

private def geometry (wide : 5950 < 2^bits) : List (Op bits) :=
  columnOps wide ++ sizeOps wide

private theorem fits_append (first rest : List (Op bits)) (I : Image)
    (h : Fits workCap first I) (h' : Fits workCap rest (eval first I)) :
    Fits workCap (first ++ rest) I := by
  induction first generalizing I with
  | nil => exact h'
  | cons o os ih => exact ⟨h.1, ih _ h.2 h'⟩

private abbrev RankColumns (n m : Nat) : Prop :=
  ranksBase n m = 9*n+6*m+7 ∧
  jumpBase n m = 19*n+7*m+8 ∧
  backFstBase n m = 22*n+7*m+11 ∧
  backSndBase n m = 23*n+7*m+12 ∧
  labelsBase n m = 24*n+7*m+13

private theorem rank_columns (n m : Nat) : RankColumns n m := by
  simp [RankColumns, ranksBase, labelsBase, backSndBase, backFstBase, jumpBase, dictBase,
    candSndBBase, candFstBBase, candSndABase, candFstABase, predBufBase, rowEndBase,
    rowStartBase, orderBase, stampsBase, indegBase, csrArenaWords] <;> omega

private theorem arena_words (k : Nat) : RamQuotientArena.extraWords k = 16021*k+5950 := by
  rw [RamQuotientArena.extraWords, RamWeightedSlices.totalWords_eq, RamPairTreeBuild.arenaWords]
  omega

private theorem geometry_fits (wide : 5950 < 2^bits) (I : Image)
    (columns : labelsBase (I.reg 1) (I.reg 3) + I.reg 1 ≤ I.reg 5)
    (arena : I.reg 5 + RamQuotientArena.extraWords (I.reg 4) ≤ workCap)
    (word : workCap < 2^bits) : Fits workCap (geometry wide) I := by
  rw [(rank_columns (I.reg 1) (I.reg 3)).2.2.2.2] at columns
  rw [arena_words] at arena
  have available : 16021*I.reg 4+5950 < 2^bits := by omega
  apply fits_append
  · simp [columnOps, literal, Fits, Op.fits, Op.eval, Image.setReg] <;> omega
  · let J := eval (columnOps wide) I
    have count : J.reg 4 = I.reg 4 := rfl
    apply fits_append
    · change True ∧ Fits workCap (scaleBits.flatMap bitOps) (J.setReg 14 (J.reg 4))
      refine ⟨trivial, bit_fits _ _ ?_⟩
      simp only [Image.setReg, Fin.reduceEq, ite_true, ite_false, count]
      have scaled := scaleValue_mul scaleBits (I.reg 4) 1
      rw [Nat.one_mul] at scaled
      rw [scaled]
      change 16021 * I.reg 4 < _
      omega
    · change Fits workCap (sizeSuffix wide) (eval (sizePrefix (bits := bits)) J)
      rw [prefix_view]
      change True ∧ 16021*J.reg 4+5950 < 2^bits ∧ True
      exact ⟨trivial, by rwa [count], trivial⟩

private theorem geometry_values (wide : 5950 < 2^bits) (I : Image) :
    let E := eval (geometry wide) I
    E.reg 0 = I.reg 0 ∧ E.reg 1 = I.reg 1 ∧ E.reg 2 = I.reg 2 ∧ E.reg 5 = I.reg 5 ∧
    E.reg 6 = I.reg 6 ∧
    E.reg 8 = ranksBase (I.reg 1) (I.reg 3) ∧ E.reg 9 = jumpBase (I.reg 1) (I.reg 3) ∧
    E.reg 10 = backFstBase (I.reg 1) (I.reg 3) ∧ E.reg 11 = backSndBase (I.reg 1) (I.reg 3) ∧
    E.reg 12 = labelsBase (I.reg 1) (I.reg 3) ∧ E.reg 3 = 3*I.reg 4 ∧ E.reg 4 = I.reg 4 ∧
    E.reg 13 = 6*I.reg 1 ∧ E.reg 14 = RamQuotientArena.extraWords (I.reg 4) := by
  obtain ⟨ranks, records, left, right, labels⟩ := rank_columns (I.reg 1) (I.reg 3)
  let J := eval (columnOps wide) I
  have evaluated : eval (geometry wide) I = eval (sizeSuffix wide) (eval (sizePrefix (bits := bits)) J) := by
    unfold geometry sizeOps
    rw [show eval (columnOps wide ++ (sizePrefix ++ sizeSuffix wide)) I =
      eval (sizePrefix ++ sizeSuffix wide) J from List.foldl_append]
    exact List.foldl_append
  rw [evaluated, prefix_view]
  simp [sizeSuffix, J, columnOps, literal, eval, Op.eval, Image.setReg, ranks, records,
    left, right, labels, arena_words] <;> omega

private def writeCells (wide : 5950 < 2^bits) : List (Op bits) :=
  let storePair (a count : Fin 15) : List (Op bits) :=
    [.store 0 a, .add 0 0 7, .store 0 count, .add 0 0 7]
  [literal wide 7 3 (by decide), .store 0 7, literal wide 7 1 (by decide), .add 0 0 7,
   literal wide 7 19 (by decide), .store 0 7, literal wide 7 1 (by decide), .add 0 0 7] ++
  storePair 8 1 ++ storePair 12 1 ++ storePair 9 3 ++ storePair 10 4 ++
  storePair 11 4 ++ storePair 6 13 ++ storePair 5 14 ++
  [literal wide 7 16 (by decide), .subtract 0 0 7]

private theorem write_fits (wide : 5950 < 2^bits) (I : Image)
    (room : I.reg 0+16 ≤ workCap) (word : workCap < 2^bits) :
    Fits workCap (writeCells wide) I := by
  simp [writeCells, literal, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell] <;> omega

private def ImageDescriptors (I : Image) (base : Nat) : List Span → Prop
  | [] => True
  | a::as => I.cell base = some a.start ∧ I.cell (base+1) = some a.words ∧
      ImageDescriptors I (base+2) as

private theorem written (wide : 5950 < 2^bits) (I : Image) :
    let E := eval (writeCells wide) I
    E.reg 0 = I.reg 0 ∧ E.reg 2 = I.reg 2 ∧
    ImageDescriptors E (I.reg 0)
      [⟨3,19⟩,⟨I.reg 8,I.reg 1⟩,⟨I.reg 12,I.reg 1⟩,⟨I.reg 9,I.reg 3⟩,
       ⟨I.reg 10,I.reg 4⟩,⟨I.reg 11,I.reg 4⟩,⟨I.reg 6,I.reg 13⟩,⟨I.reg 5,I.reg 14⟩] := by
  simp [writeCells, literal, eval, Op.eval, Image.setReg, Image.setCell, ImageDescriptors,
    Nat.add_assoc] <;> omega

private theorem written_frame (wide : 5950 < 2^bits) (I : Image) (j : Nat)
    (outside : j < I.reg 0 ∨ I.reg 0+16 ≤ j) :
    (eval (writeCells wide) I).cell j = I.cell j := by
  have ne (k : Nat) (hk : k < 16) : j ≠ I.reg 0+k := by omega
  have first : j ≠ I.reg 0 := by omega
  simp [writeCells, literal, eval, Op.eval, Image.setReg, Image.setCell, Nat.add_assoc, ne, first]

private theorem descriptors_from_image (s : State M) (rows : List Span) (base : Nat)
    (found : ImageDescriptors (image s) base rows) : Descriptors s.data base rows := by
  induction rows generalizing base with
  | nil => exact True.intro
  | cons a as ih => exact ⟨found.1, found.2.1, ih _ found.2.2⟩

private theorem image_cell_injective {s t : State M} (j : Nat)
    (same : (image t).cell j = (image s).cell j) : t.data[j]? = s.data[j]? := by
  apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
  exact same

/-- Entry registers contain the descriptor and output bases and the owner's
raw vertex count, raw arc count, forest size, arena floor and base-row start. -/
structure RetentionRegisters (s : State M) (table dst vertices arcs nodes floor bases : Nat) : Prop where
  tableAt : (image s).reg 0 = table
  verticesAt : (image s).reg 1 = vertices
  destinationAt : (image s).reg 2 = dst
  arcsAt : (image s).reg 3 = arcs
  nodesAt : (image s).reg 4 = nodes
  floorAt : (image s).reg 5 = floor
  basesAt : (image s).reg 6 = bases

/-- Calculate and install the range descriptors, restarting the descriptor cursor. -/
def prepareDescriptors (wide : 5950 < 2^bits) : Phase M :=
  opsPhase (geometry wide ++ writeCells wide)

theorem run_prepareDescriptors (H : LabelledQuotient) (F : JumpForest)
    {floor bases mapsAt table dst : Nat} (large : 3 ≤ H.vertexCount)
    (positive : 0 < F.size) (occupied : F.size ≤ H.vertexCount+1)
    (columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : mapsAt+18*F.size ≤ floor) (baseLo : 22 ≤ bases) (baseHi : bases+6*H.vertexCount ≤ floor)
    (arena : floor+RamQuotientArena.extraWords F.size ≤ workCap)
    (word : workCap < 2^bits) (wide : 5950 < 2^bits) (input : Input M) (s : State M)
    (args : RetentionRegisters s table dst H.vertexCount H.arcCount F.size floor bases)
    (room : table+16 ≤ workCap) :
    let X := RamQuotientArena.fromFloor H F floor bases mapsAt large positive occupied
      columns maps baseLo baseHi arena word
    ∃ t, run (prepareDescriptors (hi := hi) (hw := hw) wide).code input 89 (Phase.initial s) =
      some ⟨t,89⟩ ∧ Descriptors t.data table (lookupSpans X) ∧
      (image t).reg 0 = table ∧ (image t).reg 2 = dst ∧
      (∀ j, j < table ∨ table+16 ≤ j → t.data[j]? = s.data[j]?) := by
  intro X
  obtain ⟨tableAt,verticesAt,destinationAt,arcsAt,nodesAt,floorAt,basesAt⟩ := args
  obtain ⟨sameTable, sizeReg, sameDst, sameFloor, sameBases, ranks, records, left, right, labels, triples,
    sameNodes, baseWords, words⟩ := geometry_values wide (image s)
  have geomRoom := geometry_fits wide (image s)
    (by rw [verticesAt, arcsAt, floorAt]; exact columns)
    (by rw [floorAt, nodesAt]; exact arena) word
  have fit := fits_append (geometry wide) (writeCells wide) (image s) geomRoom
    (write_fits wide _ (by rw [sameTable,tableAt]; exact room) word)
  obtain ⟨t, ran, effect⟩ := run_ops input s _ fit
  change image t = eval (writeCells wide) (eval (geometry wide) (image s)) at effect
  obtain ⟨reset, destination, result⟩ := written wide (eval (geometry wide) (image s))
  rw [← effect, sameTable, tableAt] at reset
  rw [← effect, sameDst, destinationAt] at destination
  rw [← effect, sameTable, tableAt, ranks, sizeReg, labels, records, left, right, triples, sameNodes,
    sameBases, baseWords, sameFloor, words, verticesAt, arcsAt, nodesAt, basesAt, floorAt] at result
  refine ⟨t, ran, descriptors_from_image t (lookupSpans X) table result, reset, destination, ?_⟩
  intro j outside
  apply image_cell_injective j
  rw [effect, written_frame]
  · rfl
  · rwa [sameTable, tableAt]

/-- The loop can calculate the descriptors and serialize the owner in one fixed phase. -/
def retainFromRegisters (wide : 5950 < 2^bits) : Phase M :=
  (prepareDescriptors wide).link (packLookup (Nat.lt_trans (by decide : 1 < 5950) wide))

theorem run_retainFromRegisters (H : LabelledQuotient) (F : JumpForest)
    {floor bases mapsAt table dst : Nat} (large : 3 ≤ H.vertexCount)
    (positive : 0 < F.size) (occupied : F.size ≤ H.vertexCount+1)
    (columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : mapsAt+18*F.size ≤ floor) (baseLo : 22 ≤ bases) (baseHi : bases+6*H.vertexCount ≤ floor)
    (arena : floor+RamQuotientArena.extraWords F.size ≤ table)
    (tableBefore : table+16 ≤ dst)
    (word : workCap < 2^bits) (wide : 5950 < 2^bits) (input : Input M) (s : State M)
    (args : RetentionRegisters s table dst H.vertexCount H.arcCount F.size floor bases)
    (destinationFit : dst+RamQuotientArena.extraWords F.size+8*H.vertexCount+5*F.size+19 ≤ workCap) :
    let X := RamQuotientArena.fromFloor H F floor bases mapsAt large positive occupied
      columns maps baseLo baseHi (by omega) word
    let words := payloadWords (lookupSpans X)
    let cost := 6*words+178
    let code := (retainFromRegisters (hi := hi) (hw := hw) wide).code
    ∃ t states, run code input cost (Phase.initial s) = some ⟨t,cost⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t,cost⟩ ∧
      tracePeakWords input states = footprint M ∧ Descriptors t.data table (lookupSpans X) ∧
      PackedAt s.data t.data dst (lookupSpans X) ∧
      (∀ j, (j < table ∨ table+16 ≤ j) → (j < dst ∨ dst+words ≤ j) → t.data[j]? = s.data[j]?) := by
  intro X words cost code
  obtain ⟨middle, prepared, descriptors, cursor, output, prepareFrame⟩ :=
    run_prepareDescriptors H F large positive occupied columns maps baseLo baseHi
      (by omega) word wide input s args (by omega)
  have directory : X.L.read.drops.directory ≤ table := by
    change floor+4+5*F.size+4+16*F.size ≤ table
    rw [arena_words] at arena
    omega
  have beforeSource := lookupSpans_before X directory arena
  have fit : dst+words ≤ workCap := by
    dsimp only [words]
    rw [lookupSpans_words]
    omega
  let narrow := Nat.lt_trans (by decide : 1 < 5950) wide
  obtain ⟨copied, packedRun, packed, copyFrame⟩ :=
    run_packLookup X narrow word input middle cursor output descriptors tableBefore
      (fun a mem => Nat.le_trans (beforeSource a mem) (by omega)) fit
  obtain ⟨t, _, _, same, ran, _, _⟩ :=
    run_linked_pair (prepareDescriptors wide) (packLookup narrow).code
      (Nat.zero_lt_of_lt (packLookup (hi := hi) (hw := hw) narrow).haltFits) prepared packedRun
  have work : 89+(6*words+89) = cost := by dsimp only [cost]; omega
  rw [work] at ran
  have runCode : run code input cost (Phase.initial s) = some ⟨t,cost⟩ := ran
  obtain ⟨states, trace⟩ := run_has_successfulTrace runCode
  refine ⟨t, states, runCode, trace, trace.peak_eq, ?_, ?_, ?_⟩
  · rw [same]
    exact descriptors.keep (show table+2*(lookupSpans X).length ≤ dst from tableBefore)
      (fun j below => copyFrame j (.inl below))
  · rw [same]
    exact packed.source_keep beforeSource (fun j below => prepareFrame j (.inl below))
  · intro j outsideWrite outsideCopy
    rw [same,copyFrame j outsideCopy,prepareFrame j outsideWrite]


section OuterSlice

open RamDataSliceAdapter (SliceConfig SliceSim BodyRelocated liftRunWithPayload)

variable {outerIn outerCap : Nat}
variable {outerInFit : outerIn ≤ 2^bits} {outerFit : outerCap ≤ 2^bits}

private abbrev ownerLoopLayout : RamProgram.Layout bits :=
  ⟨17, outerIn, outerCap, outerInFit, outerFit⟩

local notation "Outer" => ownerLoopLayout (outerInFit := outerInFit) (outerFit := outerFit)

/-- Execute the serializer as a returning worker in an outer owner arena.
The local descriptor and payload are certified at the relocated addresses. -/
theorem run_retainInOwnerSlice (H : LabelledQuotient) (F : JumpForest)
    {floor bases mapsAt table dst : Nat} (large : 3 ≤ H.vertexCount)
    (positive : 0 < F.size) (occupied : F.size ≤ H.vertexCount+1)
    (columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : mapsAt+18*F.size ≤ floor) (baseLo : 22 ≤ bases) (baseHi : bases+6*H.vertexCount ≤ floor)
    (arena : floor+RamQuotientArena.extraWords F.size ≤ table) (tableBefore : table+16 ≤ dst)
    (word : workCap < 2^bits) (wide : 5950 < 2^bits) (input : Input M) (s : State M)
    (args : RetentionRegisters s table dst H.vertexCount H.arcCount F.size floor bases)
    (destinationFit : dst+RamQuotientArena.extraWords F.size+8*H.vertexCount+5*F.size+19 ≤ workCap)
    {outerCode : Program Outer} (outerInput : Input Outer) {outerStart : State Outer}
    {inPin workPin : Word bits} {inBase workBase entry : Nat}
    (slice : SliceConfig M Outer inPin workPin inBase workBase input outerStart.data)
    (entryState : SliceSim (regs := 16) rfl rfl workBase entry outerStart.data (Phase.initial s) outerStart)
    (body : BodyRelocated (regs := 16) rfl inPin workPin
      (retainFromRegisters (hi := hi) (hw := hw) wide).code outerCode entry)
    (exitFit : entry+4*(retainFromRegisters (hi := hi) (hw := hw) wide).code.size < outerCode.size) :
    let X := RamQuotientArena.fromFloor H F floor bases mapsAt large positive occupied
      columns maps baseLo baseHi (by omega) word
    let words := payloadWords (lookupSpans X)
    let code := (retainFromRegisters (hi := hi) (hw := hw) wide).code
    ∃ t : State Outer, ∃ mem : Array (Word bits), ∃ work,
      words ≤ 43950*H.vertexCount ∧ work ≤ 4*(6*words+178) ∧
      Steps outerCode outerInput work outerStart t ∧ t.pc = entry+4*code.size ∧
      (∀ j < workCap, t.data[workBase+j]? = mem[j]?) ∧
      (∀ j, j < workBase ∨ workBase+workCap ≤ j → t.data[j]? = outerStart.data[j]?) ∧
      Descriptors t.data (workBase+table) (lookupSpans X) ∧
      RetainedView s.data t.data (workBase+dst) (lookupSpans X) ∧
      (∀ j, (j < table ∨ table+16 ≤ j) → (j < dst ∨ dst+words ≤ j) → mem[j]? = s.data[j]?) := by
  intro X words code
  obtain ⟨worker, _, ran, _, _, descriptors, packed, frame⟩ :=
    run_retainFromRegisters H F large positive occupied columns maps baseLo baseHi arena tableBefore
      word wide input s args destinationFit
  let valid (mem : Array (Word bits)) :=
    Descriptors mem table (lookupSpans X) ∧ PackedAt s.data mem dst (lookupSpans X) ∧
      (∀ j, (j < table ∨ table+16 ≤ j) → (j < dst ∨ dst+words ≤ j) → mem[j]? = s.data[j]?)
  have workerResult : ∃ t : State M, ∃ steps,
      steps ≤ 6*words+178 ∧ run code input steps (Phase.initial (Phase.initial s)) = some ⟨t,steps⟩ ∧
      valid t.data := ⟨worker, 6*words+178, Nat.le_refl _, ran, descriptors, packed, frame⟩
  obtain ⟨t, mem, work, bounded, steps, pc, stored, outside, proved⟩ :=
    liftRunWithPayload rfl rfl outerInput workerResult rfl slice entryState body exitFit
  have linear : words ≤ 43950*H.vertexCount :=
    lookupSpans_linear X occupied (by rw [arena_words]; omega)
  have tableRoom : table+2*(lookupSpans X).length ≤ workCap := by
    change table+16 ≤ workCap
    omega
  have payloadRoom : dst+words ≤ workCap := by
    dsimp only [words]
    rw [lookupSpans_words]
    omega
  exact ⟨t,mem,work,linear,bounded,steps,pc,stored,outside,
    proved.1.relocate tableRoom stored,
    proved.2.1.toRetainedView.relocate payloadRoom stored,proved.2.2⟩

end OuterSlice

end PaperB.StaticLookup.RamOwnerRetention
