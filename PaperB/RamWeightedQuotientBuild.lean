module

public import PaperB.RamWeightedSlices
public import PaperB.RamWeightedArguments

public import PaperB.RamTreeBuildCapacity

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace PaperB.StaticLookup.RamWeightedSlices

open LabelledQuotient
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram.DepthSeek (Records)
open RamForestProgram.RawBuild (rawWorkCap)
open RamLadder (atCell)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open Reconstruction.UnionForest (nodeCount final final_tree final_parent_earlier)
open Reconstruction.UnionForest.RamMerge
open _root_.EX24.PreStep (boundedJumpParent)
open RamStaticTreeBanks (placement)
open RamTreeSourceDirectory (source)
open ExitMap.Retention (RankBound)

variable {bits n : Nat}

private theorem argWide (wide : 16 < 2^bits) : 12 < 2^bits :=
  Nat.lt_trans (by decide : 12 < 16) wide

private theorem queryFit (wide : 16 < 2^bits) : 4 ≤ 2^bits := by omega

private def fromHeader {cap : Nat} {fit : cap ≤ 2^bits}
    (wide : 16 < 2^bits) (p : Phase (subLayout cap fit)) : Phase (subLayout cap fit) :=
  pipelinePhase [RamWeightedArguments.load (argWide wide), p]

private theorem run_fromHeader {cap : Nat} {fit : cap ≤ 2^bits}
    (wide : 16 < 2^bits) (p : Phase (subLayout cap fit)) (s : State (subLayout cap fit))
    (room : 13 ≤ cap) (values : Fin 7 → Nat) (header : RamWeightedArguments.Header values s.data)
    (limit : Nat) (post : Array (Word bits) → Prop)
    (ready : ∀ u : State (subLayout cap fit), u.data = s.data →
      (∀ j, (reg u (RamWeightedArguments.argument j)).val = values j) →
      ∃ t work, work ≤ limit ∧ run p.code subInput work (Phase.initial u) = some ⟨t, work⟩ ∧ post t.data) :
    ∃ t work, work ≤ limit+16 ∧
      run (fromHeader wide p).code subInput work (Phase.initial s) = some ⟨t, work⟩ ∧ post t.data := by
  obtain ⟨a, load, regs, data⟩ :=
    RamWeightedArguments.run_load (argWide wide) subInput s room values header
  obtain ⟨b, w, work, ranB, ok⟩ := ready a data regs
  have phases : PhasesRun subInput [RamWeightedArguments.load (argWide wide), p]
      s (Phase.initial b) (15+(w+1)) := .cons load (.cons ranB .nil)
  obtain ⟨t, _, _, mem, ran, _, _⟩ := run_pipeline phases
  exact ⟨t, _, by omega, ran, by rw [mem, Phase.initial_data]; exact ok⟩

/-- Specification of a resident weighted index in its final local window. -/
def WeightedAt (wide : 16 < 2^bits) (localFit : sliceWords n < 2^bits)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) (reverse : Bool) (top : Nat) (weight : Fin n → Nat)
    (data : Array (Word bits)) : Prop :=
  let A := arena n
  let R := TreeRecords.recordBanks A (recordRoom n)
  let p := placement (nodeCount n) (source R).limit
  let space : p.endOfArena ≤ sliceWords n :=
    Nat.le_trans (Nat.le_max_right _ _) (weightedRoom n (Nat.zero_lt_of_lt root.isLt))
  let word : p.endOfArena < 2^bits := Nat.lt_of_le_of_lt space localFit
  (∃ xs, ∃ ordered : Reconstruction.WeightedOrder.Sorted root reverse top weight xs,
    Columns A.columns (final parent ordered.order) data ∧
    RamTreeStaticBuild.Resident R space word (final_tree T ordered.order)
      (final_parent_earlier T ordered.order) (queryFit wide) data) ∧
  ∀ v : Fin n, atCell data (A.weights.base+v.val) (weight v)

def sourceBase : Nat := 13

def dropBank (n : Nat) : RamEndpointRows.Banks n (sliceWords n) where
  descriptor := sourceBase+3*n
  records := sourceBase
  left := 0
  right := 0
  rows := sourceBase+3*n+4
  descriptorBefore := Nat.le_refl _
  recordsBefore := Nat.le_add_right _ _
  leftBefore := by omega
  rightBefore := by omega
  fits := by unfold sourceBase sliceWords; omega

def dropArgs (n : Nat) : Fin 7 → Nat :=
  fun i => #[sourceBase, (dropBank n).rows+4, (arena n).weights.base,
    (arena n).parents.parents, n, 0, 0][i.val]'i.isLt

structure DropSeed {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F}
    (D : RamCanonicalDrops.Numbering H rank F valid) (data : Array (Word bits)) : Prop where
  parents : Records sourceBase F data
  drops : RamCanonicalDrops.PackedDrops D (dropBank F.size) data
  header : Gather.Header (arena F.size).parents (⟨0, D.positive⟩ : Fin F.size) data
  args : RamWeightedArguments.Header (dropArgs F.size) data

def dropStage {cap : Nat} {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F}
    (P : Placement F.size cap) (D : RamCanonicalDrops.Numbering H rank F valid)
    (rankArc : ∀ u v : Fin H.vertexCount, H.HasQuotientArc u v → rank u < rank v)
    (flat : H.IsFlat) (wide : 16 < 2^bits)
    (localFit : sliceWords F.size < 2^bits) (baseFit : P.drops.base < 2^bits) :
    Stage bits P.drops where
  wordsFit := Nat.le_of_lt localFit
  baseFits := baseFit
  code := (fromHeader wide (RamDropWeightInputs.build wide)).code
  ready := DropSeed D
  built := WeightedAt wide localFit (RamDropWeightInputs.validTree valid D.positive) true F.size
    (RamDropWeightInputs.dropWeightAt D)
  bound := WeightedStatic.buildWork F.size+14*F.size+50
  run_local := by
    intro s seed
    apply run_fromHeader wide _ s (by change 13 ≤ sliceWords F.size; unfold sliceWords; omega) _ seed.args
    intro a unchanged args
    have records : Records sourceBase F a.data := by rw [unchanged]; exact seed.parents
    have rows : RamCanonicalDrops.PackedDrops D (dropBank F.size) a.data := by rw [unchanged]; exact seed.drops
    have header : Gather.Header (arena F.size).parents (⟨0, D.positive⟩ : Fin F.size) a.data := by
      rw [unchanged]; exact seed.header
    have positive := D.positive
    have parentsBefore : sourceBase+3*F.size ≤ (arena F.size).weights.base := by
      change sourceBase+3*F.size ≤ rawWorkCap F.size 0
      unfold sourceBase rawWorkCap
      omega
    have rowsBefore : (dropBank F.size).rows+4+5*F.size ≤ (arena F.size).weights.base := by
      change sourceBase+3*F.size+4+4+5*F.size ≤ rawWorkCap F.size 0
      unfold sourceBase rawWorkCap
      omega
    have endWord : (arena F.size).parents.parents+F.size < 2^bits := by
      change rawWorkCap F.size 0+F.size+F.size < 2^bits
      unfold rawWorkCap sliceWords at *
      omega
    have room := recordRoom F.size
    have space := weightedRoom F.size positive
    obtain ⟨t, w, _, cost, ran, _, _, index, weights⟩ :=
      RamDropWeightInputs.run_build wide subInput a records D (dropBank F.size) rows rankArc flat
        (arena F.size) parentsBefore rowsBefore endWord room space (Nat.lt_of_le_of_lt space localFit)
        header (args 0) (args 1) (args 2) (args 3) (args 4) (queryFit wide)
    exact ⟨t, w, cost, ran, index, weights⟩

def occurrenceArgs (n top : Nat) : Fin 7 → Nat :=
  fun i => #[0, 0, (arena (4*n+1)).weights.base, (arena (4*n+1)).parents.parents,
    4*n+1, sourceBase, top][i.val]'i.isLt

structure OccurrenceSeed (F : Occurrence.Forest n) (top : Nat) (data : Array (Word bits)) : Prop where
  rows : Occurrence.Scan.PackedTree F sourceBase data
  header : Gather.Header (arena (4*n+1)).parents 0 data
  args : RamWeightedArguments.Header (occurrenceArgs n top) data

def occurrenceStage {cap : Nat} (S : Slot cap) (size : S.words = sliceWords (4*n+1))
    (F : Occurrence.Forest n) (top : Nat) (upper : Bool)
    (bounds : ∀ v : Occurrence.Site n, RankBound top (F.entering v).2)
    (wide : 16 < 2^bits) (localFit : sliceWords (4*n+1) < 2^bits) (baseFit : S.base < 2^bits) :
    Stage bits S := by
  cases S with
  | mk base words fits =>
    change words = sliceWords (4*n+1) at size
    subst words
    exact {
      wordsFit := Nat.le_of_lt localFit
      baseFits := baseFit
      code := (fromHeader wide (Occurrence.Weights.build wide upper)).code
      ready := OccurrenceSeed F top
      built := WeightedAt wide localFit (Occurrence.Weights.validTree F) (!upper) top
        (Occurrence.Weights.weight upper top F)
      bound := WeightedStatic.buildWork (4*n+1)+22*(4*n+1)+56
      run_local := by
        intro s seed
        apply run_fromHeader wide _ s (by change 13 ≤ sliceWords (4*n+1); unfold sliceWords; omega) _ seed.args
        intro a unchanged args
        have before : sourceBase+1+4*(4*n+1) ≤ (arena (4*n+1)).weights.base := by
          change sourceBase+1+4*(4*n+1) ≤ rawWorkCap (4*n+1) 0
          unfold sourceBase rawWorkCap
          omega
        have endWord : (arena (4*n+1)).parents.parents+(4*n+1) < 2^bits := by
          change rawWorkCap (4*n+1) 0+(4*n+1)+(4*n+1) < 2^bits
          unfold rawWorkCap sliceWords at *
          omega
        have room := recordRoom (4*n+1)
        have space := weightedRoom (4*n+1) (by omega)
        obtain ⟨t, w, _, cost, ran, _, _, index, weights⟩ :=
          Occurrence.Weights.run_build wide subInput a F sourceBase top upper
            (by rw [unchanged]; exact seed.rows) bounds (arena (4*n+1)) before endWord
            room space (Nat.lt_of_le_of_lt space localFit)
            (by rw [unchanged]; exact seed.header)
            (args 2) (args 3) (args 4) (args 5) (args 6) (queryFit wide)
        exact ⟨t, w, cost, ran, index, weights⟩ }

variable {inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- The quotient's three weighted constructors, each starting with
its own packed header. The pointer cells are in the enclosing arena. -/
def packedProgram (n : Nat) (wide : 16 < 2^bits)
    (fitD : sliceWords n < 2^bits) (fitO : sliceWords (4*n+1) < 2^bits) (pin d l u : Word bits) : Program M :=
  let dropLocal := (fromHeader wide (RamDropWeightInputs.build
    (hi := Nat.zero_le _) (hw := Nat.le_of_lt fitD) wide)).code
  let lowerLocal := (fromHeader wide (Occurrence.Weights.build
    (hi := Nat.zero_le _) (hw := Nat.le_of_lt fitO) wide false)).code
  let upperLocal := (fromHeader wide (Occurrence.Weights.build
    (hi := Nat.zero_le _) (hw := Nat.le_of_lt fitO) wide true)).code
  tripleCode dropLocal lowerLocal upperLocal pin d l u

private theorem fromHeader_code_congr {x y : Nat}
    {hx : x ≤ 2^bits} {hy : y ≤ 2^bits} (wide : 16 < 2^bits)
    {p : Phase (subLayout x hx)} {q : Phase (subLayout y hy)}
    (same : p.code = q.code) : (fromHeader wide p).code = (fromHeader wide q).code :=
  RamTreeBuildCapacity.pipeCons rfl (RamTreeBuildCapacity.pipeCons same rfl)

private theorem tripleCode_congr (pin d l u : Word bits)
    {d₁ l₁ u₁ d₂ l₂ u₂ : Array (Instr bits 15)}
    (drop : d₁ = d₂) (lower : l₁ = l₂) (upper : u₁ = u₂) :
    tripleCode (hi := hi) (hw := hw) d₁ l₁ u₁ pin d l u =
      tripleCode (hi := hi) (hw := hw) d₂ l₂ u₂ pin d l u := by
  rw [drop, lower, upper]

/-- The sizes in the stage contracts leave the constructor code unchanged. -/
theorem packedProgram_capacity {x y : Nat} (wide : 16 < 2^bits)
    (dx : sliceWords x < 2^bits) (ox : sliceWords (4*x+1) < 2^bits)
    (dy : sliceWords y < 2^bits) (oy : sliceWords (4*y+1) < 2^bits)
    (pin d l u : Word bits) :
    packedProgram (hi := hi) (hw := hw) x wide dx ox pin d l u =
      packedProgram (hi := hi) (hw := hw) y wide dy oy pin d l u :=
  tripleCode_congr pin d l u
    (fromHeader_code_congr wide (RamTreeBuildCapacity.drop_capacity wide))
    (fromHeader_code_congr wide (RamTreeBuildCapacity.occurrence_capacity wide false))
    (fromHeader_code_congr wide (RamTreeBuildCapacity.occurrence_capacity wide true))

theorem run_packedProgram {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F}
    (P : Placement F.size workCap) (D : RamCanonicalDrops.Numbering H rank F valid)
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat) (O : Occurrence.Forest F.size) (top : Nat)
    (bounds : ∀ v : Occurrence.Site F.size, RankBound top (O.entering v).2)
    (wide : 16 < 2^bits) (fitD : sliceWords F.size < 2^bits)
    (fitO : sliceWords (4*F.size+1) < 2^bits)
    (input : Input M) (s : State M) (pin d l u : Word bits)
    (pinBefore : pin.val < P.base) (dBefore : d.val < P.base)
    (lBefore : l.val < P.base) (uBefore : u.val < P.base)
    (empty : atCell s.data pin.val 0) (dAt : atCell s.data d.val P.drops.base)
    (lAt : atCell s.data l.val P.lower.base) (uAt : atCell s.data u.val P.upper.base)
    (dropRows : DropSeed D (P.drops.view s.data))
    (lowRows : OccurrenceSeed O top (P.lower.view s.data))
    (highRows : OccurrenceSeed O top (P.upper.view s.data)) :
    let costD := WeightedStatic.buildWork F.size+14*F.size+50
    let costO := WeightedStatic.buildWork (4*F.size+1)+22*(4*F.size+1)+56
    let code := packedProgram F.size wide fitD fitO pin d l u
    ∃ t work states, work ≤ 4*(costD+2*costO)+3 ∧
      run code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ t.pc+1 = code.size ∧
      WeightedAt wide fitD (RamDropWeightInputs.validTree valid D.positive) true F.size
        (RamDropWeightInputs.dropWeightAt D) (P.drops.view t.data) ∧
      WeightedAt wide fitO (Occurrence.Weights.validTree O) true top
        (Occurrence.Weights.weight false top O) (P.lower.view t.data) ∧
      WeightedAt wide fitO (Occurrence.Weights.validTree O) false top
        (Occurrence.Weights.weight true top O) (P.upper.view t.data) ∧
      (∀ j, j < P.base ∨ P.base+totalWords F.size ≤ j → t.data[j]? = s.data[j]?) := by
  intro costD costO code
  have dFits := P.drops.fits
  have lFits := P.lower.fits
  have uFits := P.upper.fits
  have dSize : 0 < P.drops.words := by change 0 < sliceWords F.size; unfold sliceWords; omega
  have lSize : 0 < P.lower.words := by change 0 < sliceWords (4*F.size+1); unfold sliceWords; omega
  have uSize : 0 < P.upper.words := by change 0 < sliceWords (4*F.size+1); unfold sliceWords; omega
  let drop := dropStage P D rankArc flat wide fitD (by omega)
  let low := occurrenceStage P.lower rfl O top false bounds wide fitO (by omega)
  let high := occurrenceStage P.upper rfl O top true bounds wide fitO (by omega)
  obtain ⟨t, work, states, charged, ran, trace, peak, endPC, resultD, resultL, resultU, frame⟩ :=
    run_triple P drop low high input s pin d l u pinBefore dBefore lBefore uBefore empty dAt lAt uAt
      dropRows lowRows highRows
  have charge : work ≤ 4*(costD+costO+costO)+3 := charged
  exact ⟨t, work, states, by omega, ran, trace, peak, endPC, resultD, resultL, resultU, frame⟩

end PaperB.StaticLookup.RamWeightedSlices
