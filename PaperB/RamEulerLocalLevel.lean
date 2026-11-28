module

public import PaperB.RamPackedMicroLevel
public import PaperB.RamBoundaryLevel
public import PaperB.RamEulerOwnerLookup

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamEulerLocalLevel

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_mov_at sub_val_exact)
open RamLadder (atCell placedTwo index_cell_read)
open MicroLevel (Latest)

variable {bits inputCap workCap length width arenaCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw
local notation "blocks" => blockCount length width

/-- Route the owner descriptor to the local level table. The first
    position, block ID and target remain available in registers 10, 12
    and 14 after the table probe. Register 13 carries the caller header. -/
def prepareCode : Program M :=
  #[.mov 0 10, .mov 10 3, .sub 12 6 12, .sub 3 1 3, .mov 1 5,
    .mov 2 14, .mov 5 11, .add 4 9 10, .loadInput 4 4, .halt]

def preparePhase : Phase M :=
  Phase.ofLast (prepareCode (hi := hi) (hw := hw)) 9 rfl rfl rfl

private structure OwnerArgs (position lo shape minCell source micro width minBase target : Nat)
    (s : State M) : Prop where
  position : (reg s 1).val = position
  start : (reg s 3).val = lo
  shape : (reg s 5).val = shape
  minCell : (reg s 6).val = minCell
  depths : (reg s 9).val = source
  micro : (reg s 10).val = micro
  width : (reg s 11).val = width
  minBase : (reg s 12).val = minBase
  level : (reg s 14).val = target

private structure LocalArgs (micro shape target offset baseDepth width lo block : Nat)
    (s : State M) : Prop where
  micro : (reg s 0).val = micro
  shape : (reg s 1).val = shape
  level : (reg s 2).val = target
  offset : (reg s 3).val = offset
  depth : (reg s 4).val = baseDepth
  width : (reg s 5).val = width
  start : (reg s 10).val = lo
  block : (reg s 12).val = block

private theorem run_prepare (input : Input M) (s : State M)
    {position lo shape source micro minBase target baseDepth k : Nat}
    (args : OwnerArgs position lo shape (minBase + k) source micro width minBase target s)
    (ordered : lo ≤ position)
    (depthCell : atCell input.words (source + lo) baseDepth) :
    ∃ t, run (preparePhase (hi := hi) (hw := hw)).code input 10 (Phase.initial s) =
        some ⟨t, 10⟩ ∧
      LocalArgs micro shape target (position - lo) baseDepth width lo k t ∧ t.data = s.data ∧
      reg t 13 = reg s 13 ∧ reg t 14 = reg s 14 := by
  let code := prepareCode (hi := hi) (hw := hw)
  have size : code.size = 10 := rfl
  obtain ⟨a, setTable, apc, aTable, keepA, dataA⟩ := step_mov_at (input := input)
    (code := code) (s := Phase.initial s) (d := 0) (src := 10) rfl (by change 1 < 10; decide)
  change a.pc = 1 at apc
  obtain ⟨b, saveStart, bpc, bStart, keepB, dataB⟩ := step_mov_at (input := input)
    (code := code) (s := a) (d := 10) (src := 3) (by rw [apc]; rfl) (by rw [apc, size]; decide)
  obtain ⟨c, blockID, cpc, cBlock, keepC, dataC⟩ := step_sub_at (input := input)
    (code := code) (s := b) (dst := 12) (lhs := 6) (rhs := 12)
    (by rw [bpc, apc]; rfl) (by rw [bpc, apc, size]; decide)
  obtain ⟨d, offset, dpc, dOffset, keepD, dataD⟩ := step_sub_at (input := input)
    (code := code) (s := c) (dst := 3) (lhs := 1) (rhs := 3)
    (by rw [cpc, bpc, apc]; rfl) (by rw [cpc, bpc, apc, size]; decide)
  obtain ⟨e, moveShape, epc, eShape, keepE, dataE⟩ := step_mov_at (input := input)
    (code := code) (s := d) (d := 1) (src := 5)
    (by rw [dpc, cpc, bpc, apc]; rfl) (by rw [dpc, cpc, bpc, apc, size]; decide)
  obtain ⟨f, moveLevel, fpc, fLevel, keepF, dataF⟩ := step_mov_at (input := input)
    (code := code) (s := e) (d := 2) (src := 14)
    (by rw [epc, dpc, cpc, bpc, apc]; rfl) (by rw [epc, dpc, cpc, bpc, apc, size]; decide)
  obtain ⟨g, moveWidth, gpc, gWidth, keepG, dataG⟩ := step_mov_at (input := input)
    (code := code) (s := f) (d := 5) (src := 11)
    (by rw [fpc, epc, dpc, cpc, bpc, apc]; rfl) (by rw [fpc, epc, dpc, cpc, bpc, apc, size]; decide)
  have still (r : Fin 15) (n0 : r ≠ 0) (n10 : r ≠ 10) (n12 : r ≠ 12) (n3 : r ≠ 3)
      (n1 : r ≠ 1) (n2 : r ≠ 2) (n5 : r ≠ 5) : reg g r = reg s r := by
    rw [keepG r n5, keepF r n2, keepE r n1, keepD r n3, keepC r n12, keepB r n10, keepA r n0]
    rfl
  have gStart : (reg g 10).val = lo := by
    rw [keepG 10 (by decide), keepF 10 (by decide), keepE 10 (by decide),
      keepD 10 (by decide : (10 : Fin 15) ≠ 3), keepC 10 (by decide : (10 : Fin 15) ≠ 12),
      bStart, keepA 3 (by decide)]
    exact args.start
  have pos : g.pc = 7 := by rw [gpc, fpc, epc, dpc, cpc, bpc, apc]
  have dataG' := dataG.trans (dataF.trans (dataE.trans (dataD.trans (dataC.trans (dataB.trans dataA)))))
  have p7 : Placed code 7 (indexedInputRead 4 9 10) := placedTwo rfl rfl
  obtain ⟨t, readDepth, tpc, tDepth, keepT, dataT⟩ := index_cell_read input p7 pos (by rw [size]; decide)
    (by rw [still 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), args.depths])
    gStart depthCell
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  have begin : Steps code input 7 (Phase.initial s) g :=
    .cons setTable (.cons saveStart (.cons blockID (.cons offset
      (.cons moveShape (.cons moveLevel (.cons moveWidth (.zero g)))))))
  have beginFrame (r : Fin 15) (n0 : r ≠ 0) (n10 : r ≠ 10) (n12 : r ≠ 12) (n3 : r ≠ 3) :
      reg d r = reg s r := by
    rw [keepD r n3, keepC r n12, keepB r n10, keepA r n0]
    rfl
  have bIndex : (reg b 12).val = minBase := by
    rw [keepB 12 (by decide), keepA 12 (by decide)]
    exact args.minBase
  have bCell : (reg b 6).val = minBase + k := by
    rw [keepB 6 (by decide), keepA 6 (by decide)]
    exact args.minCell
  have cVertex : (reg c 1).val = position := by
    rw [keepC 1 (by decide : (1 : Fin 15) ≠ 12), keepB 1 (by decide), keepA 1 (by decide)]
    exact args.position
  have cLo : (reg c 3).val = lo := by
    rw [keepC 3 (by decide : (3 : Fin 15) ≠ 12), keepB 3 (by decide), keepA 3 (by decide)]
    exact args.start
  refine ⟨t, (begin.append readDepth).halts halt, ?_, dataT.trans dataG', ?_, ?_⟩
  · constructor
    · rw [keepT 0 (by decide : (0 : Fin 15) ≠ 4), keepG 0 (by decide), keepF 0 (by decide),
        keepE 0 (by decide), keepD 0 (by decide : (0 : Fin 15) ≠ 3), keepC 0 (by decide : (0 : Fin 15) ≠ 12),
        keepB 0 (by decide), aTable]
      exact args.micro
    · rw [keepT 1 (by decide : (1 : Fin 15) ≠ 4), keepG 1 (by decide), keepF 1 (by decide), eShape,
        beginFrame 5 (by decide) (by decide) (by decide) (by decide), args.shape]
    · rw [keepT 2 (by decide : (2 : Fin 15) ≠ 4), keepG 2 (by decide), fLevel, keepE 14 (by decide),
        beginFrame 14 (by decide) (by decide) (by decide) (by decide), args.level]
    · rw [keepT 3 (by decide : (3 : Fin 15) ≠ 4), keepG 3 (by decide), keepF 3 (by decide), keepE 3 (by decide),
        dOffset, sub_val_exact (by rw [cLo, cVertex]; exact ordered), cLo, cVertex]
    · exact tDepth
    · rw [keepT 5 (by decide : (5 : Fin 15) ≠ 4), gWidth, keepF 11 (by decide), keepE 11 (by decide),
        beginFrame 11 (by decide) (by decide) (by decide) (by decide), args.width]
    · rw [keepT 10 (by decide : (10 : Fin 15) ≠ 4), gStart]
    · rw [keepT 12 (by decide : (12 : Fin 15) ≠ 4), keepG 12 (by decide), keepF 12 (by decide),
        keepE 12 (by decide), keepD 12 (by decide : (12 : Fin 15) ≠ 3), cBlock,
        sub_val_exact (by rw [bIndex, bCell]; omega), bIndex, bCell]
      omega
  · rw [keepT 13 (by decide : (13 : Fin 15) ≠ 4),
      still 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [keepT 14 (by decide : (14 : Fin 15) ≠ 4),
      still 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]


private def prepareAndMicro : Phase M :=
  (preparePhase (hi := hi) (hw := hw)).link (MicroLevel.Ram.queryPhase (hi := hi) (hw := hw))

/-- Resolve one Euler position to the latest hit in its block prefix.
    Preserve the block coordinates and target needed by the miss path. -/
def queryPhase (wide : 1 < 2 ^ bits) : Phase M :=
  (RamEulerOwnerLookup.queryPhase (hi := hi) (hw := hw) wide).link (prepareAndMicro (hi := hi) (hw := hw))

private theorem agree_regs {s t : State M} (same : s.regs = t.regs) (r : Fin 15) :
    reg s r = reg t r := by
  change s.regs[r.val]'(by rw [s.regs_size]; exact r.isLt) =
    t.regs[r.val]'(by rw [t.regs_size]; exact r.isLt)
  simp only [same]

theorem run_local (wide : 1 < 2 ^ bits) (input : Input M)
    (B : RamBlockMetadata.Banks length blocks arenaCap) {positive : 0 < width} {nonempty : 0 < length}
    (values : Fin length → Nat) (unit : UnitSteps values) (i : Fin length) (h micro : Nat)
    (metadata : ∀ k, RamBlockMetadata.BlockPublished B values k input.words)
    (depths : ∀ p : Fin length, atCell input.words (B.source + p.val) (values p))
    (table : MicroLevel.Ram.Payload input micro width)
    (targetFit : h + width < 2 ^ bits) (widthFit : width + width < 2 ^ bits)
    (s : State M) (ownerReg : (reg s 0).val = B.source + length) (positionReg : (reg s 1).val = i.val)
    (depthReg : (reg s 9).val = B.source) (microReg : (reg s 10).val = micro)
    (widthReg : (reg s 11).val = width) (minReg : (reg s 12).val = B.positionMinimum)
    (levelReg : (reg s 14).val = h) :
    let P := uniformPartition length width positive nonempty
    let k := P.owner i
    let lo := k.val * width
    ∃ t work states, work ≤ 34 ∧
      run (queryPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (queryPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      Latest (fun j => if fit : lo + j < length then values ⟨lo + j, fit⟩ else 0)
        h (i.val - lo + 1) (reg t 0).val ∧ (reg t 10).val = lo ∧ (reg t 12).val = k.val ∧
      reg t 13 = reg s 13 ∧ reg t 14 = reg s 14 ∧ t.data = s.data := by
  intro P k lo
  have contains := P.contains i
  have startEq : P.start k = lo := by simp only [lo, P, uniformPartition, Array.getElem_ofFn]
  change P.start k ≤ i.val ∧ i.val < P.stop k at contains
  rw [startEq] at contains
  have startFit : lo < length := Nat.lt_of_le_of_lt contains.1 i.isLt
  have stopEq : P.stop k = min ((k.val + 1) * width) length := by
    simp only [P, uniformPartition, Array.getElem_ofFn]
  let last := RamBlockMetadata.blockLast k
  let clipped := last + 1 - lo
  have eqLast : last + 1 = P.stop k := by
    unfold last RamBlockMetadata.blockLast
    rw [stopEq, Nat.succ_mul]
    have upper := contains.2
    rw [stopEq, Nat.succ_mul] at upper
    omega
  have relLength : i.val - lo < clipped := by dsimp only [clipped]; omega
  obtain ⟨a, ownerRun, descriptor, dataA, keepA⟩ :=
    RamEulerOwnerLookup.run_position wide input B values positive nonempty i s ownerReg positionReg metadata
  obtain ⟨fits, short, shapeReg⟩ := descriptor.shape
  have sizeFit : lo + clipped ≤ length := fits
  have clippedFit : clipped ≤ width := short
  let shape := blockShape values lo clipped sizeFit clippedFit
  have shapeA : (reg a 5).val = shape.val := shapeReg
  have args : OwnerArgs i.val lo shape.val (B.positionMinimum + k.val) B.source
      micro width B.positionMinimum h a :=
    ⟨by rw [keepA 1 (by decide), positionReg], descriptor.start, shapeA,
      descriptor.positionCell, by rw [keepA 9 (by decide), depthReg], by rw [keepA 10 (by decide), microReg],
      by rw [keepA 11 (by decide), widthReg], by rw [keepA 12 (by decide), minReg],
      by rw [keepA 14 (by decide), levelReg]⟩
  obtain ⟨b, prepRun, prepared, dataB, headerB, levelB⟩ :=
    run_prepare input a args contains.1 (depths ⟨lo, startFit⟩)
  let offset : Fin width := ⟨i.val - lo, Nat.lt_of_lt_of_le relLength clippedFit⟩
  have steps := blockShape_matches values lo clipped sizeFit clippedFit
    (fun off fit => unit (lo + off) (by omega))
  obtain ⟨c, _, work, bound, localRun, _, _, latest, dataC, keepC⟩ :=
    MicroLevel.Ram.run_block input table values startFit sizeFit clippedFit shape steps h offset
      relLength b targetFit widthFit prepared.micro prepared.shape prepared.level prepared.offset
      prepared.depth prepared.width
  let microPhase := MicroLevel.Ram.queryPhase (hi := hi) (hw := hw)
  obtain ⟨u, _, regsU, dataU, runU, _, _⟩ :=
    run_linked_pair (preparePhase (hi := hi) (hw := hw)) microPhase.code
      (Nat.zero_lt_of_lt microPhase.haltFits) prepRun localRun
  let tail := prepareAndMicro (hi := hi) (hw := hw)
  obtain ⟨t, states, regsT, dataT, ran, trace, peak⟩ :=
    run_linked_pair (RamEulerOwnerLookup.queryPhase (hi := hi) (hw := hw) wide) tail.code
      (Nat.zero_lt_of_lt tail.haltFits) ownerRun runU
  have regT (r : Fin 15) : reg t r = reg c r := agree_regs (regsT.trans regsU) r
  refine ⟨t, 11 + (10 + work), states, by omega, ran, trace, peak, ?_, ?_, ?_, ?_, ?_,
    dataT.trans (dataU.trans (dataC.trans (dataB.trans dataA)))⟩
  · rw [regT 0]
    exact latest
  · rw [regT 10, keepC 10 (by decide), prepared.start]
  · rw [regT 12, keepC 12 (by decide), prepared.block]
  · rw [regT 13, keepC 13 (by decide), headerB, keepA 13 (by decide)]
  · rw [regT 14, keepC 14 (by decide), levelB, keepA 14 (by decide)]

/-- Interpret the actual local answer. On a miss the existing tour
    theorem supplies both the strict depth test for the boundary code
    and the transfer of its ancestor back to the query position. -/
theorem interpret_latest {N blockCount : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : LabelledQuotient.ValidDepthTree root parent depth)
    (tour : EulerColumns root parent length) (P : BlockPartition length blockCount)
    (i : Fin length) (h answer : Nat) (good : h ≤ depth (tour.vertex i))
    (last : let lo := P.start (P.owner i)
      Latest (fun j => if room : lo + j < length then depth (tour.vertex ⟨lo + j, room⟩) else 0)
        h (i.val - lo + 1) answer) :
    let lo := P.firstPosition (P.owner i)
    (answer = 0 ∧ h < depth (tour.vertex lo) ∧
      ∀ x, LabelledQuotient.IsForestAncestor parent x (tour.vertex lo) → depth x = h →
        LabelledQuotient.IsForestAncestor parent x (tour.vertex i)) ∨
    ∃ j : Fin length, lo.val ≤ j.val ∧
      answer = j.val - lo.val + 1 ∧
      LabelledQuotient.IsForestAncestor parent (tour.vertex j) (tour.vertex i) ∧
      depth (tour.vertex j) = h := by
  intro lo
  have start : lo.val ≤ i.val := (P.contains i).1
  change Latest (fun j => if room : lo.val + j < length then depth (tour.vertex ⟨lo.val + j, room⟩) else 0)
    h (i.val - lo.val + 1) answer at last
  have read_position (q : Fin length) (after : lo.val ≤ q.val) :
      (if room : lo.val + (q.val - lo.val) < length
        then depth (tour.vertex ⟨lo.val + (q.val - lo.val), room⟩) else 0) = depth (tour.vertex q) := by
    have offset : lo.val + (q.val - lo.val) = q.val := by omega
    have inside : lo.val + (q.val - lo.val) < length := by rw [offset]; exact q.isLt
    rw [dite_eq_left inside, show (⟨_, inside⟩ : Fin length) = q from Fin.ext offset]
  rcases last with miss | hit
  · obtain ⟨zero, none⟩ := miss
    have skip (q : Fin length) (after : lo.val ≤ q.val) (before : q.val ≤ i.val) :
        depth (tour.vertex q) ≠ h := by
      intro eq
      have relative : q.val - lo.val < i.val - lo.val + 1 := by omega
      exact none (q.val - lo.val) relative ((read_position q after).trans eq)
    obtain ⟨strict, transfer⟩ := tour.level_of_block_miss tree lo i start h good skip
    exact Or.inl ⟨zero, strict, transfer⟩
  · obtain ⟨relative, encoded, before, level, noneLater⟩ := hit
    have fit : lo.val + relative < length := by have := i.isLt; omega
    let j : Fin length := ⟨lo.val + relative, fit⟩
    have notLate : j.val ≤ i.val := by change lo.val + relative ≤ i.val; omega
    have levelEq : depth (tour.vertex j) = h := by
      change (if room : lo.val + relative < length
        then depth (tour.vertex ⟨lo.val + relative, room⟩) else 0) = h at level
      rwa [dite_eq_left fit] at level
    have lastHit (q : Fin length) (after : j.val < q.val) (upto : q.val ≤ i.val) :
        depth (tour.vertex q) ≠ h := by
      intro eq
      change lo.val + relative < q.val at after
      have later : relative < q.val - lo.val := by omega
      have before : q.val - lo.val < i.val - lo.val + 1 := by omega
      exact noneLater _ later before ((read_position q (by omega)).trans eq)
    exact Or.inr ⟨j, by change lo.val ≤ lo.val + relative; omega,
      by change answer = (lo.val + relative) - lo.val + 1; omega,
      tour.level_of_last_hit tree j i notLate h good levelEq lastHit, levelEq⟩


/-- Resolve a nonzero local answer to the vertex in the Euler column.
    Register 0 holds the encoded offset and register 10 the block start. -/
def readHitCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 2 ⟨1, wide⟩, .sub 0 0 2, .add 0 10 0, .add 3 1 0, .loadInput 3 3, .halt]

def readHitPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (readHitCode (hi := hi) (hw := hw) wide) 5 rfl rfl rfl

theorem run_readHit (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    {start j visitBase vertex : Nat} (ordered : start ≤ j)
    (encoded : (reg s 0).val = j - start + 1) (startReg : (reg s 10).val = start)
    (visitReg : (reg s 1).val = visitBase) (visitCell : atCell input.words (visitBase + j) vertex) :
    ∃ t, run (readHitPhase (hi := hi) (hw := hw) wide).code input 6 (Phase.initial s) =
        some ⟨t, 6⟩ ∧
      (reg t 3).val = vertex ∧ t.data = s.data := by
  let code := readHitCode (hi := hi) (hw := hw) wide
  have addr : j < inputCap := by
    obtain ⟨w, cell, _⟩ := Option.map_eq_some_iff.mp visitCell
    have fits := (Array.getElem?_eq_some_iff.mp cell).1
    change visitBase + j < input.words.size at fits
    rw [input.size_eq] at fits
    change visitBase + j < inputCap at fits
    omega
  obtain ⟨a, setup, apc, one, keepA, dataA⟩ :=
    RamForestProgram.Sweep.step_imm_at (input := input) (code := code) (s := Phase.initial s)
      (d := 2) (w := ⟨1, wide⟩) rfl (by change 1 < 6; decide)
  change a.pc = 1 at apc
  have aOne : (reg a 2).val = 1 := congrArg Fin.val one
  have aEncoded : (reg a 0).val = j - start + 1 := by
    rw [keepA 0 (by decide)]
    exact encoded
  obtain ⟨b, decode, bpc, diff, keepB, dataB⟩ :=
    step_sub_at (input := input) (code := code) (s := a) (dst := 0) (lhs := 0) (rhs := 2)
      (by rw [apc]; rfl) (by rw [apc]; change 2 < 6; decide)
  have bOffset : (reg b 0).val = j - start := by
    rw [diff, sub_val_exact (by rw [aOne, aEncoded]; omega), aOne, aEncoded]
    omega
  have bStart : (reg b 10).val = start := by
    rw [keepB 10 (by decide : (10 : Fin 15) ≠ 0), keepA 10 (by decide)]
    exact startReg
  obtain ⟨c, locate, cpc, result, keepC, dataC⟩ :=
    step_add_at (input := input) (code := code) (s := b) (dst := 0) (lhs := 10) (rhs := 0)
      (by rw [bpc, apc]; rfl) (by rw [bpc, apc]; change 3 < 6; decide)
  have position : (reg c 0).val = j := by
    rw [result, WordOps.add_no_wrap _ _ (by rw [bStart, bOffset]; omega), bStart, bOffset]
    omega
  have placed : Placed code 3 (indexedInputRead 3 1 0) := placedTwo rfl rfl
  obtain ⟨t, hit, tpc, found, _, dataT⟩ := index_cell_read input placed (by rw [cpc, bpc, apc])
    (by change 5 < 6; decide) (by
      rw [keepC 1 (by decide : (1 : Fin 15) ≠ 0), keepB 1 (by decide : (1 : Fin 15) ≠ 0),
        keepA 1 (by decide)]
      exact visitReg) position visitCell
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  have path : Steps code input 5 (Phase.initial s) t :=
    (Steps.cons setup (.cons decode (.cons locate (.zero c)))).append hit
  exact ⟨t, path.halts halt, found, dataT.trans (dataC.trans (dataB.trans dataA))⟩

end PaperB.StaticLookup.RamEulerLocalLevel
