module

public import PaperB.RamQuotientNativeBuild
public import PaperB.RamPairTreeWindow

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamQuotientWindows

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout Placement WeightedAt sliceWords totalWords)
open RamQuotientSeed (Pointers PointerValues NativeRows Sources Registers image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)
open RamLadder (atCell)
open ExitMap.Retention (RankBound)
open OracleContract (L)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Windows (n cap : Nat) where
  weighted : Placement n cap
  ordinary : RamPairTreeWindow.Window n cap
  adjacent : weighted.base + totalWords n = ordinary.base

def Windows.words (_ : Windows n workCap) : Nat :=
  totalWords n + RamPairTreeBuild.arenaWords n

theorem Windows.words_le (P : Windows n workCap) (positive : 0 < n) :
    P.words ≤ 21900*n := by
  have := RamQuotientSeed.nativeWords_le n positive
  unfold Windows.words RamPairTreeBuild.arenaWords
  omega

structure Addresses (bits : Nat) where
  weighted : Pointers bits
  tree : Word bits
  args : Word bits

def Addresses.treePtrs (A : Addresses bits) : RamPairTreeWindow.Pointers bits :=
  ⟨A.weighted.empty,A.tree⟩

structure Saved (A : Addresses bits) (n records base : Nat) (data : Array (Word bits)) : Prop where
  count : atCell data A.args.val n
  rows : atCell data (A.args.val+1) records
  base : atCell data (A.args.val+2) base

private def loadOps (wide : 16 < 2^bits) (A : Addresses bits) : List (Op bits) :=
  [.constant 14 A.args, .read 0 14,
    .constant 11 ⟨1,Nat.lt_trans (by decide : 1 < 16) wide⟩,
    .add 14 14 11, .read 2 14, .add 14 14 11, .read 9 14]

private def load (wide : 16 < 2^bits) (A : Addresses bits) : Phase M :=
  opsPhase (loadOps wide A)

private theorem run_load (wide : 16 < 2^bits) (word : workCap < 2^bits)
    (P : Windows n workCap) (A : Addresses bits) (input : Input M) (s : State M)
    {records : Nat} (room : A.args.val+3 ≤ workCap)
    (args : Saved A n records P.ordinary.base s.data) :
    ∃ t, run (load wide A).code input 8 (Phase.initial s) = some ⟨t,8⟩ ∧
      RamPairTreeWindow.InputAt P.ordinary records t ∧ t.data = s.data := by
  have h0 : (image s).cell A.args.val = some n := args.count
  have h1 : (image s).cell (A.args.val+1) = some records := args.rows
  have h2 : (image s).cell (A.args.val+1+1) = some P.ordinary.base := args.base
  have safe : Fits workCap (loadOps wide A) (image s) := by
    simp [loadOps, Fits, Op.eval, Op.fits, Image.setReg, h0, h1, h2]
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s (loadOps wide A) safe
  refine ⟨t,ran,⟨?_,?_,?_⟩,RamDecodeDrops.memory_eq eq (fun _ => rfl)⟩ <;>
    rw [eq] <;> simp [loadOps, eval, Op.eval, Image.setReg, h0, h1, h2]

private def ordinaryTail (n : Nat) (wide : 16 < 2^bits)
    (fit : RamPairTreeBuild.arenaWords n ≤ 2^bits) (A : Addresses bits) : Program M :=
  let args := load (hi := hi) (hw := hw) wide A
  join args.code (RamPairTreeWindow.build n wide fit A.treePtrs) args.haltPC args.haltFits

private theorem weightedSize (n : Nat) (wide : 21 < 2^bits) (fitD : sliceWords n < 2^bits)
    (fitO : sliceWords (4*n+1) < 2^bits) (p : Pointers bits) :
    0 < (RamQuotientSeed.fromNative (hi := hi) (hw := hw) n wide fitD fitO p).size := by
  unfold RamQuotientSeed.fromNative join
  rw [Array.size_append, Array.size_set, Array.size_map]
  have := (RamQuotientSeed.prepare (hi := hi) (hw := hw) wide p).haltFits
  omega

/-- Build the existing three weighted indexes, then the ordinary pair
indexes, with no movement of the completed windows. -/
def build (n : Nat) (wide : 21 < 2^bits) (fitD : sliceWords n < 2^bits)
    (fitO : sliceWords (4*n+1) < 2^bits) (fitT : RamPairTreeBuild.arenaWords n ≤ 2^bits)
    (A : Addresses bits) : Program M :=
  let first := RamQuotientSeed.fromNative (hi := hi) (hw := hw) n wide fitD fitO A.weighted
  join first (ordinaryTail n (by omega) fitT A) (first.size-1) (by
    have pos : 0 < first.size := weightedSize (hi := hi) (hw := hw) n wide fitD fitO A.weighted
    omega)

/-- The owner size is read from memory by the two branches of the
window builder, leaving the instruction sequence independent of it. -/
theorem build_capacity {u v : Nat} (wide : 21 < 2^bits)
    (du : sliceWords u < 2^bits) (ou : sliceWords (4*u+1) < 2^bits)
    (tu : RamPairTreeBuild.arenaWords u ≤ 2^bits)
    (dv : sliceWords v < 2^bits) (ov : sliceWords (4*v+1) < 2^bits)
    (tv : RamPairTreeBuild.arenaWords v ≤ 2^bits) (A : Addresses bits) :
    build (hi := hi) (hw := hw) u wide du ou tu A =
      build (hi := hi) (hw := hw) v wide dv ov tv A := by
  have weighted :
      RamQuotientSeed.fromNative (hi := hi) (hw := hw) u wide du ou A.weighted =
        RamQuotientSeed.fromNative (hi := hi) (hw := hw) v wide dv ov A.weighted := by
    simp only [RamQuotientSeed.fromNative, RamWeightedSlices.packedProgram_capacity (by omega : 16 < 2^bits)
      du ou dv ov A.weighted.empty A.weighted.drop A.weighted.lower A.weighted.upper]
  have ordinary :
      ordinaryTail (hi := hi) (hw := hw) u (by omega) tu A =
        ordinaryTail (hi := hi) (hw := hw) v (by omega) tv A := by
    simp only [ordinaryTail, RamPairTreeWindow.build_capacity (by omega : 16 < 2^bits) tu tv A.treePtrs]
  simp only [build, join, weighted, ordinary]

structure Located (P : Windows n workCap) (A : Addresses bits)
    (S : Sources n P.weighted.base) : Prop where
  pointers : A.weighted.addresses.Nodup
  pointersBefore : ∀ j ∈ A.weighted.addresses, j < P.weighted.base
  treeBefore : A.tree.val < S.records
  treeSeparate : A.tree.val ∉ A.weighted.addresses
  emptyBefore : A.weighted.empty.val < S.records
  argsBefore : A.args.val+3 ≤ P.weighted.base
  argsSeparate : ∀ i < 3, A.args.val + i ∉ A.weighted.addresses

theorem run_build {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F}
    (P : Windows F.size workCap) (A : Addresses bits) (S : Sources F.size P.weighted.base)
    (loc : Located P A S) (D : RamCanonicalDrops.Numbering H rank F valid)
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat) (O : Occurrence.Forest F.size) (top : Nat)
    (bounds : ∀ v : Occurrence.Site F.size, RankBound top (O.entering v).2)
    (wide : 21 < 2^bits) (word : workCap < 2^bits)
    (fitD : sliceWords F.size < 2^bits) (fitO : sliceWords (4*F.size+1) < 2^bits)
    (input : Input M) (s : State M) (regs : Registers P.weighted S top s)
    (native : NativeRows D O S s.data) (saved : Saved A F.size S.records P.ordinary.base s.data)
    (rawSeparate : ∀ j ∈ A.weighted.addresses, j < S.records ∨ S.records+3*F.size ≤ j)
    {queryCap : Nat} (queryFit : queryCap ≤ 2^bits) :
    let small : 16 < 2^bits := by omega
    let fitT : RamPairTreeBuild.arenaWords F.size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) P.ordinary.fits) word
    let localFit := Nat.lt_of_le_of_lt (RamPairTreeBuild.arena_fits D.positive) fitT
    let code := build F.size wide fitD fitO (Nat.le_of_lt fitT) A
    ∃ t work states, work ≤ 11100000*(F.size*L F.size) ∧
      run code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ t.pc+1 = code.size ∧
      PointerValues A.weighted P.weighted t.data ∧ atCell t.data A.tree.val P.ordinary.base ∧
      WeightedAt small fitD (RamDropWeightInputs.validTree valid D.positive) true F.size
        (RamDropWeightInputs.dropWeightAt D) (P.weighted.drops.view t.data) ∧
      WeightedAt small fitO (Occurrence.Weights.validTree O) true top
        (Occurrence.Weights.weight false top O) (P.weighted.lower.view t.data) ∧
      WeightedAt small fitO (Occurrence.Weights.validTree O) false top
        (Occurrence.Weights.weight true top O) (P.weighted.upper.view t.data) ∧
      RamTreeStaticBuild.Resident (RamPairTreeBuild.banks F.size D.positive)
        (RamPairTreeBuild.arena_fits D.positive) localFit (RamDropWeightInputs.validTree valid D.positive)
        (RamPairTreeBuild.parent_earlier valid D.positive) queryFit (P.ordinary.slot.view t.data) ∧
      (∀ j, j ∉ A.weighted.addresses → j ≠ A.tree.val →
        j < P.weighted.base ∨ P.weighted.base+P.words ≤ j → t.data[j]? = s.data[j]?) := by
  intro small fitT localFit code
  let n := F.size
  obtain ⟨a,wa,_,costA,ra,_,_,endA,ptrA,dropA,lowA,highA,frameA⟩ :=
    RamQuotientSeed.run_fromNative P.weighted S D rankArc flat O top bounds wide word fitD fitO
      A.weighted loc.pointers loc.pointersBefore input s regs native
  have side := P.adjacent
  have rowsBefore := S.recordsFit
  have argBefore := loc.argsBefore
  have initKeep {i : Nat} (fit : i < 3) :=
    frameA (A.args.val+i) (loc.argsSeparate i fit) (.inl (by omega))
  have savedA : Saved A n S.records P.ordinary.base a.data := by
    constructor <;> unfold atCell
    · rw [← Nat.add_zero A.args.val, initKeep (by decide : 0 < 3), Nat.add_zero]
      exact saved.count
    · rw [initKeep (by decide : 1 < 3)]
      exact saved.rows
    · rw [initKeep (by decide : 2 < 3)]
      exact saved.base
  have workFit := P.weighted.fit
  obtain ⟨b,rb,bRegs,memB⟩ := run_load small word P A input a (by omega) savedA
  have rawKeep {i : Nat} (inside : i < 3*n) : b.data[S.records+i]? = s.data[S.records+i]? := by
    rw [memB, frameA _ (fun mem => by
      rcases rawSeparate _ mem with before | after <;> omega) (.inl (by omega))]
  have rawB : RamForestProgram.DepthSeek.Records S.records F b.data := by
    refine ⟨native.records.valid, ?_, ?_, ?_, ?_⟩
    · rw [b.data_size, ← s.data_size]; exact native.records.fit
    · intro j hj
      rw [rawKeep (by omega)]
      exact native.records.parent j hj
    · intro j hj
      rw [Nat.add_assoc, rawKeep (by omega), ← Nat.add_assoc]
      exact native.records.depth j hj
    · intro j hj
      rw [Nat.add_assoc, rawKeep (by omega), ← Nat.add_assoc]
      exact native.records.jump j hj
  have emptyIn : A.weighted.empty.val ∈ A.weighted.addresses := by simp [Pointers.addresses]
  have apart : A.treePtrs.empty.val ≠ A.treePtrs.tree.val :=
    fun same => loc.treeSeparate (same ▸ emptyIn)
  obtain ⟨c,wc,_,costC,rc,_,_,pcC,zeroC,treeC,builtC,frameC⟩ :=
    RamPairTreeWindow.run_build valid D.positive P.ordinary A.treePtrs small word (by omega)
      loc.emptyBefore loc.treeBefore apart input b bRegs rawB queryFit
  let right := RamPairTreeWindow.build (hi := hi) (hw := hw) n small (Nat.le_of_lt fitT) A.treePtrs
  have rightPos : 0 < right.size :=
    Nat.zero_lt_of_lt (RamPairTreeWindow.haltFits n small (Nat.le_of_lt fitT) A.treePtrs)
  let header := load (hi := hi) (hw := hw) small A
  have endB : b.pc = header.haltPC := by
    obtain ⟨_, last, _, stop, _⟩ := run_has_steps_then_halt rb
    obtain ⟨fetch, same⟩ := halted_fetch_and_state stop
    change b = last at same
    rw [same]
    exact header.uniqueHalt _ fetch
  obtain ⟨d,_,pcD,_,memD,rd,_,_⟩ :=
    run_join_at header.haltFits header.haltAt rightPos rb endB rc
  let suffix := ordinaryTail (hi := hi) (hw := hw) n small (Nat.le_of_lt fitT) A
  have ranSuffix : run suffix input (8+wc) (Phase.initial a) = some ⟨d,8+wc⟩ := rd
  have suffixSize : 0 < suffix.size := by
    change 0 < (RamPairTreeWindow.build (hi := hi) (hw := hw) n small (Nat.le_of_lt fitT) A.treePtrs).size at rightPos
    simp only [suffix, ordinaryTail, join, Array.size_append, Array.size_set, Array.size_map]
    omega
  let first := RamQuotientSeed.fromNative (hi := hi) (hw := hw) n wide fitD fitO A.weighted
  have endBefore : first.size-1 < first.size := by change a.pc+1 = first.size at endA; omega
  have ranFirst : run first input wa (Phase.initial s) = some ⟨a,wa⟩ := ra
  have halted : first[first.size-1]? = some .halt := by
    obtain ⟨_, last, _, stop, _⟩ := run_has_steps_then_halt ranFirst
    obtain ⟨fetch, same⟩ := halted_fetch_and_state stop
    change a = last at same
    have pc : last.pc = first.size-1 := by rw [← same]; change a.pc+1 = first.size at endA; omega
    rwa [pc] at fetch
  obtain ⟨t,states,pcT,_,memT,ran,trace,peak⟩ :=
    run_join_at endBefore halted suffixSize ranFirst (by change a.pc+1 = first.size at endA; omega) ranSuffix
  have cKeep {j : Nat} (h0 : j ≠ A.weighted.empty.val) (ht : j ≠ A.tree.val)
      (bound : j < P.ordinary.base ∨ P.ordinary.base+RamPairTreeBuild.arenaWords n ≤ j) :
      c.data[j]? = a.data[j]? := (frameC j h0 ht bound).trans (congrArg (fun xs => xs[j]?) memB)
  have pKeep (addr : Word bits) (member : addr.val ∈ A.weighted.addresses)
      (nonzero : addr.val ≠ A.weighted.empty.val) :
      t.data[addr.val]? = a.data[addr.val]? := by
    have before := loc.pointersBefore addr.val member
    rw [memT,memD,cKeep nonzero (fun eq => loc.treeSeparate (eq ▸ member)) (.inl (by omega))]
  have rest := loc.pointers
  simp only [Pointers.addresses,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    List.nodup_nil] at rest
  have stored : PointerValues A.weighted P.weighted t.data := by
    constructor
    · rw [memT,memD]; exact zeroC
    · unfold atCell
      rw [pKeep _ (by simp [Pointers.addresses]) (fun eq => rest.1 (.inl eq.symm))]
      exact ptrA.drop
    · unfold atCell
      rw [pKeep _ (by simp [Pointers.addresses]) (fun eq => rest.1 (.inr (.inl eq.symm)))]
      exact ptrA.lower
    · unfold atCell
      rw [pKeep A.weighted.upper (by simp [Pointers.addresses]) (fun eq => rest.1 (.inr (.inr (.inl eq.symm))))]
      exact ptrA.upper
  have slotKeep (V : RamWeightedSlices.Slot workCap)
      (before : P.weighted.base ≤ V.base) (endV : V.base+V.words ≤ P.ordinary.base) :
      V.view t.data = V.view a.data := by
    have low := loc.pointersBefore A.weighted.empty.val emptyIn
    have ht := loc.treeBefore
    apply V.viewFrame t.data_size a.data_size
    intro j inside
    rw [memT,memD,cKeep (by omega) (by omega) (.inl (by omega))]
  have hD : P.weighted.drops.base = P.weighted.base := rfl
  have hL := P.weighted.dropLower
  have hU := P.weighted.lowerUpper
  have endU : P.weighted.upper.base+P.weighted.upper.words = P.ordinary.base :=
    P.weighted.upperEnd.trans side
  have dropKeep := slotKeep P.weighted.drops (by omega) (by omega)
  have lowKeep := slotKeep P.weighted.lower (by omega) (by omega)
  have highKeep := slotKeep P.weighted.upper (by omega) (by omega)
  have bound : wa ≤ 11000000*(n*L n) := by
    simpa only [Nat.mul_assoc] using Nat.le_trans costA (RamQuotientSeed.nativeWork_le n D.positive)
  have one : 1 ≤ n*L n :=
    Nat.le_trans D.positive
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (OracleContract.one_le_L n))
  have charged : wa+(8+wc) ≤ 11100000*(n*L n) := by
    change wc ≤ 87000*(n*L n) at costC
    omega
  refine ⟨t,wa+(8+wc),states,charged,ran,trace,peak,?_,stored,?_,?_,?_,?_,?_,?_⟩
  · have rightSize : right.size = c.pc+1 := by
      rw [pcC]
      exact RamPairTreeWindow.codeSize _ _ _ _
    have suffixWords : suffix.size = header.code.size+right.size := by
      simp only [suffix, ordinaryTail, join, Array.size_append, Array.size_set, Array.size_map]
      rfl
    have codeWords : code.size = first.size+suffix.size := by
      simp only [code, build, join, Array.size_append, Array.size_set, Array.size_map]
      rfl
    rw [pcT,pcD,codeWords,suffixWords,rightSize]
    omega
  · rw [memT,memD]; exact treeC
  · rwa [dropKeep]
  · rwa [lowKeep]
  · rwa [highKeep]
  · rwa [memT,memD]
  · intro j noPtr noTree outside
    have endOrdinary : P.ordinary.base+RamPairTreeBuild.arenaWords n = P.weighted.base+P.words := by
      change P.ordinary.base+RamPairTreeBuild.arenaWords n =
        P.weighted.base+(totalWords n+RamPairTreeBuild.arenaWords n)
      rw [← Nat.add_assoc, side]
    have safe : j < P.ordinary.base ∨ P.ordinary.base+RamPairTreeBuild.arenaWords n ≤ j := by
      rw [endOrdinary]
      rcases outside with before | after
      · exact .inl (by omega)
      · exact .inr after
    have beforeOrAfter : j < P.weighted.base ∨ P.weighted.base+totalWords n ≤ j := by
      rcases outside with before | after
      · exact .inl before
      · right
        change P.weighted.base+(totalWords n+RamPairTreeBuild.arenaWords n) ≤ j at after
        omega
    have notEmpty : j ≠ A.weighted.empty.val := by
      intro eq
      exact noPtr (eq.symm ▸ emptyIn)
    rw [memT,memD,cKeep notEmpty noTree safe,frameA j noPtr beforeOrAfter]

end PaperB.StaticLookup.RamQuotientWindows
