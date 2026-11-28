module

public import PaperB.RamWeightedDirectory
public import PaperB.RamQuotientWindows

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamQuotientDirectory

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout Slot sliceWords)
open RamWeightedWindow (CallDirectory)
open RamWeightedDirectory (Offsets)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval)
open RamQuotientSeed (image opsPhase run_ops)
open RamQuotientWindows (Windows Addresses)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- The constructor's count and window pointers already reside in
the enclosing header. These two cells locate the query directories. -/
structure Pointers (bits : Nat) where
  drop : Word bits
  occurrence : Word bits

private def setupOps (wide : 28 < 2^bits) (count source dest : Word bits) (occurrence : Bool) : List (Op bits) :=
  [.constant 14 count, .read 0 14, .constant 14 source, .read 10 14,
    .constant 14 dest, .read 9 14] ++
  (if occurrence then
    [.add 0 0 0, .add 0 0 0, .constant 1 ⟨1, Nat.lt_trans (by decide : 1 < 28) wide⟩, .add 0 0 1]
   else [])

private def setup (wide : 28 < 2^bits) (count source dest : Word bits) (occurrence : Bool) : Phase M :=
  opsPhase (setupOps wide count source dest occurrence)

set_option linter.unusedSimpArgs false in
private theorem run_setup (wide : 28 < 2^bits)
    (input : Input M) (s : State M) (count source dest : Word bits) (occurrence : Bool)
    {base dir : Nat} (fits : count.val < workCap ∧ source.val < workCap ∧ dest.val < workCap)
    (size : atCell s.data count.val n) (ptr : atCell s.data source.val base) (atDir : atCell s.data dest.val dir)
    (nFit : 4*n+1 < 2^bits) :
    ∃ t, run (setup wide count source dest occurrence).code input (if occurrence then 11 else 7)
      (Phase.initial s) = some ⟨t,if occurrence then 11 else 7⟩ ∧
      (image t).reg 0 = (if occurrence then 4*n+1 else n) ∧
      (image t).reg 10 = base ∧ (image t).reg 9 = dir ∧ t.data = s.data := by
  have sizeI : (image s).cell count.val = some n := size
  have ptrI : (image s).cell source.val = some base := ptr
  have dirI : (image s).cell dest.val = some dir := atDir
  have safe : Fits workCap (setupOps wide count source dest occurrence) (image s) := by
    cases occurrence <;>
      simp [setupOps,Fits,Op.fits,Op.eval,Image.setReg,sizeI,ptrI,dirI,fits] <;> omega
  obtain ⟨t,ran,eq⟩ := run_ops input s _ safe
  have runTime : (setupOps wide count source dest occurrence).length + 1 =
      (if occurrence then 11 else 7) := by cases occurrence <;> rfl
  refine ⟨t,?_,?_,?_,?_,RamDecodeDrops.memory_eq eq (fun _ => by cases occurrence <;> rfl)⟩
  · rwa [runTime] at ran
  all_goals
    rw [eq]
    cases occurrence <;>
      simp [setupOps,eval,Op.eval,Image.setReg,sizeI,ptrI,dirI] <;> omega

private def pass (wide : 28 < 2^bits) (count source dest : Word bits) (occurrence : Bool) : Phase M :=
  (setup wide count source dest occurrence).link (RamWeightedDirectory.publish wide)

def publish (wide : 28 < 2^bits) (A : Addresses bits) (D : Pointers bits) : Phase M :=
  (pass wide A.args A.weighted.drop D.drop false).link
    (pass wide A.args A.weighted.lower D.occurrence true)

structure Located (P : Windows n workCap) (A : Addresses bits) (D : Pointers bits)
    (dropDir occDir : Nat) : Prop where
  dropBefore : dropDir+9 ≤ occDir
  dirLower : occDir+9 ≤ P.weighted.base
  countFit : A.args.val < workCap
  dropWindow : A.weighted.drop.val < workCap
  lowerWindow : A.weighted.lower.val < workCap
  dropTarget : D.drop.val < workCap
  occurrenceTarget : D.occurrence.val < workCap
  countKeep : A.args.val < dropDir ∨ dropDir+9 ≤ A.args.val
  lowerKeep : A.weighted.lower.val < dropDir ∨ dropDir+9 ≤ A.weighted.lower.val
  occurrenceKeep : D.occurrence.val < dropDir ∨ dropDir+9 ≤ D.occurrence.val

/-- Publish both weighted call directories using the offsets from the
constructed windows. The occurrence extrema share the same layout. -/
theorem run_publish (P : Windows n workCap) (A : Addresses bits) (D : Pointers bits)
    (positive : 0 < n) (wide : 28 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) {dropDir occDir : Nat}
    (loc : Located P A D dropDir occDir)
    (size : atCell s.data A.args.val n)
    (windows : RamQuotientSeed.PointerValues A.weighted P.weighted s.data)
    (dropAt : atCell s.data D.drop.val dropDir) (occAt : atCell s.data D.occurrence.val occDir)
    (drop : Offsets n P.weighted.drops.base s.data)
    (occ : Offsets (4*n+1) P.weighted.lower.base s.data) :
    ∃ t states, run (publish wide A D).code input 126 (Phase.initial s) = some ⟨t,126⟩ ∧
      SuccessfulTrace (publish wide A D).code input (Phase.initial s) states ⟨t,126⟩ ∧
      tracePeakWords input states = footprint M ∧
      CallDirectory n dropDir t.data ∧ CallDirectory (4*n+1) occDir t.data ∧
      (∀ j, (j < dropDir ∨ dropDir+9 ≤ j) → (j < occDir ∨ occDir+9 ≤ j) → t.data[j]? = s.data[j]?) := by
  have fit := P.weighted.fit
  have lowerFit := P.weighted.lower.fits
  have nFit : 4*n+1 < 2^bits := by
    change P.weighted.lower.base+sliceWords (4*n+1) ≤ workCap at lowerFit
    unfold sliceWords at lowerFit
    omega
  have firstRoom : dropDir+9 ≤ workCap := by have := loc.dropBefore; have := loc.dirLower; omega
  have secondRoom : occDir+9 ≤ workCap := by have := loc.dirLower; omega
  obtain ⟨a,ra,countA,sourceA,outA,memA⟩ := run_setup wide input s A.args A.weighted.drop D.drop
    false ⟨loc.countFit,loc.dropWindow,loc.dropTarget⟩ size windows.drop dropAt nFit
  obtain ⟨b,_,rb,_,_,dropB,frameB⟩ := RamWeightedDirectory.run_publish_fromWindow positive wide
    P.weighted.drops rfl word input a firstRoom countA sourceA outA (memA.symm ▸ drop)
  let readPhase := RamWeightedDirectory.publish (hi := hi) (hw := hw) wide
  obtain ⟨b',_,_,memFirst,runFirst,_,_⟩ :=
    run_linked_pair (setup wide A.args A.weighted.drop D.drop false) readPhase.code
      (Nat.zero_lt_of_lt readPhase.haltFits) ra rb
  have keepFirst {j : Nat} (h : j < dropDir ∨ dropDir+9 ≤ j) : b'.data[j]? = s.data[j]? := by
    rw [memFirst,frameB j h,memA]
  have countB : atCell b'.data A.args.val n := by
    unfold atCell
    rw [keepFirst loc.countKeep]
    exact size
  have baseB : atCell b'.data A.weighted.lower.val P.weighted.lower.base := by
    unfold atCell
    rw [keepFirst loc.lowerKeep]
    exact windows.lower
  have dirB : atCell b'.data D.occurrence.val occDir := by
    unfold atCell
    rw [keepFirst loc.occurrenceKeep]
    exact occAt
  have enough : dropDir+9 ≤ P.weighted.lower.base := by
    have d := loc.dropBefore
    have o := loc.dirLower
    have lo : P.weighted.lower.base = P.weighted.base+sliceWords n := rfl
    omega
  have offB : Offsets (4*n+1) P.weighted.lower.base b'.data := by
    constructor <;> unfold atCell
    · rw [keepFirst (.inr (by omega))]
      exact occ.macroBase
    · rw [keepFirst (.inr (by omega))]
      exact occ.minimum
  obtain ⟨c,rc,countC,sourceC,outC,memC⟩ := run_setup wide input b' A.args A.weighted.lower D.occurrence
    true ⟨loc.countFit,loc.lowerWindow,loc.occurrenceTarget⟩ countB baseB dirB nFit
  obtain ⟨d,_,rd,_,_,occD,frameD⟩ := RamWeightedDirectory.run_publish_fromWindow (by omega) wide
    P.weighted.lower rfl word input c secondRoom countC sourceC outC (memC.symm ▸ offB)
  obtain ⟨d',_,_,memSecond,runSecond,_,_⟩ :=
    run_linked_pair (setup wide A.args A.weighted.lower D.occurrence true) readPhase.code
      (Nat.zero_lt_of_lt readPhase.haltFits) rc rd
  let suffix := pass (hi := hi) (hw := hw) wide A.args A.weighted.lower D.occurrence true
  obtain ⟨t,states,_,mem,ran,trace,peak⟩ :=
    run_linked_pair (pass wide A.args A.weighted.drop D.drop false) suffix.code
      (Nat.zero_lt_of_lt suffix.haltFits) runFirst runSecond
  refine ⟨t,states,ran,trace,peak,?_,?_,?_⟩
  · intro i
    have before := loc.dropBefore
    have index := i.isLt
    unfold atCell
    rw [mem,memSecond,frameD _ (.inl (by omega)),memC,memFirst]
    exact dropB i
  · rwa [mem,memSecond]
  · intro j f g
    rw [mem,memSecond,frameD j g,memC,keepFirst f]


open LabelledQuotient
open RamWeightedSlices (WeightedAt)
open RamQuotientSeed (Sources PointerValues Registers NativeRows)
open ExitMap.Retention (RankBound)
open OracleContract (L)

/-- Append both query directories at the verified return address of
the four-window constructor. -/
def build (n : Nat) (wide : 28 < 2^bits) (fitD : sliceWords n < 2^bits)
    (fitO : sliceWords (4*n+1) < 2^bits) (fitT : RamPairTreeBuild.arenaWords n ≤ 2^bits)
    (A : Addresses bits) (D : Pointers bits) : Program M :=
  let first := RamQuotientWindows.build (hi := hi) (hw := hw) n (by omega) fitD fitO fitT A
  let suffix := publish (hi := hi) (hw := hw) wide A D
  join first suffix.code (first.size-1) (by
    have positive : 0 < first.size := by
      simp only [first, RamQuotientWindows.build, RamQuotientSeed.fromNative, join,
        Array.size_append, Array.size_set, Array.size_map]
      have fit := (RamQuotientSeed.prepare (hi := hi) (hw := hw) (by omega : 21 < 2^bits) A.weighted).haltFits
      omega
    omega)

structure Header (P : Windows n workCap) (A : Addresses bits) (D : Pointers bits)
    (dropDir occDir : Nat) (data : Array (Word bits)) : Prop where
  drop : atCell data D.drop.val dropDir
  occurrence : atCell data D.occurrence.val occDir
  sources : ∀ j ∈ [A.args.val,D.drop.val,D.occurrence.val],
    j ∉ A.weighted.addresses ∧ j ≠ A.tree.val ∧ j < P.weighted.base
  pointers : ∀ j ∈ (A.weighted.addresses++[A.tree.val]),
    (j < dropDir ∨ dropDir+9 ≤ j) ∧ (j < occDir ∨ occDir+9 ≤ j)

theorem run_build {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F}
    (P : Windows F.size workCap) (A : Addresses bits) (D : Pointers bits)
    (S : Sources F.size P.weighted.base) (loc : RamQuotientWindows.Located P A S)
    (N : RamCanonicalDrops.Numbering H rank F valid)
    (rankArc : ∀ x y : Fin H.vertexCount, H.HasQuotientArc x y → rank x < rank y)
    (flat : H.IsFlat) (O : Occurrence.Forest F.size) (top : Nat)
    (bounds : ∀ v : Occurrence.Site F.size, RankBound top (O.entering v).2)
    (wide : 28 < 2^bits) (word : workCap < 2^bits)
    (fitD : sliceWords F.size < 2^bits) (fitO : sliceWords (4*F.size+1) < 2^bits)
    (input : Input M) (s : State M) (regs : Registers P.weighted S top s)
    (native : NativeRows N O S s.data) (saved : RamQuotientWindows.Saved A F.size S.records P.ordinary.base s.data)
    (rawSeparate : ∀ j ∈ A.weighted.addresses, j < S.records ∨ S.records+3*F.size ≤ j)
    {dropDir occDir queryCap : Nat} (dirLoc : Located P A D dropDir occDir)
    (header : Header P A D dropDir occDir s.data) (queryFit : queryCap ≤ 2^bits) :
    let small : 16 < 2^bits := by omega
    let fitT : RamPairTreeBuild.arenaWords F.size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) P.ordinary.fits) word
    let localFit := Nat.lt_of_le_of_lt (RamPairTreeBuild.arena_fits N.positive) fitT
    let code := build F.size wide fitD fitO (Nat.le_of_lt fitT) A D
    ∃ t work states, work ≤ 11100200*(F.size*L F.size) ∧
      run code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧
      PointerValues A.weighted P.weighted t.data ∧ atCell t.data A.tree.val P.ordinary.base ∧
      CallDirectory F.size dropDir t.data ∧ CallDirectory (4*F.size+1) occDir t.data ∧
      WeightedAt small fitD (RamDropWeightInputs.validTree valid N.positive) true F.size
        (RamDropWeightInputs.dropWeightAt N) (P.weighted.drops.view t.data) ∧
      WeightedAt small fitO (Occurrence.Weights.validTree O) true top
        (Occurrence.Weights.weight false top O) (P.weighted.lower.view t.data) ∧
      WeightedAt small fitO (Occurrence.Weights.validTree O) false top
        (Occurrence.Weights.weight true top O) (P.weighted.upper.view t.data) ∧
      RamTreeStaticBuild.Resident (RamPairTreeBuild.banks F.size N.positive)
        (RamPairTreeBuild.arena_fits N.positive) localFit (RamDropWeightInputs.validTree valid N.positive)
        (RamPairTreeBuild.parent_earlier valid N.positive) queryFit (P.ordinary.slot.view t.data) ∧
      (∀ j, j ∉ A.weighted.addresses → j ≠ A.tree.val →
        (j < P.weighted.base ∨ P.weighted.base+P.words ≤ j) →
        (j < dropDir ∨ dropDir+9 ≤ j) → (j < occDir ∨ occDir+9 ≤ j) → t.data[j]? = s.data[j]?) := by
  intro small fitT localFit code
  let n := F.size
  let moderate : 21 < 2^bits := by omega
  obtain ⟨a,wa,_,costA,ra,_,_,endA,ptrA,treeA,dropA,lowA,highA,ordA,frameA⟩ :=
    RamQuotientWindows.run_build P A S loc N rankArc flat O top bounds moderate word fitD fitO
      input s regs native saved rawSeparate queryFit
  have getHead {j : Nat} (mem : j ∈ [A.args.val,D.drop.val,D.occurrence.val]) :
      a.data[j]? = s.data[j]? := by
    obtain ⟨wp,tp,lo⟩ := header.sources j mem
    exact frameA j wp tp (.inl lo)
  have sizeA : atCell a.data A.args.val n := by
    unfold atCell
    rw [getHead (by simp)]
    exact saved.count
  have destD : atCell a.data D.drop.val dropDir := by
    unfold atCell
    rw [getHead (by simp)]
    exact header.drop
  have destO : atCell a.data D.occurrence.val occDir := by
    unfold atCell
    rw [getHead (by simp)]
    exact header.occurrence
  have dropOffsets := RamWeightedDirectory.offsets_of_weighted N.positive P.weighted.drops rfl a.data_size dropA
  have lowOffsets := RamWeightedDirectory.offsets_of_weighted (by omega : 0 < 4*n+1)
    P.weighted.lower rfl a.data_size lowA
  obtain ⟨b,_,rb,_,_,dirD,dirO,frameB⟩ :=
    run_publish P A D N.positive wide word input a dirLoc sizeA ptrA destD destO dropOffsets lowOffsets
  let first := RamQuotientWindows.build (hi := hi) (hw := hw) n moderate fitD fitO (Nat.le_of_lt fitT) A
  have endFits : first.size-1 < first.size := by change a.pc+1 = first.size at endA; omega
  have endPC : a.pc = first.size-1 := by change a.pc+1 = first.size at endA; omega
  have runA : run first input wa (Phase.initial s) = some ⟨a,wa⟩ := ra
  have halted : first[first.size-1]? = some .halt := by
    obtain ⟨_, last, _, stop, _⟩ := run_has_steps_then_halt runA
    obtain ⟨fetch, same⟩ := halted_fetch_and_state stop
    change a = last at same
    rwa [← same,endPC] at fetch
  let suffix := publish (hi := hi) (hw := hw) wide A D
  obtain ⟨t,states,_,_,mem,ran,trace,peak⟩ :=
    run_join_at endFits halted (Nat.zero_lt_of_lt suffix.haltFits) runA endPC rb
  have keep (j : Nat) (f : j < dropDir ∨ dropDir+9 ≤ j) (g : j < occDir ∨ occDir+9 ≤ j) :
      t.data[j]? = a.data[j]? := by rw [mem,frameB j f g]
  have ptrKeep (j : Nat) (member : j ∈ A.weighted.addresses++[A.tree.val]) :
      t.data[j]? = a.data[j]? := by
    have h := header.pointers j member
    exact keep j h.1 h.2
  have stored : PointerValues A.weighted P.weighted t.data := by
    constructor <;> unfold atCell <;> rw [ptrKeep _ (by simp [RamQuotientSeed.Pointers.addresses])]
    · exact ptrA.empty
    · exact ptrA.drop
    · exact ptrA.lower
    · exact ptrA.upper
  have view (V : Slot workCap) (atWindow : P.weighted.base ≤ V.base) :
      V.view t.data = V.view a.data := by
    apply V.viewFrame t.data_size a.data_size
    intro j _
    exact keep _ (.inr (by have := dirLoc.dropBefore; have := dirLoc.dirLower; omega))
      (.inr (by have := dirLoc.dirLower; omega))
  have dropBase : P.weighted.base ≤ P.weighted.drops.base := Nat.le_refl _
  have lowBase : P.weighted.base ≤ P.weighted.lower.base := Nat.le_add_right _ _
  have highBase : P.weighted.base ≤ P.weighted.upper.base :=
    Nat.le_trans lowBase (Nat.le_add_right _ _)
  have ordBase : P.weighted.base ≤ P.ordinary.slot.base := by
    change P.weighted.base ≤ P.ordinary.base
    rw [← P.adjacent]
    exact Nat.le_add_right _ _
  have step : 1 ≤ n*L n := Nat.le_trans N.positive
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (OracleContract.one_le_L n))
  have work : wa+126 ≤ 11100200*(n*L n) := by
    change wa ≤ 11100000*(n*L n) at costA
    omega
  refine ⟨t,wa+126,states,work,ran,trace,peak,stored,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold atCell
    rw [ptrKeep _ (by simp)]
    exact treeA
  · rwa [mem]
  · rwa [mem]
  · rwa [view _ dropBase]
  · rwa [view _ lowBase]
  · rwa [view _ highBase]
  · rwa [view _ ordBase]
  · intro j d b w f g
    rw [keep j f g,frameA j d b w]

end PaperB.StaticLookup.RamQuotientDirectory
