module

public import PaperB.RamWeightedCall
public import PaperB.RamDecodeDrops

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace PaperB.StaticLookup.RamWeightedDirectory

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout Slot sliceWords WeightedAt arena recordRoom)
open RamWeightedWindow (treeSource treePlacement callFields CallDirectory)
open RamStaticTreeBanks (placement tourWords)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval)
open RamQuotientSeed (image opsPhase run_ops)
open Reconstruction.UnionForest (nodeCount)
open Reconstruction.UnionForest.RamMerge (Banks)
open Reconstruction.UnionForest.RamMerge.TreeRecords (recordBanks)
open RamTreeSourceDirectory (source directoryBase)
open RamTreeLayoutInit (AddressWords addressValues directoryWords)
open LabelledQuotient (ValidDepthTree)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private theorem affine {n : Nat} (pos : 0 < n) :
    (treeSource n).first = 53*n+9 ∧ (treeSource n).visits = 55*n+8 ∧
    (arena n).columns.labels = 41*n+14 ∧ (arena n).weights.base = 32*n+17 ∧
    (treePlacement n).tourDepth = 59*n+28 ∧ tourWords (nodeCount n) = 4*n-3 := by
  simp only [treePlacement, treeSource, source, directoryBase, RamTreeTraversal.entryBase,
    RamTreeTraversal.visitBase, RamTreeTraversal.firstBase, RamTreeRecords.Banks.limit,
    RamTreeRecords.Banks.rank, RamTreeRecords.Banks.depth, recordBanks, Banks.limit, Banks.labels,
    Banks.links, Banks.tops, Banks.mass, arena, Reconstruction.UnionForest.RamMerge.Build.Arena.packed,
    placement, tourWords, nodeCount, directoryWords, RamForestProgram.RawBuild.rawWorkCap]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega

/-- The only non-affine directory offsets are already present in
the immutable address records produced by the static constructor. -/
structure Offsets (n base : Nat) (data : Array (Word bits)) : Prop where
  macroBase : atCell data (base+(59*n+14)) (treePlacement n).macroBase
  minimum : atCell data (base+(59*n+15)) (treePlacement n).minTable

theorem offsets_at {n : Nat} (pos : 0 < n) (S : Slot workCap)
    (words : S.words = sliceWords n) {data : Array (Word bits)} (size : data.size = workCap)
    (retained : AddressWords (nodeCount n) (directoryBase (recordBanks (arena n) (recordRoom n)))
      (S.view data)) : Offsets n S.base data := by
  let R := recordBanks (arena n) (recordRoom n)
  let src := directoryBase R
  have coord : src+directoryWords = 59*n+28 := (affine pos).2.2.2.2.1
  have a2 : src+2 = 59*n+14 := by unfold directoryWords at coord; omega
  have a3 : src+3 = 59*n+15 := by unfold directoryWords at coord; omega
  constructor
  · have cell := retained ⟨2,by decide⟩
    change atCell (S.view data) (src+2) (treePlacement n).macroBase at cell
    rw [a2] at cell
    unfold atCell at cell
    rwa [S.viewRead size (by rw [words]; unfold sliceWords; omega)] at cell
  · have cell := retained ⟨3,by decide⟩
    change atCell (S.view data) (src+3) (treePlacement n).minTable at cell
    rw [a3] at cell
    unfold atCell at cell
    rwa [S.viewRead size (by rw [words]; unfold sliceWords; omega)] at cell

theorem offsets_of_weighted {n : Nat} (pos : 0 < n) (S : Slot workCap)
    (words : S.words = sliceWords n) {data : Array (Word bits)} (size : data.size = workCap)
    {wide : 16 < 2^bits} {fit : sliceWords n < 2^bits}
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    {T : ValidDepthTree root parent depth} {reverse : Bool} {top : Nat} {weight : Fin n → Nat}
    (index : WeightedAt wide fit T reverse top weight (S.view data)) : Offsets n S.base data := by
  obtain ⟨⟨_, _, _, directory, _⟩, _⟩ := index
  exact offsets_at pos S words size directory

private def imm (wide : 28 < 2^bits) (x : Nat) (fit : x ≤ 28) : Word bits :=
  ⟨x,Nat.lt_of_le_of_lt fit wide⟩

private def scaleOps (wide : 28 < 2^bits) : List (Op bits) :=
  [.constant 1 (imm wide 1 (by decide)), .add 2 0 0, .add 3 2 2, .add 4 3 3, .add 5 4 4, .add 6 5 5,
    .add 11 6 5, .add 11 11 3, .add 11 11 0]

private def addressOps (wide : 28 < 2^bits) : List (Op bits) :=
  [.constant 7 (imm wide 9 (by decide)), .add 12 11 7,
    .constant 7 (imm wide 8 (by decide)), .add 13 11 2, .add 13 13 7,
    .constant 7 (imm wide 28 (by decide)), .add 14 11 3, .add 14 14 2, .add 14 14 7]

private def valueOps (wide : 28 < 2^bits) : List (Op bits) :=
  [.add 5 14 3, .constant 7 (imm wide 3 (by decide)), .subtract 5 5 7,
    .add 8 6 4, .add 8 8 0, .constant 7 (imm wide 14 (by decide)), .add 8 8 7,
    .add 11 14 10, .subtract 11 11 7,
    .constant 7 (imm wide 17 (by decide)), .add 6 6 7]

private def affineOps (wide : 28 < 2^bits) : List (Op bits) :=
  scaleOps wide ++ (addressOps wide ++ valueOps wide)

private def readOps (wide : 28 < 2^bits) : List (Op bits) :=
  [.read 4 11, .constant 7 (imm wide 7 (by decide)), .subtract 4 4 7,
    .add 11 11 1, .read 3 11]

private def publishOps : List (Op bits) :=
  [.store 9 0, .add 9 9 1, .store 9 12, .add 9 9 1, .store 9 13, .add 9 9 1,
    .store 9 8, .add 9 9 1, .store 9 6, .add 9 9 1, .store 9 5, .add 9 9 1,
    .store 9 3, .add 9 9 1, .store 9 4, .add 9 9 1, .store 9 14]

def publish (wide : 28 < 2^bits) : Phase M :=
  (opsPhase (affineOps wide)).link ((opsPhase (readOps wide)).link (opsPhase publishOps))

private theorem fits_append (ps qs : List (Op bits)) (I : Image) :
    Fits workCap (ps++qs) I ↔ Fits workCap ps I ∧ Fits workCap qs (eval ps I) := by
  induction ps generalizing I with
  | nil => simp [Fits,eval]
  | cons p ps ih =>
    change p.fits workCap I ∧ Fits workCap (ps++qs) (p.eval I) ↔
      (p.fits workCap I ∧ Fits workCap ps (p.eval I)) ∧ Fits workCap qs (eval ps (p.eval I))
    rw [ih,and_assoc]

private theorem eval_append (ps qs : List (Op bits)) (I : Image) :
    eval (ps++qs) I = eval qs (eval ps I) := List.foldl_append

private theorem scale_spec {n : Nat} (I : Image) (wide : 28 < 2^bits)
    (size : I.reg 0 = n) (word : 53*n < 2^bits) :
    let A := eval (scaleOps wide) I
    Fits workCap (scaleOps wide) I ∧
    A.reg 0 = n ∧ A.reg 1 = 1 ∧ A.reg 2 = 2*n ∧ A.reg 3 = 4*n ∧ A.reg 4 = 8*n ∧
    A.reg 6 = 32*n ∧ A.reg 10 = I.reg 10 ∧ A.reg 11 = 53*n := by
  simp [scaleOps,Fits,Op.fits,eval,Op.eval,Image.setReg,imm,size]
  omega

private theorem address_spec {n : Nat} (I : Image) (wide : 28 < 2^bits)
    (r2 : I.reg 2 = 2*n) (r3 : I.reg 3 = 4*n) (r11 : I.reg 11 = 53*n)
    (word : 59*n+28 < 2^bits) :
    let A := eval (addressOps wide) I
    Fits workCap (addressOps wide) I ∧
    A.reg 12 = 53*n+9 ∧ A.reg 13 = 55*n+8 ∧ A.reg 14 = 59*n+28 := by
  simp [addressOps,Fits,Op.fits,eval,Op.eval,Image.setReg,imm,r2,r3,r11]
  omega

private theorem value_spec {n base : Nat} (I : Image) (wide : 28 < 2^bits)
    (r0 : I.reg 0 = n) (r3 : I.reg 3 = 4*n) (r4 : I.reg 4 = 8*n) (r6 : I.reg 6 = 32*n)
    (r10 : I.reg 10 = base) (r14 : I.reg 14 = 59*n+28)
    (pos : 0 < n) (word : base+sliceWords n < 2^bits) :
    let A := eval (valueOps wide) I
    Fits workCap (valueOps wide) I ∧
    A.reg 11 = base+(59*n+14) ∧ A.reg 5 = 59*n+28+(4*n-3) ∧ A.reg 8 = 41*n+14 ∧ A.reg 6 = 32*n+17 := by
  simp [valueOps,Fits,Op.fits,eval,Op.eval,Image.setReg,imm,r0,r3,r4,r6,r10,r14]
  unfold sliceWords at word
  omega

private theorem stage {n base : Nat} (pos : 0 < n) (I : Image) (wide : 28 < 2^bits)
    (nAt : I.reg 0 = n) (baseAt : I.reg 10 = base) (word : base+sliceWords n < 2^bits) :
    let B := eval (affineOps wide) I
    Fits workCap (affineOps wide) I ∧
    B.reg 1 = 1 ∧ B.reg 11 = base+(59*n+14) ∧ B.reg 12 = 53*n+9 ∧ B.reg 13 = 55*n+8 ∧
    B.reg 14 = 59*n+28 ∧ B.reg 5 = 59*n+28+(4*n-3) ∧ B.reg 8 = 41*n+14 ∧ B.reg 6 = 32*n+17 := by
  have capacity : base+(1600*n+900) < 2^bits := word
  let A := eval (scaleOps wide) I
  let C := eval (addressOps wide) A
  obtain ⟨fs,a0,a1,a2,a3,a4,a6,a10,a11⟩ := scale_spec (workCap := workCap) I wide nAt (by omega)
  change Fits workCap (scaleOps wide) I at fs
  have keepAddress (r : Fin 15) (q7 : r ≠ 7) (q12 : r ≠ 12) (q13 : r ≠ 13) (q14 : r ≠ 14) :
      C.reg r = A.reg r := by
    apply RamLayoutStraight.eval_reg_eq
    simp [addressOps,Op.destination,q7,q12,q13,q14]
  obtain ⟨fa,c12,c13,c14⟩ := address_spec (workCap := workCap) A wide a2 a3 a11 (by omega)
  have c0 := (keepAddress 0 (by decide) (by decide) (by decide) (by decide)).trans a0
  have c3 := (keepAddress 3 (by decide) (by decide) (by decide) (by decide)).trans a3
  have c4 := (keepAddress 4 (by decide) (by decide) (by decide) (by decide)).trans a4
  have c6 := (keepAddress 6 (by decide) (by decide) (by decide) (by decide)).trans a6
  have c10 := (keepAddress 10 (by decide) (by decide) (by decide) (by decide)).trans (a10.trans baseAt)
  obtain ⟨fv, v11,v5,v8,v6⟩ := value_spec (workCap := workCap) C wide c0 c3 c4 c6 c10 c14 pos word
  have keepValue (r : Fin 15) (q5 : r ≠ 5) (q6 : r ≠ 6) (q7 : r ≠ 7) (q8 : r ≠ 8) (q11 : r ≠ 11) :
      (eval (valueOps wide) C).reg r = C.reg r := by
    apply RamLayoutStraight.eval_reg_eq
    simp [valueOps,Op.destination,q5,q6,q7,q8,q11]
  dsimp only
  unfold affineOps
  rw [fits_append, fits_append, eval_append, eval_append]
  refine ⟨⟨fs,fa,fv⟩,?_,v11,?_,?_,?_,v5,v8,v6⟩
  · rw [keepValue 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      keepAddress 1 (by decide) (by decide) (by decide) (by decide)]
    exact a1
  · exact (keepValue 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans c12
  · exact (keepValue 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans c13
  · exact (keepValue 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans c14

private theorem readMetadata {n base : Nat} (wide : 28 < 2^bits) (I : Image)
    (r1 : I.reg 1 = 1) (r11 : I.reg 11 = base+(59*n+14))
    (room : base+sliceWords n ≤ workCap) (word : workCap < 2^bits) (pos : 0 < n)
    (lo : I.cell (base+(59*n+14)) = some (treePlacement n).macroBase)
    (hi : I.cell (base+(59*n+15)) = some (treePlacement n).minTable) :
    Fits workCap (readOps wide) I ∧
      (eval (readOps wide) I).reg 4 = (treePlacement n).blockDesc+
        4*blockCount (tourWords (nodeCount n)) (blockWidth (tourWords (nodeCount n))) ∧
      (eval (readOps wide) I).reg 3 = (treePlacement n).minTable := by
  have next : base+(59*n+14)+1 = base+(59*n+15) := by omega
  have sub :
      (treePlacement n).macroBase - 7 = (treePlacement n).blockDesc+
        4*blockCount (tourWords (nodeCount n)) (blockWidth (tourWords (nodeCount n))) := by
    simp only [treePlacement, placement]
    omega
  have enough : 7 ≤ (treePlacement n).macroBase := by
    simp only [treePlacement, placement]
    omega
  simp [readOps,Fits,Op.fits,Op.eval,eval,Image.setReg,imm,r1,r11,lo,hi,next,sub,enough]
  unfold sliceWords at room
  omega

private def registers : Fin 9 → Fin 15 :=
  fun i => #[0,12,13,8,6,5,3,4,14][i.val]'i.isLt

set_option linter.unusedSimpArgs false in
private theorem run_publish (input : Input M) (s : State M) {n dir : Nat}
    (room : dir+9 ≤ workCap) (word : workCap < 2^bits)
    (pointer : (image s).reg 9 = dir) (one : (image s).reg 1 = 1)
    (fields : ∀ i : Fin 9, (image s).reg (registers i) = callFields n i) :
    ∃ t, run (opsPhase publishOps).code input 18 (Phase.initial s) = some ⟨t,18⟩ ∧
      CallDirectory n dir t.data ∧
      (∀ j, j < dir ∨ dir+9 ≤ j → t.data[j]? = s.data[j]?) := by
  let I := image s
  have addr : I.reg 9 = dir := pointer
  have unit : I.reg 1 = 1 := one
  have safe : Fits workCap (publishOps (bits := bits)) I := by
    simp [publishOps,Fits,Op.fits,Op.eval,Image.setReg,Image.setCell,addr,unit]
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s publishOps safe
  have out (j : Nat) : (image t).cell j = (eval publishOps I).cell j :=
    congrArg (fun V : Image => V.cell j) eq
  have away (j : Nat) (h : j < dir ∨ dir+9 ≤ j) (i : Nat) (fit : i < 9) : j ≠ dir+i := by omega
  refine ⟨t,ran,?_,?_⟩
  · intro i
    change (image t).cell (dir+i.val) = some (callFields n i)
    rw [out, ← fields i]
    have index := i.isLt
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
    rcases cases with h|h|h|h|h|h|h|h|h <;>
      simp [eval,publishOps,Op.eval,Image.setReg,Image.setCell,addr,unit,registers,h,Nat.add_assoc] <;> rfl
  · intro j h
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ e => Fin.ext e)
    change (image t).cell j = I.cell j
    rw [out]
    have notStart : j ≠ dir := by omega
    simp [eval,publishOps,Op.eval,Image.setReg,Image.setCell,addr,unit,Nat.add_assoc,
      notStart, away j h 1 (by decide), away j h 2 (by decide),
      away j h 3 (by decide), away j h 4 (by decide), away j h 5 (by decide),
      away j h 6 (by decide), away j h 7 (by decide), away j h 8 (by decide)]

theorem run_publish_fromWindow {n : Nat} (pos : 0 < n) (wide : 28 < 2^bits)
    (S : Slot workCap) (words : S.words = sliceWords n) (word : workCap < 2^bits)
    (input : Input M) (s : State M) {dir : Nat} (dirFit : dir+9 ≤ workCap)
    (count : (image s).reg 0 = n) (source : (image s).reg 10 = S.base) (outDir : (image s).reg 9 = dir)
    (offsets : Offsets n S.base s.data) :
    ∃ t states, run (publish wide).code input 54 (Phase.initial s) = some ⟨t,54⟩ ∧
      SuccessfulTrace (publish wide).code input (Phase.initial s) states ⟨t,54⟩ ∧
      tracePeakWords input states = footprint M ∧ CallDirectory n dir t.data ∧
      (∀ j, j < dir ∨ dir+9 ≤ j → t.data[j]? = s.data[j]?) := by
  let I := image s
  have room : S.base+sliceWords n ≤ workCap := by rw [← words]; exact S.fits
  obtain ⟨safe, regs⟩ := stage (workCap := workCap) pos I wide count source (Nat.lt_of_le_of_lt room word)
  obtain ⟨a, ra, eqA⟩ := run_ops input s (affineOps wide) safe
  have memA := RamDecodeDrops.memory_eq eqA (fun _ => rfl)
  have ar (i : Fin 15) : (image a).reg i = (eval (affineOps wide) I).reg i :=
    congrArg (fun V : Image => V.reg i) eqA
  have lo : (image a).cell (S.base+(59*n+14)) = some (treePlacement n).macroBase := by
    unfold image
    rw [memA]
    exact offsets.macroBase
  have highOffset : (image a).cell (S.base+(59*n+15)) = some (treePlacement n).minTable := by
    unfold image
    rw [memA]
    exact offsets.minimum
  have oneA : (image a).reg 1 = 1 := (ar _).trans regs.1
  have addrA : (image a).reg 11 = S.base+(59*n+14) := (ar _).trans regs.2.1
  obtain ⟨safeB, ctrl, minimum⟩ := readMetadata wide (image a) oneA addrA room word pos lo highOffset
  obtain ⟨b, rb, eqB⟩ := run_ops input a (readOps wide) safeB
  have memB := RamDecodeDrops.memory_eq eqB (fun _ => rfl)
  have br (i : Fin 15) : (image b).reg i = (eval (readOps wide) (image a)).reg i :=
    congrArg (fun V : Image => V.reg i) eqB
  have fitB (i : Fin 15) (h3 : i ≠ 3) (h4 : i ≠ 4) (h7 : i ≠ 7) (h11 : i ≠ 11) :
      (image b).reg i = (image a).reg i := by
    rw [br, RamLayoutStraight.eval_reg_eq]
    simp [readOps,Op.destination,h3,h4,h7,h11]
  have oneB := (fitB 1 (by decide) (by decide) (by decide) (by decide)).trans oneA
  have preserved (i : Fin 15) (h : some i ∉ (affineOps wide).map Op.destination) :
      (image a).reg i = I.reg i := (ar i).trans (RamLayoutStraight.eval_reg_eq _ _ _ h)
  have dirB : (image b).reg 9 = dir := by
    rw [fitB 9 (by decide) (by decide) (by decide) (by decide), preserved 9 (by simp [affineOps,scaleOps,addressOps,valueOps,Op.destination])]
    exact outDir
  obtain ⟨first,visit,labels,weights,depth,tour⟩ := affine pos
  have fields (i : Fin 9) : (image b).reg (registers i) = callFields n i := by
    have values (j : Fin 9) (same : i.val = j.val)
        (value : (image b).reg (registers j) = callFields n j) := (Fin.ext same : i = j).symm ▸ value
    have index := i.isLt
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
    rcases cases with h|h|h|h|h|h|h|h|h
    · apply values 0 h
      rw [show registers 0 = 0 from rfl, fitB 0 (by decide) (by decide) (by decide) (by decide), preserved 0 (by simp [affineOps,scaleOps,addressOps,valueOps,Op.destination])]
      exact count
    · apply values 1 h
      change (image b).reg 12 = (treeSource n).first
      rw [first]
      exact (fitB 12 (by decide) (by decide) (by decide) (by decide)).trans ((ar _).trans regs.2.2.1)
    · apply values 2 h
      change (image b).reg 13 = (treeSource n).visits
      rw [visit]
      exact (fitB 13 (by decide) (by decide) (by decide) (by decide)).trans ((ar _).trans regs.2.2.2.1)
    · apply values 3 h
      change (image b).reg 8 = (arena n).columns.labels
      rw [labels]
      exact (fitB 8 (by decide) (by decide) (by decide) (by decide)).trans ((ar _).trans regs.2.2.2.2.2.2.1)
    · apply values 4 h
      change (image b).reg 6 = (arena n).weights.base
      rw [weights]
      exact (fitB 6 (by decide) (by decide) (by decide) (by decide)).trans ((ar _).trans regs.2.2.2.2.2.2.2)
    · apply values 5 h
      change (image b).reg 5 = (treePlacement n).tourDepth+tourWords (nodeCount n)
      rw [depth,tour]
      exact (fitB 5 (by decide) (by decide) (by decide) (by decide)).trans ((ar _).trans regs.2.2.2.2.2.1)
    · exact values 6 h ((br 3).trans minimum)
    · exact values 7 h ((br 4).trans ctrl)
    · apply values 8 h
      change (image b).reg 14 = (treePlacement n).tourDepth
      rw [depth]
      exact (fitB 14 (by decide) (by decide) (by decide) (by decide)).trans ((ar _).trans regs.2.2.2.2.1)
  obtain ⟨c,rc,dir,frame⟩ := run_publish input b dirFit word dirB oneB fields
  let suffix := (opsPhase (hi := hi) (hw := hw) (readOps wide)).link (opsPhase publishOps)
  obtain ⟨d,_,_,memD,rd,_,_⟩ := run_linked_pair (opsPhase (readOps wide)) (opsPhase publishOps).code
    (Nat.zero_lt_of_lt (opsPhase publishOps).haltFits) rb rc
  obtain ⟨t,states,_,mem,ran,trace,peak⟩ := run_linked_pair (opsPhase (affineOps wide)) suffix.code
    (Nat.zero_lt_of_lt suffix.haltFits) ra rd
  refine ⟨t,states,ran,trace,peak,?_,?_⟩
  · rwa [mem,memD]
  · intro j h
    rw [mem,memD,frame j h,memB,memA]

end PaperB.StaticLookup.RamWeightedDirectory
