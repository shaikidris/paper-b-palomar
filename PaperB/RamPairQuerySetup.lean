module

public import PaperB.RamPairTreeWindow
public import PaperB.RamQuotientReader

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamPairQuerySetup

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (Slot outerLayout)
open RamPairTreeBuild (banks)
open RamTreeSourceDirectory (source directoryBase)
open RamTreeLayoutInit (AddressWords directoryWords)
open RamStaticTreeBanks (Placement placement tourWords)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval eval_reg_eq)
open RamQuotientSeed (image opsPhase run_ops)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

def treePlace (n : Nat) (positive : 0 < n) : Placement :=
  placement n (source (banks n positive)).limit

private theorem geometry (n : Nat) (positive : 0 < n) :
    (source (banks n positive)).first = 9*n+4 ∧
    (source (banks n positive)).visits = 10*n+4 ∧
    (treePlace n positive).tourDepth = 12*n+26 := by
  simp only [treePlace, source, directoryBase, RamTreeTraversal.entryBase, RamTreeTraversal.visitBase,
    RamTreeTraversal.firstBase, RamTreeRecords.Banks.limit, RamTreeRecords.Banks.depth,
    RamTreeRecords.Banks.rank, banks, placement, directoryWords]
  omega

structure Offsets (n : Nat) (positive : 0 < n) (base : Nat) (data : Array (Word bits)) : Prop where
  macroBase : atCell data (base+(12*n+12)) (treePlace n positive).macroBase
  minimum : atCell data (base+(12*n+13)) (treePlace n positive).minTable
  header : atCell data (base+(12*n+19)) (treePlace n positive).header

theorem offsets_at (n : Nat) (positive : 0 < n) (S : Slot workCap)
    {data : Array (Word bits)} (size : data.size = workCap) (room : 12*n+20 ≤ S.words)
    (retained : AddressWords n (directoryBase (banks n positive)) (S.view data)) :
    Offsets n positive S.base data := by
  let base := directoryBase (banks n positive)
  let P := treePlace n positive
  have coord : base+directoryWords = 12*n+26 := (geometry n positive).2.2
  have at2 : base+2 = 12*n+12 := by unfold directoryWords at coord; omega
  have at3 : base+3 = 12*n+13 := by unfold directoryWords at coord; omega
  have at9 : base+9 = 12*n+19 := by unfold directoryWords at coord; omega
  constructor
  · have cell := retained ⟨2,by decide⟩
    change atCell (S.view data) (base+2) P.macroBase at cell
    rw [at2] at cell
    unfold atCell at cell
    rwa [S.viewRead size (by omega)] at cell
  · have cell := retained ⟨3,by decide⟩
    change atCell (S.view data) (base+3) P.minTable at cell
    rw [at3] at cell
    unfold atCell at cell
    rwa [S.viewRead size (by omega)] at cell
  · have cell := retained ⟨9,by decide⟩
    change atCell (S.view data) (base+9) P.header at cell
    rw [at9] at cell
    unfold atCell at cell
    rwa [S.viewRead size (by omega)] at cell

structure Pointers (bits : Nat) where
  count : Word bits
  tree : Word bits

private def lit (wide : 28 < 2^bits) (x : Nat) (fit : x ≤ 28) : Word bits :=
  ⟨x,Nat.lt_of_le_of_lt fit wide⟩

private def inputOps (P : Pointers bits) : List (Op bits) :=
  [.constant 10 P.count,.read 10 10,.constant 1 P.tree,.read 1 1]

private def addressOps (wide : 28 < 2^bits) : List (Op bits) :=
  [.add 2 10 10,.add 3 2 2,.add 9 3 3,.add 14 9 3,
    .constant 12 (lit wide 26 (by decide)),.add 14 14 12,
    .add 0 14 2,.constant 12 (lit wide 1 (by decide)),.subtract 0 0 12,
    .add 2 9 10,.constant 12 (lit wide 4 (by decide)),.add 2 2 12,
    .add 3 2 10,.constant 12 (lit wide 14 (by decide)),.subtract 9 14 12,.add 1 1 9]

private def readOps (wide : 28 < 2^bits) : List (Op bits) :=
  [.read 13 1,.constant 10 (lit wide 7 (by decide)),.subtract 13 13 10,
    .constant 10 (lit wide 1 (by decide)),.add 1 1 10,.read 12 1,
    .constant 10 (lit wide 6 (by decide)),.add 1 1 10,.read 9 1]

/-- Initialize the seven ordinary tree arguments from the retained
address records. The query IDs and quotient arrays stay in registers. -/
def phase (wide : 28 < 2^bits) (P : Pointers bits) : Phase M :=
  (opsPhase (inputOps P)).link ((opsPhase (addressOps wide)).link (opsPhase (readOps wide)))

structure Args (n : Nat) (positive : 0 < n) (s : State M) : Prop where
  owner : (image s).reg 0 = (treePlace n positive).tourDepth+tourWords n
  first : (image s).reg 2 = (source (banks n positive)).first
  visits : (image s).reg 3 = (source (banks n positive)).visits
  header : (image s).reg 9 = (treePlace n positive).header
  minimum : (image s).reg 12 = (treePlace n positive).minTable
  control : (image s).reg 13 = (treePlace n positive).blockDesc+
    4*blockCount (tourWords n) (blockWidth (tourWords n))
  depths : (image s).reg 14 = (treePlace n positive).tourDepth

def Preserved (r : Fin 15) : Prop := r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 11

set_option linter.unusedSimpArgs false in
private theorem address_spec (wide : 28 < 2^bits) (I : Image) {n base : Nat} (positive : 0 < n)
    (count : I.reg 10 = n) (atBase : I.reg 1 = base)
    (offsetWord : base+(12*n+20) < 2^bits) (valueWord : 14*n+26 < 2^bits) :
    let A := eval (addressOps wide) I
    Fits workCap (addressOps wide) I ∧
    A.reg 0 = 12*n+26+(2*n-1) ∧ A.reg 2 = 9*n+4 ∧ A.reg 3 = 10*n+4 ∧
    A.reg 14 = 12*n+26 ∧ A.reg 1 = base+(12*n+12) := by
  simp [addressOps,Fits,Op.fits,eval,Op.eval,Image.setReg,lit,count,atBase]
  omega

set_option linter.unusedSimpArgs false in
private theorem read_spec (wide : 28 < 2^bits) (I : Image) {n base : Nat} (positive : 0 < n)
    (addr : I.reg 1 = base+(12*n+12)) (room : base+(12*n+20) ≤ workCap) (word : workCap < 2^bits)
    (mac : I.cell (base+(12*n+12)) = some (treePlace n positive).macroBase)
    (micro : I.cell (base+(12*n+13)) = some (treePlace n positive).minTable)
    (hdr : I.cell (base+(12*n+19)) = some (treePlace n positive).header) :
    let R := eval (readOps wide) I
    Fits workCap (readOps wide) I ∧
    R.reg 13 = (treePlace n positive).blockDesc+4*blockCount (tourWords n) (blockWidth (tourWords n)) ∧
    R.reg 12 = (treePlace n positive).minTable ∧ R.reg 9 = (treePlace n positive).header := by
  have enough : 7 ≤ (treePlace n positive).macroBase := by simp only [treePlace,placement]; omega
  have control : (treePlace n positive).macroBase-7 = (treePlace n positive).blockDesc+
      4*blockCount (tourWords n) (blockWidth (tourWords n)) := by simp only [treePlace,placement]; omega
  have next : base+(12*n+12)+1 = base+(12*n+13) := by omega
  have last : base+(12*n+13)+6 = base+(12*n+19) := by omega
  simp [readOps,Fits,Op.fits,eval,Op.eval,Image.setReg,lit,addr,mac,micro,hdr,enough,control,next,last]
  omega

set_option linter.unusedSimpArgs false in
theorem run_phase (wide : 28 < 2^bits) (P : Pointers bits) {n base : Nat} (positive : 0 < n)
    (input : Input M) (s : State M)
    (pointersFit : P.count.val < workCap ∧ P.tree.val < workCap)
    (room : base+(12*n+20) ≤ workCap) (word : workCap < 2^bits) (valueWord : 14*n+26 < 2^bits)
    (size : atCell s.data P.count.val n) (ptr : atCell s.data P.tree.val base)
    (table : Offsets n positive base s.data) :
    ∃ t states, run (phase wide P).code input 32 (Phase.initial s) = some ⟨t,32⟩ ∧
      SuccessfulTrace (phase wide P).code input (Phase.initial s) states ⟨t,32⟩ ∧
      tracePeakWords input states = footprint M ∧ Args n positive t ∧ t.data = s.data ∧
      ∀ r, Preserved r → (image t).reg r = (image s).reg r := by
  have sizeI : (image s).cell P.count.val = some n := size
  have ptrI : (image s).cell P.tree.val = some base := ptr
  have safe : Fits workCap (inputOps P) (image s) := by
    simp [inputOps,Fits,Op.fits,Op.eval,Image.setReg,sizeI,ptrI,pointersFit]
  obtain ⟨a,ra,eqA⟩ := run_ops input s (inputOps P) safe
  have countA : (image a).reg 10 = n := by
    rw [eqA]; simp [inputOps,eval,Op.eval,Image.setReg,sizeI]
  have baseA : (image a).reg 1 = base := by
    rw [eqA]; simp [inputOps,eval,Op.eval,Image.setReg,ptrI]
  obtain ⟨safeB,owner,first,visits,depths,atOffsets⟩ :=
    address_spec (workCap := workCap) wide (image a) positive countA baseA (by omega) valueWord
  obtain ⟨b,rb,eqB⟩ := run_ops input a (addressOps wide) safeB
  have sameA := RamDecodeDrops.memory_eq eqA (fun _ => rfl)
  have sameB := RamDecodeDrops.memory_eq eqB (fun _ => rfl)
  have offsetsB : Offsets n positive base b.data := (sameB.trans sameA).symm ▸ table
  have ptrB : (image b).reg 1 = base+(12*n+12) := by rwa [eqB]
  obtain ⟨safeC,control,minimum,header⟩ := read_spec wide (image b) positive ptrB room word
    offsetsB.macroBase offsetsB.minimum offsetsB.header
  obtain ⟨c,rc,eqC⟩ := run_ops input b (readOps wide) safeC
  let read := opsPhase (hi := hi) (hw := hw) (readOps wide)
  let suffix := (opsPhase (hi := hi) (hw := hw) (addressOps wide)).link read
  obtain ⟨d,_,regsD,memD,rd,_,_⟩ := run_linked_pair (opsPhase (addressOps wide)) read.code
    (Nat.zero_lt_of_lt read.haltFits) rb rc
  obtain ⟨t,states,regs,mem,ran,trace,peak⟩ := run_linked_pair (opsPhase (inputOps P)) suffix.code
    (Nat.zero_lt_of_lt suffix.haltFits) ra rd
  have sameC := RamDecodeDrops.memory_eq eqC (fun _ => rfl)
  have out (r : Fin 15) : (image t).reg r = (image c).reg r :=
    RamDecodeDrops.regEq (regs.trans regsD) r
  have keepRead (r : Fin 15) (a1 : r ≠ 1) (a9 : r ≠ 9) (a10 : r ≠ 10)
      (a12 : r ≠ 12) (a13 : r ≠ 13) : (image t).reg r = (eval (addressOps wide) (image a)).reg r := by
    rw [out,eqC,eval_reg_eq,eqB]
    simp [readOps,Op.destination,a1,a9,a10,a12,a13]
  obtain ⟨firstExpr,visitExpr,depthExpr⟩ := geometry n positive
  refine ⟨t,states,ran,trace,peak,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [depthExpr]
    change (image t).reg 0 = 12*n+26+(2*n-1)
    exact (keepRead 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans owner
  · rw [firstExpr]
    exact (keepRead 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans first
  · rw [visitExpr]
    exact (keepRead 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans visits
  · rwa [out,eqC]
  · rwa [out,eqC]
  · rwa [out,eqC]
  · rw [depthExpr]
    exact (keepRead 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans depths
  · rw [mem,memD,sameC,sameB,sameA]
  · intro r h
    rw [out,eqC,eval_reg_eq,eqB,eval_reg_eq,eqA,eval_reg_eq]
    all_goals
      rcases h with h|h|h|h|h|h <;> subst r <;>
      simp [readOps,addressOps,inputOps,Op.destination]

open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open ExitMap.Retention (RankBound)
open RamWeightedSlices (sliceWords)
open RamEndpointRows (Banks)
open RamQuotientHitArgs (Meta Header)

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : PaperB.ForestDictionary.Rows H} {data : Array (Vertex H)}
variable {size_data : data.size = H.vertexCount} {rank : Vertex H → Nat}
variable {large : 3 ≤ H.vertexCount}
variable {r : PaperB.OrderedReaderResult p data size_data rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}
variable (B : ActualBuiltBank H p data size_data rank large r entryRank rankArc flat bits endpoints)

local notation "F" => B.bundle.F
local notation "D" => Occurrence.ActualBuiltBank.numbering B
local notation "O" => Occurrence.ActualBuiltBank.occurrenceForest B

/-- The concrete tree geometry agrees with the tables certified by the
pair reader. These equalities are the output of the window adapter. -/
structure TreeShape (L : RamQuotientReader.Layout (F) bits workCap) {K : Banks (F).size workCap}
    {s : State M} (R : RamPairRecognize.Ready (D) L.recognition K s) : Prop where
  length : R.search.tables.length = tourWords (F).size
  first : R.search.tables.firstBase = (source (banks (F).size (D).positive)).first
  visits : R.search.tables.visitBase = (source (banks (F).size (D).positive)).visits
  header : R.search.tables.header = (treePlace (F).size (D).positive).header
  depths : R.search.tables.banks.euler.metadata.source = (treePlace (F).size (D).positive).tourDepth
  minimum : R.search.tables.banks.micro.base = (treePlace (F).size (D).positive).minTable
  control : R.search.tables.banks.euler.control = (treePlace (F).size (D).positive).blockDesc+
    4*blockCount (tourWords (F).size) (blockWidth (tourWords (F).size))

private theorem initial_from_args (L : RamQuotientReader.Layout (F) bits workCap) {K : Banks (F).size workCap}
    {s t : State M} {R : RamPairRecognize.Ready (D) L.recognition K s}
    (shape : TreeShape B L R) (args : Args (F).size (D).positive t)
    (mem : t.data = s.data) :
    ∃ Q : RamPairRecognize.Ready (D) L.recognition K t, RamPairRecognize.Initial (D) L.recognition Q := by
  obtain ⟨Q, eq⟩ := RamPairRecognize.Ready.hold (D) R (fun _ _ => by rw [mem])
  refine ⟨Q, ?_⟩
  intro i use
  have atReg : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 9 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using use
  rw [eq]
  rcases atReg with h|h|h|h|h|h|h <;> subst i
  · change (image t).reg 0 = R.search.tables.banks.euler.metadata.source+R.search.tables.length
    rw [shape.depths,shape.length]; exact args.owner
  · change (image t).reg 2 = R.search.tables.firstBase
    rw [shape.first]; exact args.first
  · change (image t).reg 3 = R.search.tables.visitBase
    rw [shape.visits]; exact args.visits
  · change (image t).reg 9 = R.search.tables.header
    rw [shape.header]; exact args.header
  · change (image t).reg 12 = R.search.tables.banks.micro.base
    rw [shape.minimum]; exact args.minimum
  · change (image t).reg 13 = R.search.tables.banks.euler.control
    rw [shape.control]; exact args.control
  · change (image t).reg 14 = R.search.tables.banks.euler.metadata.source
    rw [shape.depths]; exact args.depths

def lookup {J : JumpForest} (L : RamQuotientReader.Layout J bits workCap) (P : Pointers bits)
    (positive : 0 < J.size) (wide : 28 < 2^bits) (word : workCap < 2^bits) : Phase M :=
  (phase wide P).link (RamQuotientReader.phase L positive (Nat.lt_trans (by decide : 16 < 28) wide) word)

/-- The ordinary setup and the full quotient query form one constant-work
trace starting with the query IDs and packed array addresses. -/
theorem run_lookup (L : RamQuotientReader.Layout (F) bits workCap) (K : Banks (F).size workCap)
    (P : Pointers bits) (wide : 28 < 2^bits) (word : workCap < 2^bits)
    (fitD : sliceWords (F).size < 2^bits) (fitO : sliceWords (4*(F).size+1) < 2^bits)
    (input : Input M) (s : State M) {top address base : Nat} (A : CutPair H)
    (ordered : A.fst < A.snd) (y : Vertex H)
    (rankBound : ∀ z, RankBound top ((O).entering z).2)
    (loc : P.count.val < workCap ∧ P.tree.val < workCap)
    (room : base+(12*(F).size+20) ≤ workCap) (valueWord : 14*(F).size+26 < 2^bits)
    (size : atCell s.data P.count.val (F).size) (ptr : atCell s.data P.tree.val base)
    (offsets : Offsets (F).size (D).positive base s.data)
    (recognize : RamPairRecognize.Ready (D) L.recognition K s)
    (shape : TreeShape B L recognize)
    (paired : Occurrence.RamPair.Resident B L.read K (Nat.lt_trans (by decide : 16 < 28) wide)
      fitD fitO top address y s)
    (fields : Meta) (header : Header s.data L.recognition.descriptor.val fields)
    (descriptorFit : L.recognition.descriptor.val+7 ≤ L.recognition.search.board.base.val)
    (leftKeys : fields.leftKeys = K.left) (dropRecords : fields.dropRecords = L.read.drops.records)
    (dropDir : fields.dropDirectory = L.read.drops.directory)
    (occDir : fields.occurrenceDirectory = L.read.reads.directory)
    (topEq : fields.top = top) (addressEq : fields.bases+6*y.val = address) (baseFit : address < workCap)
    (dropKeyAt : L.read.dropKeys.val = K.descriptor)
    (keyFit : H.vertexCount < 2^bits) (sitesFit : 4*(F).size+1 ≤ 2^bits)
    (rankBase : (image s).reg 4 = L.recognition.ranks) (labelBase : (image s).reg 5 = L.recognition.labels)
    (left : (image s).reg 6 = A.fst.val) (right : (image s).reg 7 = A.snd.val)
    (rawRecords : (image s).reg 8 = L.recognition.search.records) (target : (image s).reg 11 = y.val) :
    ∃ t work states, work ≤ 6489 ∧
      run (lookup L P (D).positive wide word).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (lookup L P (D).positive wide word).code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ L.scratch.Frame s.data t.data ∧
      RamQuotientReader.Answer B A y top t := by
  obtain ⟨a,_,ra,_,_,args,mem,keep⟩ :=
    run_phase wide P (D).positive input s loc room word valueWord size ptr offsets
  obtain ⟨ready,initial⟩ := initial_from_args B L shape args mem
  have pairedA := paired.keep B (fun j _ => by rw [mem])
  let small : 16 < 2^bits := Nat.lt_trans (by decide : 16 < 28) wide
  obtain ⟨b,w,_,cost,rb,_,_,frame,answer⟩ :=
    RamQuotientReader.run_phase B L K small word fitD fitO input a A ordered y rankBound
      ready initial pairedA fields (mem.symm ▸ header) descriptorFit leftKeys dropRecords dropDir occDir
      topEq addressEq baseFit dropKeyAt keyFit sitesFit
      ((keep 4 (.inl rfl)).trans rankBase) ((keep 5 (.inr (.inl rfl))).trans labelBase)
      ((keep 6 (.inr (.inr (.inl rfl)))).trans left) ((keep 7 (.inr (.inr (.inr (.inl rfl))))).trans right)
      ((keep 8 (.inr (.inr (.inr (.inr (.inl rfl)))))).trans rawRecords)
      ((keep 11 (.inr (.inr (.inr (.inr (.inr rfl)))))).trans target)
  let query := RamQuotientReader.phase (hi := hi) (hw := hw) L (D).positive small word
  obtain ⟨t,states,regs,memT,ran,trace,peak⟩ :=
    run_linked_pair (phase wide P) query.code (Nat.zero_lt_of_lt query.haltFits) ra rb
  refine ⟨t,32+w,states,by omega,ran,trace,peak,?_,?_⟩
  · rwa [memT,← mem]
  · have same (i : Fin 15) := RamDecodeDrops.regEq regs i
    refine ⟨by rw [same 4]; exact answer.miss, ?_⟩
    rw [same 4]
    intro positive
    obtain ⟨e,id,key,coords⟩ := answer.hit positive
    exact ⟨e,id,key,⟨(same 0).trans coords.leftLo,(same 1).trans coords.leftHi,
      (same 2).trans coords.rightLo,(same 3).trans coords.rightHi⟩⟩

end PaperB.StaticLookup.RamPairQuerySetup
