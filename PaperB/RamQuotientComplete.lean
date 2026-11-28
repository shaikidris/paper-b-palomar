module

public import PaperB.RamQuotientSources

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamQuotientComplete

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamForestProgram (layout)
open RamForestProgram.RawBuild
open RamForestProgram.Sweep (slNext)
open RamDataSliceAdapter (liftReg)
open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open ExitMap.JumpMapRoute.StoredExit (Region DecodedOccupied)
open RamCanonicalDrops (Numbering NumberedColumns PackedDrops)
open RamCanonicalDropPack (PackedHeader)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw
open RamQuotientSources (smallInput)

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : ForestDictionary.Rows H} {order : Array (Vertex H)} {orderSize : order.size = H.vertexCount}
variable {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
variable {r : OrderedReaderResult p order orderSize rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}
variable (B : ActualBuiltBank H p order orderSize rank large r entryRank rankArc flat bits endpoints)

local notation "Tree" => B.bundle.F
local notation "N" => Occurrence.ActualBuiltBank.numbering B
local notation "O" => Occurrence.ActualBuiltBank.occurrenceForest B

open RamLayoutStraight (Image Op Fits eval)
open RamQuotientSeed (image opsPhase run_ops Registers Sources)
open RamWeightedSlices (sliceWords)
open RamQuotientWindows (Windows Addresses)
open RamQuotientDirectory (Pointers)
open RamEndpointRows (Banks)

private inductive Operand (bits : Nat) where
  | immediate (word : Word bits)
  | memory (address : Word bits)

private def Operand.get (I : Image) : Operand bits → Nat
  | .immediate word => word.val
  | .memory address => (I.cell address.val).getD 0

private def Operand.safe (I : Image) : Operand bits → Prop
  | .immediate _ => True
  | .memory address => address.val < workCap ∧ (I.cell address.val).isSome = true

private abbrev Loads (bits : Nat) := List (Fin 15 × Operand bits)

private def loadOps (loads : Loads bits) : List (Op bits) :=
  loads.flatMap fun (r,arg) => match arg with
    | .immediate word => [.constant r word]
    | .memory address => [.constant r address,.read r r]

private theorem load_fits (loads : Loads bits) (I : Image)
    (ready : ∀ q ∈ loads, Operand.safe (workCap := workCap) I q.2) :
    Fits workCap (loadOps loads) I := by
  induction loads generalizing I with
  | nil => trivial
  | cons q rest ih =>
    obtain ⟨r,arg⟩ := q
    have tail := fun q h => ready q (.tail _ h)
    cases arg with
    | immediate w =>
      change True ∧ Fits workCap (loadOps rest) (I.setReg r w.val)
      exact ⟨trivial,ih _ tail⟩
    | memory a =>
      have valid := ready (r,.memory a) (.head _)
      change a.val < workCap ∧ (I.cell a.val).isSome = true at valid
      change True ∧ ((I.setReg r a.val).reg r < workCap ∧
        (I.cell ((I.setReg r a.val).reg r)).isSome = true) ∧
        Fits workCap (loadOps rest)
          ((I.setReg r a.val).setReg r ((I.cell ((I.setReg r a.val).reg r)).getD 0))
      simp only [Image.setReg,ite_true]
      exact ⟨trivial,valid,ih _ tail⟩

private theorem load_equation (loads : Loads bits) (I : Image) (q : Fin 15 × Operand bits) :
    eval (loadOps (q :: loads)) I = eval (loadOps loads) (I.setReg q.1 (q.2.get I)) := by
  obtain ⟨r,arg⟩ := q
  cases arg with
  | immediate => rfl
  | memory address =>
    change eval (loadOps loads) ((I.setReg r address.val).setReg r
      ((I.cell ((I.setReg r address.val).reg r)).getD 0)) =
        eval (loadOps loads) (I.setReg r ((I.cell address.val).getD 0))
    congr 1
    simp only [Image.setReg,ite_true]
    congr 1
    funext j
    split <;> simp_all

private theorem load_cell (loads : Loads bits) (I : Image) :
    (eval (loadOps loads) I).cell = I.cell := by
  induction loads generalizing I with
  | nil => rfl
  | cons q rest ih =>
    rw [load_equation,ih]
    rfl

private theorem load_old (loads : Loads bits) (I : Image) {r : Fin 15}
    (old : r ∉ loads.map Prod.fst) : (eval (loadOps loads) I).reg r = I.reg r := by
  induction loads generalizing I with
  | nil => rfl
  | cons q rest ih =>
    rw [load_equation,ih _ (fun h => old (.tail _ h))]
    change (if r = q.1 then q.2.get I else I.reg r) = I.reg r
    exact ite_eq_right (fun eq => old (List.mem_cons.mpr (.inl eq)))

private theorem load_reg (loads : Loads bits) (I : Image)
    (once : (loads.map Prod.fst).Nodup) {q : Fin 15 × Operand bits} (member : q ∈ loads) :
    (eval (loadOps loads) I).reg q.1 = q.2.get I := by
  induction loads generalizing I with
  | nil => cases member
  | cons a rest ih =>
    rw [load_equation]
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp once
    rcases List.mem_cons.mp member with rfl | later
    · rw [load_old _ _ apart]
      simp [Image.setReg]
    · rw [ih _ tail later]
      cases q.2 <;> rfl

private theorem run_load (input : Input M) (s : State M) (loads : Loads bits)
    (safe : ∀ q ∈ loads, Operand.safe (workCap := workCap) (image s) q.2)
    (once : (loads.map Prod.fst).Nodup) :
    ∃ t, run (opsPhase (loadOps loads)).code input ((loadOps loads).length+1) (Phase.initial s) =
        some ⟨t,(loadOps loads).length+1⟩ ∧
      (∀ q ∈ loads, (image t).reg q.1 = q.2.get (image s)) ∧ t.data = s.data := by
  obtain ⟨t,ran,eq⟩ := run_ops input s (loadOps loads) (load_fits _ _ safe)
  exact ⟨t,ran,fun q here => by rw [eq,load_reg _ _ once here],
    RamDecodeDrops.memory_eq eq (congrFun (load_cell loads (image s)))⟩

private theorem atCell_fit {s : State M} {address value : Nat}
    (cell : atCell s.data address value) : address < workCap := by
  by_cases fit : address < workCap
  · exact fit
  · unfold atCell at cell
    have shape : s.data.size = workCap := s.data_size
    rw [Array.getElem?_eq_none (by rw [shape]; omega)] at cell
    cases cell

private theorem memory_ready {s : State M} {address : Word bits} {value : Nat}
    (stored : atCell s.data address.val value) :
    Operand.safe (workCap := workCap) (image s) (.memory address) :=
  ⟨atCell_fit stored,by change ((s.data[address.val]?).map Fin.val).isSome = true; rw [stored]; rfl⟩

private theorem memory_value {s : State M} {address : Word bits} {value : Nat}
    (stored : atCell s.data address.val value) : (Operand.memory address).get (image s) = value := by
  change ((s.data[address.val]?).map Fin.val).getD 0 = value
  rw [stored]
  rfl

private def countAddress (wide : 18 < 2^bits) : Word bits :=
  ⟨slNext,Nat.lt_trans (by decide : slNext < 18) wide⟩

private def occurrenceLoads (wide : 18 < 2^bits) (records output : Word bits) : Loads bits :=
  [(1,.memory (countAddress wide)),(11,.immediate records),(14,.immediate output)]

private theorem run_occurrenceLoads (wide : 18 < 2^bits) (r o : Word bits)
    (input : Input M) (s : State M) {n : Nat} (count : atCell s.data slNext n) :
    ∃ t, run (opsPhase (loadOps (occurrenceLoads wide r o))).code input 5 (Phase.initial s) = some ⟨t,5⟩ ∧
      (reg t (liftReg 1)).val = n ∧ (reg t (liftReg 11)).val = r.val ∧
      (reg t (liftReg 14)).val = o.val ∧ t.data = s.data := by
  obtain ⟨t,ran,fields,stable⟩ := run_load input s (occurrenceLoads wide r o) (by
    intro q inside
    simp only [occurrenceLoads,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact memory_ready count
    · trivial
    · trivial) (by
    change ([1,11,14] : List (Fin 15)).Nodup
    decide)
  exact ⟨t,ran,
    (fields (1,.memory (countAddress wide)) (by simp [occurrenceLoads])).trans (memory_value count),
    fields (11,.immediate r) (by simp [occurrenceLoads]),fields (14,.immediate o) (by simp [occurrenceLoads]),stable⟩

/-- Word addresses reserved by the enclosing construction. The five
changing forest fields are reloaded from the count and the drop directory. -/
structure Placement (bits : Nat) where
  occurrence : Word bits
  dropWindow : Word bits
  lowerWindow : Word bits
  upperWindow : Word bits
  top : Word bits
  dropDirectory : Word bits
  occurrenceDirectory : Word bits
  bases : Word bits
  scratch : Word bits

private def descriptorWord (drop : Word bits) (fit : drop.val+4 ≤ 2^bits)
    (i : Fin 4) : Word bits :=
  ⟨drop.val+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) fit⟩

private def indexLoads (wide : 18 < 2^bits) (drop : Word bits) (fit : drop.val+4 ≤ 2^bits)
    (P : Placement bits) : Loads bits :=
  [(0,.memory (countAddress wide)),(1,.memory (descriptorWord drop fit 1)),
   (2,.memory (descriptorWord drop fit 0)),(3,.memory (descriptorWord drop fit 3)),
   (4,.immediate P.occurrence),(5,.immediate P.dropWindow),(6,.immediate P.lowerWindow),(7,.immediate P.upperWindow),
   (8,.immediate P.top),(9,.memory (descriptorWord drop fit 2)),
   (10,.immediate P.dropDirectory),(11,.immediate P.occurrenceDirectory),
   (12,.immediate P.bases),(13,.immediate P.scratch)]

private theorem run_indexLoads (wide : 18 < 2^bits) (drop : Word bits) (fit : drop.val+4 ≤ 2^bits)
    (P : Placement bits) (input : Input M) (s : State M)
    {n : Nat} {K : Banks n workCap} (descriptor : K.descriptor = drop.val)
    (count : atCell s.data slNext n) (directory : RamDecodeDrops.Directory K s.data)
    (C : Windows n workCap) (S : Sources n C.weighted.base)
    (source : S.records = K.records ∧ S.drops = K.rows ∧ S.occurrence = P.occurrence.val)
    (bounds : C.weighted.drops.base = P.dropWindow.val ∧ C.weighted.lower.base = P.lowerWindow.val ∧
      C.weighted.upper.base = P.upperWindow.val) :
    ∃ t, run (opsPhase (loadOps (indexLoads wide drop fit P))).code input 20 (Phase.initial s) = some ⟨t,20⟩ ∧
      Registers C.weighted S P.top.val t ∧
      RamQuotientHeader.Values ⟨K.left,K.records,P.dropDirectory.val,P.occurrenceDirectory.val,P.top.val,P.bases.val⟩
        K.right P.scratch.val t ∧ t.data = s.data := by
  have record : atCell s.data (descriptorWord drop fit 0).val K.records := by
    simpa only [descriptorWord,Fin.val_zero,Nat.add_zero,← descriptor] using directory.records
  have left : atCell s.data (descriptorWord drop fit 1).val K.left := by
    change atCell s.data (drop.val+1) K.left
    rw [← descriptor]; exact directory.left
  have right : atCell s.data (descriptorWord drop fit 2).val K.right := by
    change atCell s.data (drop.val+2) K.right
    rw [← descriptor]; exact directory.right
  have rows : atCell s.data (descriptorWord drop fit 3).val K.rows := by
    change atCell s.data (drop.val+3) K.rows
    rw [← descriptor]; exact directory.rows
  have h : ∀ q ∈ indexLoads wide drop fit P, Operand.safe (workCap := workCap) (image s) q.2 := by
    intro q member
    simp only [indexLoads,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact memory_ready count
    · exact memory_ready left
    · exact memory_ready record
    · exact memory_ready rows
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · exact memory_ready right
    · trivial
    · trivial
    · trivial
    · trivial
  obtain ⟨t,ran,F,mem⟩ := run_load input s (indexLoads wide drop fit P) h (by
    change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13] : List (Fin 15)).Nodup
    decide)
  refine ⟨t,ran,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,mem⟩
  · exact (F (0,.memory (countAddress wide)) (by simp [indexLoads])).trans (memory_value count)
  · exact (F (2,.memory (descriptorWord drop fit 0)) (by simp [indexLoads])).trans
      ((memory_value record).trans source.1.symm)
  · exact (F (3,.memory (descriptorWord drop fit 3)) (by simp [indexLoads])).trans
      ((memory_value rows).trans source.2.1.symm)
  · exact (F (4,.immediate P.occurrence) (by simp [indexLoads])).trans source.2.2.symm
  · exact (F (5,.immediate P.dropWindow) (by simp [indexLoads])).trans bounds.1.symm
  · exact (F (6,.immediate P.lowerWindow) (by simp [indexLoads])).trans bounds.2.1.symm
  · exact (F (7,.immediate P.upperWindow) (by simp [indexLoads])).trans bounds.2.2.symm
  · exact F (8,.immediate P.top) (by simp [indexLoads])
  · exact (F (1,.memory (descriptorWord drop fit 1)) (by simp [indexLoads])).trans (memory_value left)
  · exact (F (9,.memory (descriptorWord drop fit 2)) (by simp [indexLoads])).trans (memory_value right)
  · exact F (10,.immediate P.dropDirectory) (by simp [indexLoads])
  · exact F (11,.immediate P.occurrenceDirectory) (by simp [indexLoads])
  · exact F (12,.immediate P.bases) (by simp [indexLoads])
  · exact F (13,.immediate P.scratch) (by simp [indexLoads])

open ExitMap.Retention (Width RankBound)
open ExitMap.SealedPriorBase (BaseBound BaseView Placed)
open RamQuotientResident (Packed Prepared packedSpans spans safeAddress)

/-- Build the static lookup from the completed loss forest and exit bank
in one arena. The two reloads do not allocate or write any words. -/
def complete {A : Addresses bits} {D : Pointers bits} (ports : RamQuotientHeader.Ports A D)
    (place : Placement bits) (recordBase drop : Word bits) (dropFit : drop.val+4 ≤ 2^bits)
    (n : Nat) (wide : 2500 < 2^bits) (fitD : sliceWords n < 2^bits)
    (fitO : sliceWords (4*n+1) < 2^bits) (fitT : RamPairTreeBuild.arenaWords n ≤ 2^bits) :
    Program M :=
  let w : 18 < 2^bits := Nat.lt_trans (by decide : 18 < 2500) wide
  let load := opsPhase (hi := hi) (hw := hw) (loadOps (occurrenceLoads w recordBase place.occurrence))
  let source := RamQuotientSources.build (hi := hi) (hw := hw) w drop
  let reload := opsPhase (hi := hi) (hw := hw) (loadOps (indexLoads w drop dropFit place))
  let first := load.link (source.link reload)
  join first.code (RamQuotientHeader.linkedBuild ports n wide fitD fitO fitT) first.haltPC first.haltFits

/-- The completed forest and exit maps are read in place. With the
specified disjoint allocation, the single executable trace supplies
the same resident index to the pair and first-drop readers. -/
theorem run_complete {A : Addresses bits} {D : Pointers bits} (ports : RamQuotientHeader.Ports A D)
    (place : Placement bits) (recordBase drop : Word bits) (dropFit : drop.val+4 ≤ 2^bits)
    (input : Input M) (raw : RawQuotientInput (smallInput input) H) (s : State M)
    (forest : ForestColumns H rank (Tree) s.data)
    (number : NumberedColumns (N) s.data)
    (R : Region bits s.data.size) (decoded : DecodedOccupied s.data R (Tree) B.ref B.wFit.tags B.live)
    (occ : Occurrence.Scan.Banks (Tree).size workCap) (recordAt : occ.records = R.base.val)
    (occAddresses : recordBase.val = occ.records ∧ place.occurrence.val = occ.output)
    (above : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ drop.val)
    (separate : drop.val+4+5*(Tree).size ≤ occ.output)
    (C : Windows (Tree).size workCap) (L : RamQuotientReader.Layout (Tree) bits workCap)
    (K : Banks (Tree).size workCap)
    (bank : K = RamCanonicalDropPack.banks H.vertexCount H.arcCount (Tree).size drop.val workCap
      forest.occupied above (Nat.le_trans separate (by have := occ.fits; omega)))
    (located : RamQuotientResident.Layout C A L K (N).positive)
    (S : Sources (Tree).size C.weighted.base) (loc : RamQuotientWindows.Located C A S)
    (links : RamQuotientHeader.LinkedPorts ports C L K S)
    (sourceOcc : S.occurrence = occ.output)
    (ranks : L.recognition.ranks = ranksBase H.vertexCount H.arcCount)
    (labels : L.recognition.labels = labelsBase H.vertexCount H.arcCount)
    (windowPlacement : C.weighted.drops.base = place.dropWindow.val ∧
      C.weighted.lower.base = place.lowerWindow.val ∧ C.weighted.upper.base = place.upperWindow.val)
    (queryPlacement : L.read.drops.directory = place.dropDirectory.val ∧
      L.read.reads.directory = place.occurrenceDirectory.val ∧ L.recognition.search.board.scratch.base = place.scratch.val)
    (beforeRecog : RamPairRecognize.BeforeBoard (H := H) L.recognition K)
    (beforeRead : Occurrence.RamPair.Prefix L.read K)
    (wide : 2500 < 2^bits) (word : workCap < 2^bits)
    (fitD : sliceWords (Tree).size < 2^bits) (fitO : sliceWords (4*(Tree).size+1) < 2^bits)
    (bounds : ∀ v : Occurrence.Site (Tree).size, RankBound place.top.val ((O).entering v).2)
    (baseRows : ∃ (width : Width bits place.top.val) (bound : BaseBound place.top.val B.bases.data)
      (view : BaseView B.bases.data.size s.data.size),
        ExitMap.SealedPriorBase.Placed width B.bases.data bound s.data view ∧ view.start = place.bases.val ∧
        view.start+6*B.bases.data.size ≤ L.read.reads.board.base.val)
    (baseFrame : ∀ j < 6*B.bases.data.size,
      (place.bases.val+j < drop.val ∨ drop.val+4+5*(Tree).size ≤ place.bases.val+j) ∧
      (place.bases.val+j < occ.output ∨ occ.row (Tree).size ≤ place.bases.val+j))
    (space : ∀ j ∈ ports.addresses, j < workCap) (distinct : ports.addresses.Nodup)
    (nativeKeep : ∀ a ∈ packedSpans B L K place.bases.val, ∀ k < a.2, a.1+k ∉ ports.addresses)
    (occKeep : ∀ k < 16*(Tree).size+4, S.occurrence+k ∉ ports.addresses)
    (rawSeparate : ∀ j ∈ A.weighted.addresses, j < S.records ∨ S.records+3*(Tree).size ≤ j)
    (dirLoc : RamQuotientDirectory.Located C A D L.read.drops.directory L.read.reads.directory)
    (safe : ∀ a ∈ spans B L K place.bases.val, ∀ j < a.2,
      safeAddress B C A L.read.drops.directory L.read.reads.directory (a.1+j))
    (countSafe : safeAddress B C A L.read.drops.directory L.read.reads.directory A.args.val) :
    let small : 16 < 2^bits := Nat.lt_trans (by decide : 16 < 2500) wide
    let fitT : RamPairTreeBuild.arenaWords (Tree).size ≤ 2^bits :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) C.ordinary.fits) hw
    ∃ t work states, work ≤ 11100200*((Tree).size*OracleContract.L (Tree).size)+426*(Tree).size+152 ∧
      run (complete ports place recordBase drop dropFit (Tree).size wide fitD fitO fitT)
        input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (complete ports place recordBase drop dropFit (Tree).size wide fitD fitO fitT)
        input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ Prepared B C A L K small fitD fitO place.top.val place.bases.val t := by
  intro small fitT
  let w : 18 < 2^bits := Nat.lt_trans (by decide : 18 < 2500) wide
  let load : Phase M := opsPhase (loadOps (occurrenceLoads w recordBase place.occurrence))
  let sourcePhase : Phase M := RamQuotientSources.build w drop
  let reload : Phase M := opsPhase (loadOps (indexLoads w drop dropFit place))
  obtain ⟨a,ranA,countA,recA,outA,memA⟩ :=
    run_occurrenceLoads w recordBase place.occurrence input s forest.count
  have transport {data : Array (Word bits)} (same : data = s.data) :
      ∃ R' : Region bits data.size, R'.base.val = R.base.val ∧
        DecodedOccupied data R' (Tree) B.ref B.wFit.tags B.live := by
    subst data
    exact ⟨R,rfl,decoded⟩
  obtain ⟨Ra,baseA,decodedA⟩ := transport memA
  obtain ⟨b,wb,_,wbBound,ranB,_,_,labelB,keyB,dirB,dropB,occB,frameB⟩ :=
    RamQuotientSources.run_build B w drop input raw a (memA.symm ▸ forest) (memA.symm ▸ number) Ra decodedA occ
      (recordAt.trans baseA.symm) countA (recA.trans occAddresses.1) (outA.trans occAddresses.2)
      above separate word
  simp only [← bank] at keyB dirB dropB
  have descAt : K.descriptor = drop.val := by rw [bank]; rfl
  have countB : atCell b.data slNext (Tree).size := by
    unfold atCell
    have smallAddr : slNext < drop.val := by
      change 2 < drop.val
      have npos : 0 < H.vertexCount := Fin.pos H.root
      unfold labelsBase backSndBase backFstBase jumpBase dictBase candSndBBase candFstBBase
        candSndABase candFstABase predBufBase rowEndBase rowStartBase ranksBase orderBase stampsBase indegBase csrArenaWords at above
      omega
    rw [frameB slNext (.inl smallAddr) (.inl (by omega)),memA]
    exact forest.count
  obtain ⟨c,ranC,args,values,memC⟩ := run_indexLoads w drop dropFit place input b descAt countB dirB C S
    ⟨links.records,links.drops,sourceOcc.trans occAddresses.2.symm⟩ windowPlacement
  have labelC : RamPairLabels.Columns (N) L.recognition.ranks L.recognition.labels c.data := by
    rw [memC,ranks,labels]
    exact labelB
  have valuesC : RamQuotientHeader.Values
      ⟨K.left,L.read.drops.records,L.read.drops.directory,L.read.reads.directory,place.top.val,place.bases.val⟩
      K.right L.recognition.search.board.scratch.base c := by
    rw [located.dropRecords,queryPlacement.1,queryPlacement.2.1,queryPlacement.2.2]
    exact values
  have preserved : Packed B L K place.top.val place.bases.val c := by
    refine ⟨beforeRecog,beforeRead,labelC,memC.symm ▸ keyB,memC.symm ▸ dirB,memC.symm ▸ dropB,?_⟩
    obtain ⟨width,bound,old,atOld,base,room⟩ := baseRows
    have sizes : c.data.size = s.data.size := c.data_size.trans s.data_size.symm
    let view : BaseView B.bases.data.size c.data.size := ⟨old.start,by rw [sizes]; exact old.fits⟩
    refine ⟨width,bound,view,?_,base,room⟩
    intro j
    have fitOld : old.start+j.val < s.data.size := by have := old.fits; have := j.isLt; omega
    have fitNew : old.start+j.val < c.data.size := by rw [sizes]; exact fitOld
    have atNew : c.data[old.start+j.val]? = s.data[old.start+j.val]? := by
      rw [memC,base]
      obtain ⟨sepA,sepB⟩ := baseFrame j.val j.isLt
      rw [frameB _ sepA sepB,memA]
    rw [Array.getElem?_eq_getElem fitNew,Array.getElem?_eq_getElem fitOld] at atNew
    exact (Option.some.inj atNew).trans (atOld j)
  have packedOcc : Occurrence.Scan.PackedTree (O) S.occurrence c.data := by
    rw [memC,sourceOcc]; exact occB
  obtain ⟨d,wd,_,wdBound,ranD,_,_,prepared⟩ :=
    RamQuotientHeader.run_linkedBuild B ports C L K located S loc links wide word fitD fitO input c
      bounds args valuesC space distinct preserved packedOcc nativeKeep occKeep rawSeparate dirLoc safe countSafe
  let out := RamQuotientHeader.linkedBuild (hi := hi) (hw := hw) ports (Tree).size wide fitD fitO fitT
  have outPos : 0 < out.size := by
    unfold out RamQuotientHeader.linkedBuild join
    rw [Array.size_append,Array.size_set,Array.size_map]
    have := (RamQuotientHeader.prepare (hi := hi) (hw := hw) ports wide).haltFits
    omega
  obtain ⟨bc,_,regsBC,memBC,ranBC,_,_⟩ :=
    run_linked_pair sourcePhase reload.code (Nat.zero_lt_of_lt reload.haltFits) ranB ranC
  obtain ⟨first,_,regsFirst,memFirst,ranFirst,_,_⟩ :=
    run_linked_pair load (sourcePhase.link reload).code
      (Nat.zero_lt_of_lt (sourcePhase.link reload).haltFits) ranA ranBC
  obtain ⟨t,states,_,final,ran,trace,peak⟩ :=
    run_linked_pair (load.link (sourcePhase.link reload)) out outPos ranFirst (by
      -- Linking preserves the registers and data used at the next entry.
      -- Resetting just the PC gives the same entry state.
      have initial : Phase.initial first = Phase.initial c := by
        have regs := regsFirst.trans regsBC
        have data := memFirst.trans memBC
        cases first
        cases c
        cases regs
        cases data
        rfl
      rw [initial]
      exact ranD)
  exact ⟨t,5+(wb+20)+wd,states,by omega,ran,trace,peak,prepared.withRegisters B final⟩

/-- Total size of the additional source and lookup blocks, including
both directories, their headers and the fixed query board. -/
def addedWords (C : Windows (Tree).size workCap) : Nat :=
  C.words+21*(Tree).size+69

theorem budget (C : Windows (Tree).size workCap) :
    addedWords B C ≤ 43911*H.vertexCount ∧
    11100200*((Tree).size*OracleContract.L (Tree).size)+426*(Tree).size+152 ≤
      44401804*(H.vertexCount*OracleContract.L H.vertexCount) := by
  have ⟨words,work⟩ := RamQuotientResident.quotient_budget B C
  have count : (Tree).size ≤ H.vertexCount+1 := by
    rw [B.bundle.G.size_eq]
    exact bundle_next_le (r := r)
  have positive : 0 < H.vertexCount := Fin.pos H.root
  have scale : H.vertexCount ≤ H.vertexCount*OracleContract.L H.vertexCount :=
    Nat.le_mul_of_pos_right _ (OracleContract.one_le_L _)
  unfold addedWords
  omega

end PaperB.StaticLookup.RamQuotientComplete
