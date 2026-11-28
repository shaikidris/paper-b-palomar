module

public import PaperB.RamQuotientResident

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamQuotientHeader

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords Placement)
open RamQuotientWindows (Windows Addresses Saved)
open RamQuotientSeed (Sources Registers image opsPhase run_ops)
open RamQuotientDirectory (Pointers Located Header)
open RamLayoutStraight (Op Image Fits eval)
open RamLadder (atCell)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- Fixed addresses of the arguments and published directories in the
enclosing arena. Addresses stored in these cells come from registers. -/
structure Ports (A : Addresses bits) (D : Pointers bits) where
  query : Word bits
  treeScratch : Word bits
  readScratch : Word bits
  argsFit : A.args.val+3 ≤ 2^bits
  queryFit : query.val+7 ≤ 2^bits

private def wOff (base : Word bits) {n : Nat} (fit : base.val+n ≤ 2^bits)
    (i : Nat) (inside : i < n) : Word bits :=
  ⟨base.val+i,Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) fit⟩

private abbrev Writes (bits : Nat) := List (Word bits × Fin 15)

private def Ports.writes {A : Addresses bits} {D : Pointers bits} (P : Ports A D) : Writes bits :=
  [(A.args,0),(wOff A.args P.argsFit 1 (by decide),2),
   (D.drop,10),(D.occurrence,11),
   (P.query,1),(wOff P.query P.queryFit 1 (by decide),9),(wOff P.query P.queryFit 2 (by decide),2),
   (wOff P.query P.queryFit 3 (by decide),10),(wOff P.query P.queryFit 4 (by decide),11),
   (wOff P.query P.queryFit 5 (by decide),8),(wOff P.query P.queryFit 6 (by decide),12),
   (P.treeScratch,13),(P.readScratch,13)]


private def Ports.last {A : Addresses bits} {D : Pointers bits} (P : Ports A D) : Word bits :=
  wOff A.args P.argsFit 2 (by decide)

def Ports.addresses {A : Addresses bits} {D : Pointers bits} (P : Ports A D) : List Nat :=
  P.last.val :: P.writes.map (fun row => row.1.val)

private def writeOps (rows : Writes bits) : List (Op bits) :=
  rows.flatMap fun (address, r) => [.constant 14 address, .store 14 r]

private theorem write_fits (rows : Writes bits) (I : Image)
    (room : ∀ row ∈ rows, row.1.val < workCap) : Fits workCap (writeOps rows) I := by
  induction rows generalizing I with
  | nil => trivial
  | cons p rest ih =>
    change True ∧ p.1.val < workCap ∧
      Fits workCap (writeOps rest) ((I.setReg 14 p.1.val).setCell p.1.val ((I.setReg 14 p.1.val).reg p.2))
    exact ⟨trivial,room p (.head _),ih _ (fun q h => room q (.tail _ h))⟩

private theorem write_regs (rows : Writes bits) (I : Image) {r : Fin 15} (keep : r ≠ 14) :
    (eval (writeOps rows) I).reg r = I.reg r := by
  apply RamLayoutStraight.eval_reg_eq
  intro mem
  obtain ⟨op, atOp, eq⟩ := List.mem_map.mp mem
  obtain ⟨⟨a,src⟩, _, part⟩ := List.mem_flatMap.mp atOp
  simp at part
  rcases part with rfl | rfl
  · exact keep (Option.some.inj eq).symm
  · cases eq

private theorem write_frame (rows : Writes bits) (I : Image) {j : Nat}
    (safe : j ∉ rows.map (fun row => row.1.val)) : (eval (writeOps rows) I).cell j = I.cell j := by
  induction rows generalizing I with
  | nil => rfl
  | cons p rest ih =>
    have ne : j ≠ p.1.val := fun e => safe (e ▸ .head _)
    have none : j ∉ rest.map (fun row => row.1.val) := fun found => safe (.tail _ found)
    change (eval (writeOps rest) ((I.setReg 14 p.1.val).setCell p.1.val ((I.setReg 14 p.1.val).reg p.2))).cell j = _
    rw [ih _ none]
    simp [Image.setCell, Image.setReg, ne]

private theorem write_value (rows : Writes bits) (I : Image)
    (apart : (rows.map (fun row => row.1.val)).Nodup) (src : ∀ p ∈ rows, p.2 ≠ 14)
    {p : Word bits × Fin 15} (atP : p ∈ rows) :
    (eval (writeOps rows) I).cell p.1.val = some (I.reg p.2) := by
  induction rows generalizing I with
  | nil => cases atP
  | cons q rest ih =>
    have separation := List.nodup_cons.mp apart
    have step : eval (writeOps (q :: rest)) I =
        eval (writeOps rest) ((I.setReg 14 q.1.val).setCell q.1.val ((I.setReg 14 q.1.val).reg q.2)) := rfl
    rw [step]
    rcases List.mem_cons.mp atP with rfl | below
    · rw [write_frame rest _ separation.1]
      simp [Image.setCell,Image.setReg,src p (.head _)]
    · rw [ih _ separation.2 (fun u hu => src u (.tail _ hu)) below]
      simp [Image.setCell,Image.setReg,src p atP]

private def calculate (wide : 2500 < 2^bits) : List (Op bits) :=
  [.add 9 0 0,.add 9 9 9,.add 9 9 9,.add 10 9 9,.add 9 9 10,.add 9 9 0] ++
  List.replicate 8 (.add 9 9 9) ++
  [.constant 10 ⟨2500,wide⟩,.add 9 9 10,.add 9 7 9]

private theorem calc_fits (wide : 2500 < 2^bits) (I : Image)
    (safe : I.reg 7+6400*I.reg 0+2500 < 2^bits) : Fits workCap (calculate wide) I := by
  simp [calculate,List.replicate_succ,Fits,Op.fits,Op.eval,Image.setReg]
  omega

private theorem calc_reg (wide : 2500 < 2^bits) (I : Image) :
    (eval (calculate wide) I).reg 9 = I.reg 7+6400*I.reg 0+2500 := by
  simp [calculate,List.replicate_succ,eval,Op.eval,Image.setReg]
  omega

private theorem calc_frame (wide : 2500 < 2^bits) (I : Image) (j : Nat) :
    (eval (calculate wide) I).cell j = I.cell j := rfl

/-- Install the fixed headers. The ordinary window follows the weighted
windows, so its base is calculated from the occupied count. -/
def prepare {A : Addresses bits} {D : Pointers bits} (P : Ports A D)
    (wide : 2500 < 2^bits) : Phase M :=
  opsPhase (writeOps P.writes ++ calculate wide ++ writeOps [(P.last,9)])

structure Values (L : RamQuotientHitArgs.Meta) (right scratch : Nat) (s : State M) : Prop where
  first : (image s).reg 1 = L.leftKeys
  second : (image s).reg 9 = right
  drop : (image s).reg 10 = L.dropDirectory
  occurrence : (image s).reg 11 = L.occurrenceDirectory
  bases : (image s).reg 12 = L.bases
  scratchPtr : (image s).reg 13 = scratch

structure Written {A : Addresses bits} {D : Pointers bits} (P : Ports A D)
    (C : Windows n workCap) (S : Sources n C.weighted.base) (L : RamQuotientHitArgs.Meta)
    (right scratch : Nat) (s : State M) : Prop where
  saved : Saved A n S.records C.ordinary.base s.data
  query : RamQuotientHitArgs.Header s.data P.query.val L
  rightKey : atCell s.data (P.query.val+1) right
  drop : atCell s.data D.drop.val L.dropDirectory
  occurrence : atCell s.data D.occurrence.val L.occurrenceDirectory
  treeScratch : atCell s.data P.treeScratch.val scratch
  readScratch : atCell s.data P.readScratch.val scratch

theorem run_prepare {A : Addresses bits} {D : Pointers bits} (P : Ports A D) (C : Windows n workCap)
    (S : Sources n C.weighted.base) (L : RamQuotientHitArgs.Meta) {right scratch : Nat}
    (input : Input M) (s : State M) (word : workCap < 2^bits)
    (wide : 2500 < 2^bits)
    (args : Registers C.weighted S L.top s) (records : L.dropRecords = S.records)
    (values : Values L right scratch s)
    (space : ∀ j ∈ P.addresses, j < workCap) (separate : P.addresses.Nodup) :
    ∃ t states, run (prepare P wide).code input 46 (Phase.initial s) = some ⟨t,46⟩ ∧
      SuccessfulTrace (prepare P wide).code input (Phase.initial s) states ⟨t,46⟩ ∧
      tracePeakWords input states = footprint M ∧ Written P C S L right scratch t ∧
      Registers C.weighted S L.top t ∧
      (∀ j, j ∉ P.addresses → t.data[j]? = s.data[j]?) := by
  let I := image s
  let orig := writeOps P.writes
  let mid := eval orig I
  let address := P.last
  let arithmetic := calculate wide
  let cod := orig ++ arithmetic ++ writeOps [(address,9)]
  have split := List.nodup_cons.mp separate
  have lastRoom : address.val < workCap := space _ (.head _)
  have noFourteen : ∀ pair ∈ P.writes, pair.2 ≠ 14 := by
    intro p belongs
    simp only [Ports.writes,List.mem_cons,List.not_mem_nil, or_false] at belongs
    rcases belongs with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst p <;> intro bad <;> have same := congrArg Fin.val bad <;> simp at same <;> omega
  have origRoom : ∀ row ∈ P.writes, row.1.val < workCap := fun row found =>
    space _ (.tail _ (List.mem_map.mpr ⟨row,found,rfl⟩))
  have ord : I.reg 7+6400*I.reg 0+2500 = C.ordinary.base := by
    change (image s).reg 7+6400*(image s).reg 0+2500 = C.ordinary.base
    rw [args.third,args.count,← C.adjacent,← C.weighted.upperEnd]
    rw [Nat.add_assoc]
    congr 1
    change 6400*n+2500 = sliceWords (4*n+1)
    unfold sliceWords
    omega
  have calcSafe : mid.reg 7+6400*mid.reg 0+2500 < 2^bits := by
    rw [write_regs _ _ (show (7 : Fin 15) ≠ 14 by decide),write_regs _ _ (show (0 : Fin 15) ≠ 14 by decide),ord]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) C.ordinary.fits) word
  have allFits : ∀ (as bs : List (Op bits)) (J : Image),
      Fits workCap as J → Fits workCap bs (eval as J) → Fits workCap (as ++ bs) J := by
    intro as
    induction as with
    | nil => intro bs J _ rest; exact rest
    | cons a as ih =>
      intro bs J h rest
      exact ⟨h.1,ih bs _ h.2 rest⟩
  have fit : Fits workCap cod I := allFits orig _ I (write_fits _ _ origRoom)
    (allFits arithmetic _ mid (calc_fits wide mid calcSafe) (write_fits _ _ (by
      intro pr h
      simp only [List.mem_singleton] at h
      subst pr
      exact lastRoom)))
  obtain ⟨t,ran,evaluated⟩ := run_ops input s cod fit
  have work : cod.length+1 = 46 := rfl
  have executed : run (prepare P wide).code input 46 (Phase.initial s) = some ⟨t,46⟩ := by
    rw [work] at ran
    exact ran
  obtain ⟨states,trace⟩ := run_has_successfulTrace executed
  have evalCod : eval cod I = eval (writeOps [(address,9)]) (eval arithmetic mid) := by
    simp only [cod,eval,List.foldl_append,mid]
  have cellWrite (p : Word bits × Fin 15) (found : p ∈ P.writes) :
      atCell t.data p.1.val (I.reg p.2) := by
    change (image t).cell p.1.val = _
    rw [evaluated,evalCod,write_frame]
    · rw [calc_frame]
      exact write_value _ _ split.2 noFourteen found
    · simp only [List.map_cons,List.map_nil,List.mem_singleton]
      intro eq
      exact split.1 (eq ▸ List.mem_map_of_mem found)
  have ordAt : atCell t.data address.val C.ordinary.base := by
    change (image t).cell address.val = _
    rw [evaluated,evalCod,write_value _ _ (by simp) (by simp) (List.mem_singleton_self _),calc_reg]
    exact congrArg some ((by
      rw [write_regs _ _ (show (7 : Fin 15) ≠ 14 by decide),write_regs _ _ (show (0 : Fin 15) ≠ 14 by decide)]
      exact ord) : mid.reg 7+6400*mid.reg 0+2500 = C.ordinary.base)
  have rkeep (r : Fin 15) (h : r.val < 9) : (image t).reg r = I.reg r := by
    rw [evaluated,evalCod,write_regs _ _ (by intro eq; subst r; contradiction)]
    rw [RamLayoutStraight.eval_reg_eq arithmetic mid r]
    · exact write_regs _ _ (by intro eq; subst r; contradiction)
    · intro bad
      have n9 : r ≠ 9 := by intro eq; subst r; contradiction
      have n10 : r ≠ 10 := by intro eq; subst r; contradiction
      simp [arithmetic,calculate,List.replicate_succ,Op.destination,n9,n10] at bad
  have frame (j : Nat) (away : j ∉ P.addresses) : t.data[j]? = s.data[j]? := by
    apply Option.map_injective (f := Fin.val) (fun a b eq => Fin.ext eq)
    change (image t).cell j = I.cell j
    rw [evaluated,evalCod,write_frame,calc_frame,write_frame]
    · exact fun h => away (.tail _ h)
    · simp only [List.map_cons,List.map_nil,List.mem_singleton]
      intro same
      exact away (same ▸ .head _)
  refine ⟨t,states,executed,trace,trace.peak_eq,?_,args.keep (fun r h _ => rkeep r h),frame⟩
  refine ⟨⟨?_,?_,ordAt⟩,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · exact args.count ▸ cellWrite (A.args,0) (by simp [Ports.writes])
  · exact args.records ▸ cellWrite (wOff A.args P.argsFit 1 (by decide),2) (by simp [Ports.writes])
  · exact values.first ▸ cellWrite (P.query,1) (by simp [Ports.writes])
  · exact records.symm ▸ args.records ▸ cellWrite (wOff P.query P.queryFit 2 (by decide),2) (by simp [Ports.writes])
  · exact values.drop ▸ cellWrite (wOff P.query P.queryFit 3 (by decide),10) (by simp [Ports.writes])
  · exact values.occurrence ▸ cellWrite (wOff P.query P.queryFit 4 (by decide),11) (by simp [Ports.writes])
  · exact args.ceiling ▸ cellWrite (wOff P.query P.queryFit 5 (by decide),8) (by simp [Ports.writes])
  · exact values.bases ▸ cellWrite (wOff P.query P.queryFit 6 (by decide),12) (by simp [Ports.writes])
  · exact values.second ▸ cellWrite (wOff P.query P.queryFit 1 (by decide),9) (by simp [Ports.writes])
  · exact values.drop ▸ cellWrite (D.drop,10) (by simp [Ports.writes])
  · exact values.occurrence ▸ cellWrite (D.occurrence,11) (by simp [Ports.writes])
  · exact values.scratchPtr ▸ cellWrite (P.treeScratch,13) (by simp [Ports.writes])
  · exact values.scratchPtr ▸ cellWrite (P.readScratch,13) (by simp [Ports.writes])


open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open ExitMap.Retention (RankBound)
open RamEndpointRows (Banks)
open RamCanonicalDrops (PackedDrops)
open RamQuotientResident (Packed Native Prepared packedSpans spans safeAddress)

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : ForestDictionary.Rows H} {order : Array (Vertex H)} {orderSize : order.size = H.vertexCount}
variable {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
variable {r : OrderedReaderResult p order orderSize rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}
variable (B : ActualBuiltBank H p order orderSize rank large r entryRank rankArc flat bits endpoints)
local notation "F" => B.bundle.F
local notation "N" => Occurrence.ActualBuiltBank.numbering B
local notation "O" => Occurrence.ActualBuiltBank.occurrenceForest B

theorem keep_occurrence {n : Nat} {tree : Occurrence.Forest n} {base : Nat}
    {x y : Array (Word bits)} (rows : Occurrence.Scan.PackedTree tree base x)
    (frame : ∀ j < 16*n+4, y[base+j]? = x[base+j]?) :
    Occurrence.Scan.PackedTree tree base y := by
  intro v
  obtain ⟨words,old,exactRows⟩ := rows v
  let j := 4*v.id.val
  have fit := v.id.isLt
  have w (k : Nat) (hk : k < 4) (val : Nat) (oldVal : atCell x (base+j+k) val) :
      atCell y (base+j+k) val := by
    unfold atCell
    rw [Nat.add_assoc,frame (j+k) (by unfold j; omega),← Nat.add_assoc]
    exact oldVal
  refine ⟨words,⟨?_,w 1 (by decide) _ old.kind,w 2 (by decide) _ old.lo,w 3 (by decide) _ old.hi⟩,exactRows⟩
  simpa only [Nat.add_zero] using w 0 (by decide) _ (by simpa only [Nat.add_zero] using old.parent)

/-- The reserved header cells and reader layouts agree on the addresses
of the source rows, scratch space and published directories. -/
structure LinkedPorts {A : Addresses bits} {D : Pointers bits} (P : Ports A D)
    (C : Windows n workCap) {tree : JumpForest} (L : RamQuotientReader.Layout tree bits workCap)
    (K : Banks n workCap) (S : Sources n C.weighted.base) : Prop where
  query : P.query = L.recognition.descriptor
  treeScratch : P.treeScratch = L.recognition.search.ptr
  readScratch : P.readScratch = L.read.reads.scratchPtr
  records : S.records = K.records
  drops : S.drops = K.rows
  dirSources : ∀ j ∈ [A.args.val,D.drop.val,D.occurrence.val],
    j ∉ A.weighted.addresses ∧ j ≠ A.tree.val ∧ j < C.weighted.base
  dirPointers : ∀ j ∈ A.weighted.addresses++[A.tree.val],
    (j < L.read.drops.directory ∨ L.read.drops.directory+9 ≤ j) ∧
    (j < L.read.reads.directory ∨ L.read.reads.directory+9 ≤ j)

def linkedBuild {A : Addresses bits} {D : Pointers bits} (P : Ports A D)
    (n : Nat) (wide : 2500 < 2^bits) (fitD : sliceWords n < 2^bits)
    (fitO : sliceWords (4*n+1) < 2^bits) (fitT : RamPairTreeBuild.arenaWords n ≤ 2^bits) :
    Program M :=
  let header := prepare (hi := hi) (hw := hw) P wide
  join header.code (RamQuotientDirectory.build n (Nat.lt_trans (by decide : 28 < 2500) wide) fitD fitO fitT A D) header.haltPC header.haltFits

/-- Write the headers and immediately run the resident constructor.
The source rows survive the writes and supply the exact native inputs. -/
theorem run_linkedBuild {A : Addresses bits} {D : Pointers bits} (P : Ports A D)
    (C : Windows (F).size workCap) (L : RamQuotientReader.Layout (F) bits workCap) (K : Banks (F).size workCap)
    (located : RamQuotientResident.Layout C A L K (N).positive)
    (S : Sources (F).size C.weighted.base) (loc : RamQuotientWindows.Located C A S)
    (links : LinkedPorts P C L K S)
    (wide : 2500 < 2^bits) (word : workCap < 2^bits)
    (fitD : sliceWords (F).size < 2^bits) (fitO : sliceWords (4*(F).size+1) < 2^bits)
    (input : Input M) (s : State M) {top bases : Nat}
    (bounds : ∀ v : Occurrence.Site (F).size, RankBound top ((O).entering v).2)
    (args : Registers C.weighted S top s)
    (values : Values ⟨K.left,L.read.drops.records,L.read.drops.directory,L.read.reads.directory,top,bases⟩
      K.right L.recognition.search.board.scratch.base s)
    (space : ∀ j ∈ P.addresses, j < workCap) (separate : P.addresses.Nodup)
    (packed : Packed B L K top bases s)
    (occ : Occurrence.Scan.PackedTree (O) S.occurrence s.data)
    (nativeKeep : ∀ a ∈ packedSpans B L K bases, ∀ k < a.2, a.1+k ∉ P.addresses)
    (occKeep : ∀ k < 16*(F).size+4, S.occurrence+k ∉ P.addresses)
    (rawSeparate : ∀ j ∈ A.weighted.addresses, j < S.records ∨ S.records+3*(F).size ≤ j)
    (dirLoc : Located C A D L.read.drops.directory L.read.reads.directory)
    (safe : ∀ a ∈ spans B L K bases, ∀ j < a.2,
      safeAddress B C A L.read.drops.directory L.read.reads.directory (a.1+j))
    (countSafe : safeAddress B C A L.read.drops.directory L.read.reads.directory A.args.val) :
    let small : 16 < 2^bits := by omega
    let fitT : RamPairTreeBuild.arenaWords (F).size ≤ 2^bits :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) C.ordinary.fits) hw
    ∃ t work states, work ≤ 11100200*((F).size*OracleContract.L (F).size)+46 ∧
      run (linkedBuild P (F).size wide fitD fitO fitT) input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (linkedBuild P (F).size wide fitD fitO fitT) input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ Prepared B C A L K small fitD fitO top bases t := by
  intro small fitT
  let fields : RamQuotientHitArgs.Meta :=
    ⟨K.left,L.read.drops.records,L.read.drops.directory,L.read.reads.directory,top,bases⟩
  have recs : fields.dropRecords = S.records := located.dropRecords.trans links.records.symm
  obtain ⟨a,_,runA,_,_,header,regA,frame⟩ :=
    run_prepare P C S fields input s word wide args recs values space separate
  have aPacked := packed.keep B (fun a member k hk => frame _ (nativeKeep a member k hk))
  have occRows := keep_occurrence occ (fun j hj => frame _ (occKeep j hj))
  have dropWords : K.rows+5*(F).size ≤ a.data.size := by rw [a.data_size]; exact K.fits
  let bank : Banks (F).size a.data.size :=
    ⟨K.descriptor,K.records,K.left,K.right,K.rows,K.descriptorBefore,K.recordsBefore,K.leftBefore,K.rightBefore,dropWords⟩
  have source : RamQuotientSeed.NativeRows (N) (O) S a.data :=
    ⟨links.records.symm ▸ aPacked.keys.records,⟨bank,links.drops.symm,
      ⟨fun v => by
        obtain ⟨bl,br,dl,dr,w⟩ := aPacked.drops.row v
        exact ⟨bl,br,dl,dr,w⟩⟩⟩,occRows⟩
  have rightKey := header.rightKey
  rw [links.query] at rightKey
  have treeScratch := header.treeScratch
  rw [links.treeScratch] at treeScratch
  have readScratch := header.readScratch
  rw [links.readScratch,← L.sameBoard] at readScratch
  have query := header.query
  rw [links.query] at query
  have native : Native B L K top bases a :=
    ⟨aPacked,query.leftKeys,rightKey,treeScratch,readScratch⟩
  have directory : Header C A D L.read.drops.directory L.read.reads.directory a.data :=
    ⟨header.drop,header.occurrence,links.dirSources,links.dirPointers⟩
  have wider : 28 < 2^bits := by omega
  obtain ⟨b,w,_,bounded,runB,_,_,prepared⟩ :=
    RamQuotientResident.run_build B C A D L K located S loc wider word fitD fitO input a bounds regA source
      header.saved rawSeparate dirLoc directory native query safe countSafe
  let suffix := RamQuotientDirectory.build (hi := hi) (hw := hw) (F).size wider fitD fitO fitT A D
  have positive : 0 < suffix.size := by
    let first := RamQuotientWindows.build (hi := hi) (hw := hw) (F).size (by omega) fitD fitO fitT A
    let last := RamQuotientDirectory.publish (hi := hi) (hw := hw) wider A D
    change 0 < (join first last.code _ _).size
    unfold join
    rw [Array.size_append,Array.size_set,Array.size_map]
    have := last.haltFits
    omega
  obtain ⟨t,states,_,memory,ran,trace,peak⟩ :=
    run_linked_pair (prepare P wide) suffix positive runA runB
  exact ⟨t,46+w,states,by omega,ran,trace,peak,prepared.withRegisters B memory⟩

end PaperB.StaticLookup.RamQuotientHeader
