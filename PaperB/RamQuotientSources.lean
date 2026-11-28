module

public import PaperB.RamForestDropColumns
public import PaperB.RamOccurrenceScan
public import PaperB.RamQuotientHeader
public import PaperB.RamRegisterTrace

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamQuotientSources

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
local notation "Small" => layout bits inputCap workCap hi hw

def smallInput (input : Input M) : Input Small := ⟨input.words,input.size_eq⟩

def smallState (s : State M) : State Small :=
  ⟨s.regs.extract 0 15,s.data,s.pc,by
    rw [Array.size_extract,s.regs_size]
    rfl,s.data_size⟩

theorem reg_small (s : State M) (i : Fin 15) :
    reg (smallState s) i = reg s (liftReg i) := by
  have same := Array.getElem?_extract (xs := s.regs) (start := 0) (stop := 15) (i := i.val)
  have shape : s.regs.size = 16 := s.regs_size
  rw [shape,Nat.min_eq_left (by decide : 15 ≤ 16),Nat.sub_zero,ite_eq_left i.isLt,Nat.zero_add] at same
  change (s.regs.extract 0 15)[i.val]? = s.regs[i.val]? at same
  rw [Array.getElem?_eq_getElem (by rw [Array.size_extract,s.regs_size]; exact i.isLt),
    Array.getElem?_eq_getElem (by rw [shape]; have := i.isLt; omega)] at same
  exact Option.some.inj same

private def registers : ArenaMap Small M := liftReg

def embedded (p : Phase Small) : Phase M where
  code := embedProgram registers p.code
  haltPC := p.haltPC
  haltFits := by rw [size_embedProgram]; exact p.haltFits
  haltAt := by rw [getElem?_embedProgram,p.haltAt]; rfl
  uniqueHalt := by
    intro i found
    rw [getElem?_embedProgram] at found
    cases e : p.code[i]? with
    | none => simp [e] at found
    | some op =>
      rw [e,Option.map_some] at found
      have same : op = .halt := by cases op <;> cases found <;> rfl
      exact p.uniqueHalt i (same ▸ e)

theorem run_embedded (input : Input M) (s : State M) (p : Phase Small)
    {t : State Small} {work : Nat}
    (localRun : run p.code (smallInput input) work (Phase.initial (smallState s)) = some ⟨t,work⟩) :
    ∃ u, run (embedded p).code input work (Phase.initial s) = some ⟨u,work⟩ ∧ u.data = t.data := by
  have agree : ArenaAgreement registers (Phase.initial s) (Phase.initial (smallState s)) (Phase.initial s) :=
    ⟨rfl,rfl,fun i => reg_small s i,fun _ _ => rfl⟩
  obtain ⟨w,last,path,halt,cost⟩ := run_has_steps_then_halt localRun
  obtain ⟨_,u,steps,stop,rels⟩ := path.embedRegisterFramesWithStore_thenHalt (ρ := registers) (j := input) halt
    (fun eq => RamDataSliceAdapter.liftReg_inj eq) rfl agree
  have final := steps.halts stop
  rw [← cost] at final
  exact ⟨u,final,rels.data_eq.symm⟩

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

/-- The two stored endpoint columns determine the actual pair numbering. -/
theorem numbering_of_keys {valid : ValidJumpForest (Tree)}
    (d : Numbering H rank (Tree) valid) {data : Array (Word bits)}
    (same : NumberedColumns (N) data) (relative : NumberedColumns d data) : d = N := by
  have point (v : Fin (Tree).size) : d.image v = (N).image v := by
    have l := Option.some.inj ((relative.left v).symm.trans (same.left v))
    have rh := Option.some.inj ((relative.right v).symm.trans (same.right v))
    have enc := Prod.ext l rh
    change RetainedProperLoss.encodeBackPair (d.key v.val) =
      RetainedProperLoss.encodeBackPair ((N).key v.val) at enc
    rw [d.key_val,(N).key_val] at enc
    exact buildProperLossForest_nodeKey?_inj H rank
      ((RetainedProperLoss.encodeBackPair_eq_iff _ _).mp enc)
  have sameImage : d.image = (N).image := funext point
  generalize eq : N = numbering at sameImage ⊢
  cases d
  cases numbering
  cases sameImage
  rfl

/-- Run the occurrence scan and then fill the drop descriptor and rows.
Both stages operate on the same arena and read the already completed
forest and exit map banks. -/
def build (wide : 18 < 2^bits) (drop : Word bits) : Phase M :=
  (embedded (Occurrence.Scan.buildPhase wide)).link
    (embedded (RamForestDropColumns.append (Nat.lt_trans (by decide : 8 < 18) wide) drop))

/-- Prepare the two native source tables together. The decoded exit maps
and native loss-forest rows are read in place, and output writes are
restricted to the two new tables and the drop descriptor. -/
theorem run_build (wide : 18 < 2^bits) (drop : Word bits)
    (input : Input M) (raw : RawQuotientInput (smallInput input) H) (s : State M)
    (forest : ForestColumns H rank (Tree) s.data)
    (number : NumberedColumns (N) s.data)
    (R : Region bits s.data.size)
    (decoded : DecodedOccupied s.data R (Tree) B.ref B.wFit.tags B.live)
    (occ : Occurrence.Scan.Banks (Tree).size workCap) (records : occ.records = R.base.val)
    (countAt : (reg s (liftReg 1)).val = (Tree).size)
    (recordAt : (reg s (liftReg 11)).val = occ.records)
    (outputAt : (reg s (liftReg 14)).val = occ.output)
    (above : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ drop.val)
    (separate : drop.val+4+5*(Tree).size ≤ occ.output)
    (word : workCap < 2^bits) :
    let K := RamCanonicalDropPack.banks H.vertexCount H.arcCount (Tree).size drop.val workCap
      forest.occupied above (Nat.le_trans separate (by have := occ.fits; omega))
    ∃ t work states, work ≤ 426*(Tree).size+81 ∧
      run (build wide drop).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (build wide drop).code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧
      RamPairLabels.Columns (N) (ranksBase H.vertexCount H.arcCount) (labelsBase H.vertexCount H.arcCount) t.data ∧
      RamDropSlots.KeyColumns (N) K t.data ∧ RamDecodeDrops.Directory K t.data ∧
      PackedDrops (N) K t.data ∧ Occurrence.Scan.PackedTree (O) occ.output t.data ∧
      (∀ j, (j < drop.val ∨ drop.val+4+5*(Tree).size ≤ j) →
        (j < occ.output ∨ occ.row (Tree).size ≤ j) → t.data[j]? = s.data[j]?) := by
  intro K
  let small : 8 < 2^bits := Nat.lt_trans (by decide : 8 < 18) wide
  let Q : Phase Small := Occurrence.Scan.buildPhase wide
  let D : Phase Small := RamForestDropColumns.append small drop
  obtain ⟨oa,wa,_,boundA,runSA,_,_,rows,frameA⟩ :=
    Occurrence.Scan.run_from_actual wide (smallInput input) (smallState s) B R decoded occ records
      (by rw [reg_small]; exact countAt) (by rw [reg_small]; exact recordAt)
      (by rw [reg_small]; exact outputAt) (Nat.lt_of_le_of_lt occ.fits word)
  obtain ⟨a,runA,memA⟩ := run_embedded input s Q runSA
  have originalA (j : Nat) (h : j < occ.output) : a.data[j]? = s.data[j]? := by
    rw [memA,frameA j (.inl h)]
    rfl
  have posA : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ occ.output := by omega
  have colsA : ForestColumns H rank (Tree) a.data :=
    RamForestDropColumns.keepColumns forest (by rw [a.data_size,s.data_size])
      (fun j jh => originalA j (by omega))
  obtain ⟨db,wb,_,d,boundB,runSB,_,_,table,keys,header,frameB⟩ :=
    RamForestDropColumns.run_append small drop (smallInput input) raw (smallState a) colsA above
      (Nat.le_trans separate (by have := occ.fits; omega)) word
  obtain ⟨b,runB,memB⟩ := run_embedded input a D runSB
  obtain ⟨t,states,_,mem,ran,trace,peak⟩ :=
    run_linked_pair (embedded Q) (embedded D).code (Nat.zero_lt_of_lt (embedded D).haltFits) runA runB
  have same : t.data = db.data := mem.trans memB
  have finalFrame (j : Nat) (dSafe : j < drop.val ∨ drop.val+4+5*(Tree).size ≤ j)
      (oSafe : j < occ.output ∨ occ.row (Tree).size ≤ j) : t.data[j]? = s.data[j]? := by
    rw [same,frameB j dSafe]
    exact (congrArg (fun a => a[j]?) memA).trans (frameA j oSafe)
  have nativeFrame (j : Nat) (h : j < labelsBase H.vertexCount H.arcCount+H.vertexCount) :
      t.data[j]? = s.data[j]? := finalFrame j (.inl (by omega)) (.inl (by omega))
  have keysT : NumberedColumns d t.data := by rw [same]; exact keys
  have stable := number.keep forest.occupied nativeFrame
  have real : d = N := numbering_of_keys B d stable keysT
  have colsT := RamForestDropColumns.keepColumns forest
    (by rw [t.data_size,s.data_size]) nativeFrame
  have keyHeader : PackedHeader K t.data := by rw [same]; exact header
  have ⟨labels,keys,directory⟩ := RamForestDropColumns.reader_fields colsT above K.fits d keysT keyHeader
  have drops : PackedDrops d K t.data := by rw [same]; exact table
  have occT : Occurrence.Scan.PackedTree (O) occ.output t.data := by
    apply RamQuotientHeader.keep_occurrence rows
    intro j hj
    rw [same,frameB _ (.inr (by omega))]
    exact congrArg (fun a => a[occ.output+j]?) memA
  exact ⟨t,wa+wb,states,by omega,ran,trace,peak,real ▸ labels,real ▸ keys,directory,real ▸ drops,occT,finalFrame⟩

end PaperB.StaticLookup.RamQuotientSources
