module

public import PaperB.RamPairTape
public import PaperB.RamLinkedDropDecode

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace PaperB.StaticLookup.Occurrence.RamPair

open Machine (Word)
open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open ExitMap
open ExitMap.Retention (RankBound Width)
open ExitMap.SealedPriorBase (BaseBound BaseView Placed)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords)
open RamEndpointRows (Banks)
open RamDropSlots (KeyColumns)
open RamDecodeDrops (Directory Outside)
open RamCanonicalDrops (PackedDrops)
open RamLadder (atCell)
open RamPairTape (Tape)
open RamForestProgram.DepthSeek (Records)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Layout (F : JumpForest) (bits cap : Nat) where
  reads : RamRead.Layout F.size bits cap
  drops : RamDropControl.Layout bits cap F
  sameBoard : drops.board = reads.board
  tape : Tape reads.board
  dropKeys : Word bits

/-- Place query scratch above the read-only index. The constructor can
publish all of these addresses in the quotient directory. -/
structure Prefix {F : JumpForest} (L : Layout F bits workCap) (K : Banks F.size workCap) : Prop where
  lower : L.reads.lower.base+L.reads.lower.words ≤ L.reads.board.base.val
  upper : L.reads.upper.base+L.reads.upper.words ≤ L.reads.board.base.val
  lowPin : L.reads.lowPin.val < L.reads.board.base.val
  highPin : L.reads.highPin.val < L.reads.board.base.val
  scratch : L.reads.scratchPtr.val < L.reads.board.base.val
  readDir : L.reads.directory+9 ≤ L.reads.board.base.val
  dropWin : L.drops.window.base+L.drops.window.words ≤ L.reads.board.base.val
  dropRows : L.drops.records+3*F.size ≤ L.reads.board.base.val
  dropDir : L.drops.directory+9 ≤ L.reads.board.base.val
  dropPin : L.drops.pin.val < L.reads.board.base.val
  dropPtr : L.drops.ptr.val < L.reads.board.base.val
  keyDesc : K.descriptor+4 ≤ L.reads.board.base.val
  records : K.records+3*F.size ≤ L.reads.board.base.val
  left : K.left+F.size ≤ L.reads.board.base.val
  right : K.right+F.size ≤ L.reads.board.base.val
  rows : K.rows+5*F.size ≤ L.reads.board.base.val

theorem Prefix.decoderSafe {F : JumpForest} {L : Layout F bits workCap} {K : Banks F.size workCap}
    (p : Prefix L K) : RamDecodeDrops.Outside L.drops.board K := by
  rw [L.sameBoard]
  exact ⟨.inl p.keyDesc, .inl p.records, .inl p.left, .inl p.right, .inl p.rows⟩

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
local notation "O" => ActualBuiltBank.occurrenceForest B
local notation "D" => ActualBuiltBank.numbering B

/-- Certificates for the read-only data used by the decoder and both
interval calls. The sealed base view is the one produced by the sweep. -/
structure Resident (L : Layout (F) bits workCap) (K : Banks (F).size workCap)
    (wide : 16 < 2^bits) (fitD : sliceWords (F).size < 2^bits)
    (fitO : sliceWords (4*(F).size+1) < 2^bits)
    (top address : Nat) (y : Vertex H) (s : State M) : Prop where
  layout : Prefix L K
  read : RamRead.Ready L.reads (O) wide fitO top s
  drop : RamDropControl.Ready L.drops B.decoded.valid (D).positive wide fitD (F).size
    (RamDropWeightInputs.dropWeightAt (D)) s.data
  directory : Directory K s.data
  keys : KeyColumns (D) K s.data
  rows : PackedDrops (D) K s.data
  bases : ∃ (width : Width bits top) (bound : BaseBound top B.bases.data)
      (view : BaseView B.bases.data.size s.data.size),
    Placed width B.bases.data bound s.data view ∧ address = view.start+6*y.val ∧
      view.start+6*B.bases.data.size ≤ L.reads.board.base.val

theorem Resident.sealedTarget {L : Layout (F) bits workCap} {K : Banks (F).size workCap}
    {wide : 16 < 2^bits} {fitD : sliceWords (F).size < 2^bits}
    {fitO : sliceWords (4*(F).size+1) < 2^bits}
    {top address : Nat} {y : Vertex H} {s : State M}
    (resident : Resident B L K wide fitD fitO top address y s) :
    RamRead.SealedTarget B L.reads top s y address := by
  obtain ⟨width, bound, view, placed, row, stop⟩ := resident.bases
  refine ⟨⟨width, bound, view, placed, row⟩, .inl ?_⟩
  have yFits := y.isLt
  have count := B.bases.size_data
  omega

private theorem records_keep {num : Nat} {J : JumpForest} {base : Nat}
    {old new : Array (Word bits)} (size : new.size = old.size)
    (before : base+3*J.size ≤ num)
    (frame : ∀ i < num, new[i]? = old[i]?) (r : Records base J old) :
    Records base J new := by
  refine ⟨r.valid, by rw [size]; exact r.fit, ?_, ?_, ?_⟩
  · intro u fits
    rw [frame _ (by omega)]
    exact r.parent u fits
  · intro u fits
    rw [frame _ (by omega)]
    exact r.depth u fits
  · intro u fits
    rw [frame _ (by omega)]
    exact r.jump u fits

/-- Reuse all certificates after a RAM phase that preserves the prefix.
This charges no reads and does not extract an array in the program. -/
theorem Resident.keep {L : Layout (F) bits workCap} {K : Banks (F).size workCap}
    {wide : 16 < 2^bits} {fitD : sliceWords (F).size < 2^bits}
    {fitO : sliceWords (4*(F).size+1) < 2^bits}
    {top address : Nat} {y : Vertex H} {s t : State M}
    (resident : Resident B L K wide fitD fitO top address y s)
    (frame : ∀ i < L.reads.board.base.val, t.data[i]? = s.data[i]?) :
    Resident B L K wide fitD fitO top address y t := by
  let p := resident.layout
  have size : t.data.size = s.data.size := t.data_size.trans s.data_size.symm
  have cell {i w : Nat} (fits : i < L.reads.board.base.val) (h : atCell s.data i w) :=
    RamPairTape.cell_eq (frame i fits) h
  have slice (S : RamWeightedSlices.Slot workCap) (safe : S.base+S.words ≤ L.reads.board.base.val) :=
    S.viewFrame t.data_size s.data_size (fun _ lt => frame _ (by omega))
  have read : RamRead.Ready L.reads (O) wide fitO top t := by
    refine ⟨?_,?_,cell p.lowPin resident.read.lowAt,cell p.highPin resident.read.highAt,
      cell p.scratch resident.read.scratchAt,?_⟩
    · rw [slice L.reads.lower p.lower]; exact resident.read.lower
    · rw [slice L.reads.upper p.upper]; exact resident.read.upper
    · intro i
      exact cell (by have := p.readDir; have := i.isLt; omega) (resident.read.directory i)
  have drop : RamDropControl.Ready L.drops B.decoded.valid (D).positive wide fitD (F).size
      (RamDropWeightInputs.dropWeightAt (D)) t.data := by
    refine ⟨records_keep size p.dropRows frame resident.drop.rows, ?_,
      cell p.dropPin resident.drop.inputPtr, cell p.dropPtr resident.drop.dataPtr, ?_⟩
    · intro i
      exact cell (by have := p.dropDir; have := i.isLt; omega) (resident.drop.args i)
    · rw [slice L.drops.window p.dropWin]; exact resident.drop.index
  have directory : Directory K t.data := by
    have safe := p.keyDesc
    exact ⟨cell (by omega) resident.directory.records, cell (by omega) resident.directory.left,
      cell (by omega) resident.directory.right, cell (by omega) resident.directory.rows⟩
  have keys : KeyColumns (D) K t.data := by
    refine ⟨records_keep size p.records frame resident.keys.records, ?_, ?_⟩
    · intro i
      exact cell (by have := p.left; have := i.isLt; omega) (resident.keys.left i)
    · intro i
      exact cell (by have := p.right; have := i.isLt; omega) (resident.keys.right i)
  have rows : PackedDrops (D) K t.data := by
    constructor
    intro v
    let i := ((D).packed v).val
    have fit := ((D).packed v).isLt
    have safe := p.rows
    have stored := resident.rows.row v
    refine ⟨cell (by change K.rows+5*i < _; omega) stored.birthLeft,
      cell (by change K.rows+5*i+1 < _; omega) stored.birthRight,
      cell (by change K.rows+5*i+2 < _; omega) stored.dropLeft,
      cell (by change K.rows+5*i+3 < _; omega) stored.dropRight,
      cell (by change K.rows+5*i+4 < _; omega) stored.weight⟩
  refine ⟨p, read, drop, directory, keys, rows, ?_⟩
  obtain ⟨width, bound, view, placed, row, before⟩ := resident.bases
  let newView : BaseView B.bases.data.size t.data.size :=
    ⟨view.start, Nat.le_trans view.fits (Nat.le_of_eq size.symm)⟩
  refine ⟨width, bound, newView, ?_, row, before⟩
  intro j
  have unchanged := frame (view.start+j.val) (by have := j.isLt; omega)
  have oldFit : view.start+j.val < s.data.size := by
    have := view.fits
    have := j.isLt
    omega
  have newFit := Nat.lt_of_lt_of_le oldFit (Nat.le_of_eq size.symm)
  rw [Array.getElem?_eq_getElem newFit, Array.getElem?_eq_getElem oldFit] at unchanged
  exact (Option.some.inj unchanged).trans (placed j)

end PaperB.StaticLookup.Occurrence.RamPair
