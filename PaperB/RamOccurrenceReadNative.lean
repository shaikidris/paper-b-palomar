module

public import PaperB.RamOccurrenceRead
public import PaperB.ExitSealedBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Occurrence.RamRead

open Machine (Word)
open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open ExitMap
open ExitMap.Retention (RankBound Width encodeInterval rankBound_mono)
open ExitMap.SealedPriorBase (BaseBound BaseView Placed placed_slot_word)
open BuiltExit (zero)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords)
open RamQuotientSeed (image opsPhase run_ops)
open RamLadder (atCell)
open RamEndpointRows (Banks)
open RamDropSlots (KeyColumns)
open RamDecodeDrops (regEq memory_eq)
open _root_.EX24.PreStep (boundedJumpParent)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : PaperB.ForestDictionary.Rows H} {data : Array (Vertex H)}
variable {size_data : data.size = H.vertexCount} {rank : Vertex H → Nat}
variable {large : 3 ≤ H.vertexCount}
variable {r : PaperB.OrderedReaderResult p data size_data rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}
local notation "G" => buildProperLossForest H rank

variable (B : ActualBuiltBank H p data size_data rank large r entryRank rankArc flat bits endpoints)
local notation "J" => B.bundle.F
local notation "O" => ActualBuiltBank.occurrenceForest B
local notation "D" => ActualBuiltBank.numbering B

/-- One word bank contains the sealed bases of the same sweep that
produced the occurrence maps. Both slots for this target are read-only. -/
structure SealedTarget (L : Layout (J).size bits workCap) (top : Nat) (s : State M)
    (y : Vertex H) (address : Nat) : Prop where
  bank : ∃ (width : Width bits top) (bound : BaseBound top B.bases.data)
      (view : BaseView B.bases.data.size s.data.size),
    Placed width B.bases.data bound s.data view ∧ address = view.start+6*y.val
  apart : L.board.Separate address 6

private theorem encode_congr (width : Retention.TagsFit bits) {x y : Interval}
    (a : RankBound (2^bits) x) (b : RankBound (2^bits) y) (same : x = y) (j : Fin 3) :
    encodeInterval width x a j = encodeInterval width y b j := by
  subst y
  rfl

private theorem encodedFields (width : Retention.TagsFit bits)
    (I : Interval) (bounded : RankBound (2^bits) I) :
    (encodeInterval width I bounded 0).val = RamBase.kind I ∧
    (encodeInterval width I bounded 1).val = RamBase.payload false I ∧
    (encodeInterval width I bounded 2).val = RamBase.payload true I := by
  cases I <;> exact ⟨rfl, rfl, rfl⟩

private theorem SealedTarget.slot {L : Layout (J).size bits workCap} {top address : Nat}
    {s : State M} {y : Vertex H} (base : SealedTarget B L top s y address) (k : Fin 2) :
    BaseAt L s.data address (k.val+1) (Two.get (B.model.wantBase y) k) ∧
      RankBound top (Two.get (B.model.wantBase y) k) := by
  rcases base.bank with ⟨width, bound, view, placed, row⟩
  let v : Fin B.bases.data.size := ⟨y.val, by rw [B.bases.size_data]; exact y.isLt⟩
  have seed : (B.bases.data[v.val]'v.isLt).getD zero = B.model.wantBase y := by
    have source := B.bases_exact y
    change B.bases.data[v.val]'v.isLt = some (B.model.wantBase y) at source
    rw [source]
    rfl
  have rankAt : RankBound top (Two.get ((B.bases.data[v.val]'v.isLt).getD zero) k) := by
    rcases Retention.fin2_cases k with rfl | rfl
    · exact (bound v).1
    · exact (bound v).2
  let I := Two.get (B.model.wantBase y) k
  have eq : Two.get ((B.bases.data[v.val]'v.isLt).getD zero) k = I :=
    congrArg (fun a => Two.get a k) seed
  have bounded : RankBound top I := eq ▸ rankAt
  have read (j : Fin 3) : atCell s.data (address+3*k.val+j.val)
      (encodeInterval width.tags I (rankBound_mono width.ranks bounded) j).val := by
    have value := placed_slot_word width B.bases.data bound s.data view placed v k j
      (rankBound_mono width.ranks rankAt)
    have targetAddress : address+3*k.val+j.val = view.start+(6*v.val+(3*k.val+j.val)) := by
      change address+3*k.val+j.val = view.start+(6*y.val+(3*k.val+j.val))
      rw [row]
      omega
    unfold atCell
    rw [targetAddress, Array.getElem?_eq_getElem (by
      have hr := view.fits
      have hv := v.isLt
      have hk := k.isLt
      have hj := j.isLt
      omega)]
    change some (_ : Nat) = some _
    apply congrArg some
    exact (congrArg Fin.val value).trans (congrArg Fin.val
      (encode_congr width.tags (rankBound_mono width.ranks rankAt)
        (rankBound_mono width.ranks bounded) eq j))
  have fields := encodedFields width.tags I (rankBound_mono width.ranks bounded)
  have words : RamBase.WordsAt s.data (address+3*k.val) I :=
    ⟨fields.1 ▸ read 0, fields.2.1 ▸ read 1, fields.2.2 ▸ read 2⟩
  refine ⟨?_, bounded⟩
  unfold BaseAt
  rw [ite_eq_right (by omega : k.val+1 ≠ 0), Nat.add_sub_cancel]
  refine ⟨?_, by have := k.isLt; omega, base.apart, words⟩
  have cap := Nat.le_trans view.fits (Nat.le_of_eq s.data_size)
  change view.start + 6*B.bases.data.size ≤ workCap at cap
  have vfit := v.isLt
  change y.val < B.bases.data.size at vfit
  omega

private def restoreBaseRow : Phase M := opsPhase [.copy 2 13]

/-- Connect the native site selector, both weighted traversals and the
sealed base to the reference interval for the given starting endpoint. -/
def native {n : Nat} (L : Layout n bits workCap) (wide : 16 < 2^bits)
    (word : workCap < 2^bits) : Phase M :=
  (RamTarget.select (Nat.lt_trans (by decide : 2 < 16) wide)).link (restoreBaseRow.link (phase L wide word))

theorem run_native (L : Layout (J).size bits workCap) (wide : 16 < 2^bits)
    (word : workCap < 2^bits) (fit : sliceWords (4*(J).size+1) < 2^bits)
    (input : Input M) (s : State M) {top address : Nat}
    (ranks : ∀ z, RankBound top ((O).entering z).2) (ready : Ready L (O) wide fit top s)
    (K : Banks (J).size workCap) (keys : KeyColumns (D) K s.data)
    (a c : Fin (J).size) {A C : CutPair H} {y : Vertex H} (j : Fin 2)
    (ha : (G).nodeKey? ((D).image a) = some A)
    (hc : (G).nodeKey? ((D).image c) = some C)
    (target : (D).image c = (G).label y)
    (path : IsForestAncestor (boundedJumpParent B.decoded.valid) a c)
    (decoded : RamDecodeDrops.Result (D) (B.model.endpoint A j) a c ((image s).reg 0))
    (row : (image s).reg 2 = c.val) (name : (image s).reg 3 = (B.model.endpoint A j).val+1)
    (left : (image s).reg 4 = K.left) (zeroReg : (image s).reg 5 = 0)
    (siteFit : 4*(J).size+1 ≤ 2^bits)
    (start : (image s).reg 10 = (Site.endpoint a j).id.val)
    (atTop : (image s).reg 8 = top) (atDir : (image s).reg 9 = L.directory)
    (baseAddress : (image s).reg 13 = address) (bases : SealedTarget B L top s y address) :
    ∃ t work states, work ≤ 1458 ∧
      run (native L wide word).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (native L wide word).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ L.board.Frame s.data t.data ∧
      (image t).reg 0 = Weights.encode false top (Two.get (B.model.ref A y) j) ∧
      (image t).reg 1 = Weights.encode true top (Two.get (B.model.ref A y) j) := by
  obtain ⟨v, wv, cv, rv, stable, memV, site, P, siteAt, occurrence, spec⟩ :=
    RamTarget.run_native (by omega) input s B K keys a c j ha hc target path decoded
      row name left zeroReg siteFit
  let op : RamLayoutStraight.Op bits := .copy 2 13
  have safe : RamLayoutStraight.Fits workCap [op] (image v) := ⟨trivial, trivial⟩
  obtain ⟨u, ru, same⟩ := run_ops input v [op] safe
  have restore : run (restoreBaseRow (hi := hi) (hw := hw)).code input 2 (Phase.initial v) =
      some ⟨u, 2⟩ := ru
  have mem : u.data = s.data := (memory_eq same (fun _ => rfl)).trans memV
  have kept (z : Fin 15) (other : z ≠ 2) : (image u).reg z = (image v).reg z := by
    rw [same]
    simp [RamLayoutStraight.eval, RamLayoutStraight.Op.eval, RamLayoutStraight.Image.setReg, op, other]
  have argRow : (image u).reg 2 = address := by
    rw [same]
    exact (stable 13 (by decide) (by decide) (by decide)).trans baseAddress
  obtain ⟨Q, base, rankQ, result⟩ :
      ∃ Q, BaseAt L u.data address ((image u).reg 12) Q ∧ RankBound top Q ∧
        Two.get (B.model.ref A y) j = P.join Q := by
    rw [mem, kept 12 (by decide)]
    by_cases retained : (image s).reg 0 = 0
    · rw [ite_eq_left retained] at spec
      obtain ⟨k, _, slot, value⟩ := spec
      rw [slot]
      exact ⟨_, (bases.slot B k).1, (bases.slot B k).2, value⟩
    · rw [ite_eq_right retained] at spec
      obtain ⟨_, slot, value⟩ := spec
      rw [slot]
      exact ⟨.empty, rfl, trivial, by rwa [Interval.join_empty]⟩
  have readyU : Ready L (O) wide fit top u := by
    -- The selector and the register copy write no arena words.
    exact ⟨by rw [mem]; exact ready.lower, by rw [mem]; exact ready.upper,
      by rw [mem]; exact ready.lowAt, by rw [mem]; exact ready.highAt,
      by rw [mem]; exact ready.scratchAt, by rw [mem]; exact ready.directory⟩
  obtain ⟨t, wt, _, ct, rt, _, _, frame, lo, up⟩ := run_phase L wide word fit input u ranks readyU
    occurrence base rankQ
    ((kept 10 (by decide)).trans ((stable 10 (by decide) (by decide) (by decide)).trans start))
    ((kept 11 (by decide)).trans siteAt) argRow rfl
    ((kept 8 (by decide)).trans ((stable 8 (by decide) (by decide) (by decide)).trans atTop))
    ((kept 9 (by decide)).trans ((stable 9 (by decide) (by decide) (by decide)).trans atDir))
  obtain ⟨q, _, regsQ, memQ, runQ, _, _⟩ := run_linked_pair restoreBaseRow (phase L wide word).code
    (Nat.zero_lt_of_lt (phase L wide word).haltFits) restore rt
  let reader : Phase M :=
    (restoreBaseRow (hi := hi) (hw := hw)).link (phase (hi := hi) (hw := hw) L wide word)
  obtain ⟨out, states, regs, dataOut, ran, trace, peak⟩ :=
    run_linked_pair (RamTarget.select (by omega : 2 < 2^bits)) reader.code
      (Nat.zero_lt_of_lt reader.haltFits) rv runQ
  rw [result]
  refine ⟨out, wv+(2+wt), states, by omega, ran, trace, peak, ?_,
    (regEq (regs.trans regsQ) 0).trans lo, (regEq (regs.trans regsQ) 1).trans up⟩
  rw [dataOut, memQ]
  intro i outside
  rw [frame i outside, mem]

end PaperB.StaticLookup.Occurrence.RamRead
