module

public import PaperB.RamPairKey
public import PaperB.RamPairLabels
public import PaperB.RamPairKeyArgs

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace PaperB.StaticLookup.RamPairRecognize

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image)
open RamDecodeDrops (regEq)
open RamLadder (atCell)
open RamEndpointRows (Banks)
open RamCanonicalDrops (Numbering candidate candidate_hits_iff candidate_key)
open RamReadWindow (localInput)
open Occurrence.RamPairTape (Tape cell_eq)
open _root_.EX24.PreStep (boundedJumpParent)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Layout (bits cap : Nat) where
  search : RamPairCandidate.Layout bits cap
  tape : Tape search.board
  ranks : Nat
  labels : Nat
  descriptor : Word bits

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F}
local notation "G" => buildProperLossForest H rank
local notation "par" => boundedJumpParent valid
local notation "dep" => (fun v : Fin F.size => F.depthOf (Fin.val v))

/-- The physical frame needed to re-establish the candidate certificate
after saving the query and the target label just above the index. -/
structure BeforeBoard (L : Layout bits workCap) (K : Banks F.size workCap) : Prop where
  window : L.search.window.base+L.search.window.words ≤ L.search.board.base.val
  records : L.search.records+3*F.size ≤ L.search.board.base.val
  pin : L.search.pin.val < L.search.board.base.val
  ptr : L.search.ptr.val < L.search.board.base.val
  ranks : L.ranks+H.vertexCount ≤ L.search.board.base.val
  labels : L.labels+H.vertexCount ≤ L.search.board.base.val
  keysLeft : K.left+F.size ≤ L.search.board.base.val
  keysRight : K.right+F.size ≤ L.search.board.base.val
  desc : L.descriptor.val+2 ≤ L.search.board.base.val

structure Ready (D : Numbering H rank F valid) (L : Layout bits workCap)
    (K : Banks F.size workCap) (s : State M) where
  before : BeforeBoard (H := H) L K
  search : RamPairCandidate.Resident L.search valid D.positive s
  labels : RamPairLabels.Columns D L.ranks L.labels s.data
  keyLeft : ∀ v : Fin F.size, atCell s.data (K.left+v.val) (D.left v.val)
  keyRight : ∀ v : Fin F.size, atCell s.data (K.right+v.val) (D.right v.val)
  descLeft : atCell s.data L.descriptor.val K.left
  descRight : atCell s.data (L.descriptor.val+1) K.right

private def treeArgs {L : RamPairCandidate.Layout bits workCap} {positive : 0 < F.size}
    {data : Input (RamReadWindow.localLayout L.window L.board.scratch.slot hw)}
    (T : RamPairCandidate.Tables L valid positive data) : Fin 15 → Nat
  | 0 => T.banks.euler.metadata.source+T.length
  | 2 => T.firstBase
  | 3 => T.visitBase
  | 9 => T.header
  | 12 => T.banks.micro.base
  | 13 => T.banks.euler.control
  | 14 => T.banks.euler.metadata.source
  | _ => 0

def Initial (D : Numbering H rank F valid) (L : Layout bits workCap) {K : Banks F.size workCap}
    {s : State M} (R : Ready D L K s) : Prop :=
  ∀ i ∈ ([0,2,3,9,12,13,14] : List (Fin 15)), (image s).reg i = treeArgs R.search.tables i

private theorem local_eq {L : Layout bits workCap} {s t : State M} {K : Banks F.size workCap}
    (bounded : BeforeBoard (H := H) L K)
    (frame : ∀ j < L.search.board.base.val, t.data[j]? = s.data[j]?) :
    localInput L.search.window L.search.board.scratch.slot s =
      localInput L.search.window L.search.board.scratch.slot t := by
  have same := L.search.window.viewFrame t.data_size s.data_size (fun _ h =>
    frame _ (by have := bounded.window; omega))
  unfold localInput
  congr 1
  exact same.symm

private theorem treeArgs_cast {L : RamPairCandidate.Layout bits workCap}
    {positive : 0 < F.size}
    {X Y : Input (RamReadWindow.localLayout L.window L.board.scratch.slot hw)}
    (e : X = Y) (T : RamPairCandidate.Tables L valid positive X) (i : Fin 15) :
    treeArgs (e ▸ T) i = treeArgs T i := by
  subst Y
  rfl

theorem Ready.hold (D : Numbering H rank F valid) {L : Layout bits workCap} {K : Banks F.size workCap}
    {s t : State M} (R : Ready D L K s)
    (frame : ∀ j < L.search.board.base.val, t.data[j]? = s.data[j]?) :
    ∃ T : Ready D L K t, ∀ i, treeArgs T.search.tables i = treeArgs R.search.tables i := by
  let P := R.before
  have size := t.data_size.trans s.data_size.symm
  have c {i w : Nat} (bound : i < L.search.board.base.val) (h : atCell s.data i w) :=
    cell_eq (frame i bound) h
  have rows : RamForestProgram.DepthSeek.Records L.search.records F t.data := by
    refine ⟨R.search.rows.valid, by rw [size]; exact R.search.rows.fit, ?_, ?_, ?_⟩
    · intro v limit
      rw [frame _ (by have := P.records; omega)]
      exact R.search.rows.parent v limit
    · intro v limit
      rw [frame _ (by have := P.records; omega)]
      exact R.search.rows.depth v limit
    · intro v limit
      rw [frame _ (by have := P.records; omega)]
      exact R.search.rows.jump v limit
  let h := local_eq P frame
  let tables : RamPairCandidate.Tables L.search valid D.positive
      (localInput L.search.window L.search.board.scratch.slot t) := h ▸ R.search.tables
  let stable : Ready D L K t :=
    ⟨P, ⟨tables, rows, R.search.recordSafe, c P.pin R.search.readPtr, c P.ptr R.search.scratchPtr⟩,
      R.labels.keep size (fun _ fits => frame _ (by have := P.ranks; omega))
        (fun _ fits => frame _ (by have := P.labels; omega)),
      (fun v => c (by have := P.keysLeft; have := v.isLt; omega) (R.keyLeft v)),
      (fun v => c (by have := P.keysRight; have := v.isLt; omega) (R.keyRight v)),
      c (by have := P.desc; omega) R.descLeft, c (by have := P.desc; omega) R.descRight⟩
  refine ⟨stable, ?_⟩
  intro i
  change treeArgs (h ▸ R.search.tables) i = treeArgs R.search.tables i
  exact treeArgs_cast h R.search.tables i

private def pieces (L : Layout bits workCap) (wide : 16 < 2^bits) (word : workCap < 2^bits) :
    List (Phase M) :=
  [RamPairKeyArgs.save L.tape word, RamPairLabels.phase, RamPairKeyArgs.saveLabel L.tape word,
   RamPairCandidate.phase L.search wide word,
   RamPairKeyArgs.keys (Nat.lt_trans (by decide : 1 < 16) wide) L.tape word L.descriptor,
   RamPairKey.phase]

private def linked : List (Phase M) → Phase M
  | [] => Phase.ofLast #[.halt] 0 rfl rfl rfl
  | p :: ps => p.link (linked ps)

private theorem linked_code (ps : List (Phase M)) : (linked ps).code = pipeline ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change join p.code (linked ps).code p.haltPC p.haltFits = _
    rw [ih]
    rfl

/-- From original quotient IDs, return a recognized pair row or zero.
The original request and target's physical label remain in the tape. -/
def phase (L : Layout bits workCap) (wide : 16 < 2^bits) (word : workCap < 2^bits) : Phase M :=
  linked (pieces L wide word)

structure Outcome (D : Numbering H rank F valid) (A : CutPair H) (y : Fin H.vertexCount)
    (c : Fin F.size) (w : Nat) : Prop where
  miss : w = 0 ↔ ¬ H.ProperLoss A y
  hit : 0 < w → ∃ e : Fin F.size, w = e.val ∧ (G).nodeKey? (D.image e) = some A ∧
    IsForestAncestor par e c

private theorem outcome (D : Numbering H rank F valid) (Q : TreeLookups par dep)
    (rankArc : ∀ u v, H.HasQuotientArc u v → rank u < rank v)
    (distinct : Function.Injective rank) (flat : H.IsFlat)
    {A : CutPair H} (ordered : A.fst < A.snd) {u y : Fin H.vertexCount} {a c : Fin F.size}
    (au : D.image a = (G).label u) (cy : D.image c = (G).label y)
    (member : A.Mem u) (latest : ∀ v, A.Mem v → rank v ≤ rank u) :
    Outcome D A y c (RamPairCandidate.resultCode (RamPairKey.accepted D A (candidate Q a c))) := by
  let result := RamPairKey.accepted D A (candidate Q a c)
  have loss := candidate_hits_iff D Q rankArc distinct flat au cy ordered member latest
  have existence : (∃ e, result = some e) ↔ H.ProperLoss A y := by
    constructor
    · rintro ⟨e, atE⟩
      obtain ⟨candidateAt, keyAt⟩ := (RamPairKey.accepted_some_iff D A (candidate Q a c) e).mp atE
      have key := candidate_key D Q au cy
      have lossSpec := pairAtTarget_eq_iff rankArc (fun _ _ eq => distinct eq) flat
        (D.canonicalLookups Q) (target := y) ordered member latest
      apply lossSpec.mp
      rw [← key, candidateAt]
      exact keyAt
    · intro proper
      obtain ⟨e, candidateAt, keyAt, _⟩ := loss.mpr proper
      exact ⟨e,(RamPairKey.accepted_some_iff D A (candidate Q a c) e).mpr ⟨candidateAt,keyAt⟩⟩
  change Outcome D A y c (RamPairCandidate.resultCode result)
  cases read : result with
  | none =>
    have absent : ¬ H.ProperLoss A y := by
      intro proper
      obtain ⟨e, eq⟩ := existence.mpr proper
      rw [read] at eq
      cases eq
    exact ⟨⟨fun _ => absent, fun _ => rfl⟩,fun h => (Nat.lt_irrefl 0 h).elim⟩
  | some e =>
    have atE := (RamPairKey.accepted_some_iff D A (candidate Q a c) e).mp read
    have positive := RamPairCandidate.candidate_positive D.positive Q atE.1
    have proper := existence.mp ⟨e,read⟩
    obtain ⟨f, candidateF, _, on⟩ := loss.mpr proper
    have eq : f = e := Option.some.inj (candidateF.symm.trans atE.1)
    refine ⟨?_, fun _ => ⟨e,rfl,?_,eq ▸ on⟩⟩
    · exact ⟨fun z => (Nat.ne_of_gt positive z).elim, fun notProper => (notProper proper).elim⟩
    · rw [← D.key_val]
      exact atE.2

theorem run_phase (D : Numbering H rank F valid) (L : Layout bits workCap) (K : Banks F.size workCap)
    (wide : 16 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (R : Ready D L K s) (setup : Initial D L R)
    (rankArc : ∀ u v, H.HasQuotientArc u v → rank u < rank v)
    (distinct : Function.Injective rank) (flat : H.IsFlat)
    (A : CutPair H) (ordered : A.fst < A.snd) (y : Fin H.vertexCount)
    (leftFits : H.vertexCount < 2^bits)
    (ranks : (image s).reg 4 = L.ranks) (labels : (image s).reg 5 = L.labels)
    (left : (image s).reg 6 = A.fst.val) (right : (image s).reg 7 = A.snd.val)
    (records : (image s).reg 8 = L.search.records) (target : (image s).reg 11 = y.val) :
    ∃ t work states c, work ≤ 1095 ∧
      run (phase L wide word).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (phase L wide word).code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ L.tape.Frame s.data t.data ∧
      RamPairKeyArgs.Request L.tape t.data A.fst.val A.snd.val y.val ∧
      atCell t.data (L.tape.start+3) c.val ∧ D.image c = (G).label y ∧
      Outcome D A y c ((image t).reg 0) := by
  let verySmall := Nat.lt_trans (by decide : 1 < 16) wide
  let Q := TreeLookups.ofTree (RamDropWeightInputs.validTree valid D.positive)
  obtain ⟨a, ra, request, fa, ka⟩ := RamPairKeyArgs.run_save L.tape word input s
  rw [left,right,target] at request
  have aFrame := Tape.ofSuffix fa
  obtain ⟨AReady, _⟩ := R.hold D (fun i h => aFrame i (.inl h))
  obtain ⟨b, later, p, c, rb, member, latest, bp, bc, atP, atC, kb, mb⟩ :=
    RamPairLabels.run_phase D word input a AReady.labels A y
      ((ka 4 (by decide)).trans ranks) ((ka 5 (by decide)).trans labels)
      ((ka 6 (by decide)).trans left) ((ka 7 (by decide)).trans right) ((ka 11 (by decide)).trans target)
  obtain ⟨d, rd, packedC, fd, kd⟩ := RamPairKeyArgs.run_saveLabel L.tape word input b
  have frameD : L.tape.Frame s.data d.data := by
    intro j outside
    rw [fd j (by
      change j ≠ L.search.board.base.val+12+3
      rcases outside with before | after <;> omega), mb]
    exact aFrame j outside
  obtain ⟨DReady, agree⟩ := R.hold D (fun i h => frameD i (.inl h))
  have regC (i : Fin 15) (mem : i ∈ ([0,2,3,9,12,13,14] : List (Fin 15))) :
      (image d).reg i = treeArgs DReady.search.tables i := by
    have outside : i ≠ 1 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [kd i outside.1, kb i outside.1 outside.2.1 outside.2.2, ka i outside.2.1, agree]
    exact setup i mem
  obtain ⟨e, we, _, ce, re, _, _, found, fe⟩ := RamPairCandidate.run_phase L.search wide word input d
    DReady.search Q p c ((kd 10 (by decide)).trans bp) ((kd 11 (by decide)).trans bc)
    (regC 9 (by decide))
    ((kd 8 (by decide)).trans ((kb 8 (by decide) (by decide) (by decide)).trans ((ka 8 (by decide)).trans records)))
    (regC 2 (by decide)) (regC 3 (by decide)) (regC 0 (by decide))
    (regC 12 (by decide)) (regC 13 (by decide)) (regC 14 (by decide))
  have frameE := frameD.trans (Tape.ofBoard fe)
  have requestD : RamPairKeyArgs.Request L.tape d.data A.fst.val A.snd.val y.val := by
    have old : RamPairKeyArgs.Request L.tape b.data A.fst.val A.snd.val y.val := by rw [mb]; exact request
    exact ⟨cell_eq (fd _ (by omega)) old.left, cell_eq (fd _ (by omega)) old.right,
      cell_eq (fd _ (by omega)) old.target⟩
  have requestE := requestD.keep fe
  obtain ⟨EReady, _⟩ := R.hold D (fun i h => frameE i (.inl h))
  have descRoom : L.descriptor.val+2 ≤ workCap := by
    have h := R.before.desc
    have hh := L.search.board.fits
    omega
  obtain ⟨f, rf, f0, f2, f3, f4, f5, f8, mf⟩ := RamPairKeyArgs.run_keys verySmall L.tape word
    L.descriptor input e requestE (by have := A.fst.isLt; omega) descRoom EReady.descLeft EReady.descRight
  obtain ⟨g, wg, cg, rg, result, mg⟩ :=
    RamPairKey.run_native D K word input f
      (fun i => by rw [mf]; exact EReady.keyLeft i) (fun i => by rw [mf]; exact EReady.keyRight i)
      A (candidate Q p c) (f0.trans found) f4 f5 f8 f2 f3
  let ticks := 7+(14+(3+(we+(12+(wg+1)))))
  have chain : PhasesRun input (pieces L wide word) s (Phase.initial g) ticks :=
    .cons ra (.cons rb (.cons rd (.cons re (.cons rf (.cons rg .nil)))))
  obtain ⟨t, states, regs, data, ran, trace, peak⟩ := run_pipeline chain
  have mem : t.data = e.data := data.trans (mg.trans mf)
  refine ⟨t,ticks,states,c,by dsimp [ticks]; omega,?_,?_,peak,?_,?_,?_,atC,?_⟩
  · simpa only [phase, linked_code] using ran
  · simpa only [phase, linked_code] using trace
  · rw [mem]
    exact frameE
  · rw [mem]
    exact requestE
  · rw [mem]
    exact Occurrence.RamPairTape.cell_board (T := L.tape) fe (bc ▸ packedC)
  · rw [regEq regs 0]
    change Outcome D A y c ((image g).reg 0)
    rw [result]
    exact outcome D Q rankArc distinct flat ordered atP atC member latest

end PaperB.StaticLookup.RamPairRecognize
