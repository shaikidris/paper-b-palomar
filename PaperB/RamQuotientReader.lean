module

public import PaperB.RamQuotientHitArgs

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace PaperB.StaticLookup.RamQuotientReader

open Machine (Word)
open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open ExitMap.Retention (RankBound)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (regEq memory_eq)
open RamLayoutStraight (Op Fits)
open RamLadder (atCell)
open RamEndpointRows (Banks)
open RamDataSliceAdapter (liftReg)
open RamQuotientHitArgs (Space Header Meta)
open Occurrence.RamPairTape (cell_eq)
open _root_.EX24.PreStep (boundedJumpParent)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Layout (F : JumpForest) (bits cap : Nat) where
  recognition : RamPairRecognize.Layout bits cap
  read : Occurrence.RamPair.Layout F bits cap
  sameBoard : read.reads.board = recognition.search.board
  scratch : Space recognition.search.board

private def zero : Phase M := opsPhase [.constant 5 0]
private def miss : Phase M := opsPhase [.constant 4 0]

private def hit {F : JumpForest} (L : Layout F bits workCap) (pos : 0 < F.size)
    (wide : 16 < 2^bits) (word : workCap < 2^bits) : Phase M :=
  (RamQuotientHitArgs.setup (Nat.lt_trans (by decide : 2 < 16) wide) L.recognition.tape L.scratch
      word L.recognition.descriptor).link
    ((Occurrence.RamPair.phase L.read pos wide word).link (RamQuotientHitArgs.recover L.scratch word))

private def selectHit {F : JumpForest} (L : Layout F bits workCap) (pos : 0 < F.size)
    (wide : 16 < 2^bits) (word : workCap < 2^bits) : Phase M :=
  Compare.branch (liftReg 5) (liftReg 0) (hit L pos wide word).code miss.code

private def pieces {F : JumpForest} (L : Layout F bits workCap) (pos : 0 < F.size)
    (wide : 16 < 2^bits) (word : workCap < 2^bits) : List (Phase M) :=
  [RamPairRecognize.phase L.recognition wide word, zero, selectHit L pos wide word]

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

/-- Recognize the requested pair and, on success, return both exit
intervals in registers 0 through 3 and the pair row in register 4.
Register 4 is zero for a miss. -/
def phase {F : JumpForest} (L : Layout F bits workCap) (pos : 0 < F.size)
    (wide : 16 < 2^bits) (word : workCap < 2^bits) : Phase M :=
  linked (pieces L pos wide word)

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
local notation "G" => buildProperLossForest H rank

structure Answer (A : CutPair H) (y : Vertex H) (top : Nat) (s : State M) : Prop where
  miss : (image s).reg 4 = 0 ↔ ¬ H.ProperLoss A y
  hit : 0 < (image s).reg 4 → ∃ a : Fin (F).size,
    (image s).reg 4 = a.val ∧ (G).nodeKey? ((D).image a) = some A ∧
    Occurrence.RamPair.Result B A y top s

private theorem Answer.move {A : CutPair H} {y : Vertex H} {top : Nat} {s t : State M}
    (old : Answer B A y top s) (eq : t.regs = s.regs) : Answer B A y top t := by
  refine ⟨by rw [regEq eq 4]; exact old.miss, ?_⟩
  rw [regEq eq 4]
  intro pos
  obtain ⟨a, id, key, values⟩ := old.hit pos
  exact ⟨a,id,key,⟨(regEq eq 0).trans values.leftLo,(regEq eq 1).trans values.leftHi,
    (regEq eq 2).trans values.rightLo,(regEq eq 3).trans values.rightHi⟩⟩

/-- The executable resident lookup of Lemma 5.2. The constructor must
provide the read-only certificates for these two groups of tables. -/
theorem run_phase (L : Layout (F) bits workCap) (K : Banks (F).size workCap)
    (wide : 16 < 2^bits) (word : workCap < 2^bits)
    (fitD : sliceWords (F).size < 2^bits) (fitO : sliceWords (4*(F).size+1) < 2^bits)
    (input : Input M) (s : State M) {top address : Nat} (A : CutPair H)
    (ordered : A.fst < A.snd) (y : Vertex H)
    (rankBound : ∀ z, RankBound top ((O).entering z).2)
    (recognize : RamPairRecognize.Ready (D) L.recognition K s)
    (initial : RamPairRecognize.Initial (D) L.recognition recognize)
    (paired : Occurrence.RamPair.Resident B L.read K wide fitD fitO top address y s)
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
    ∃ t work states, work ≤ 6457 ∧
      run (phase L (D).positive wide word).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (phase L (D).positive wide word).code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ L.scratch.Frame s.data t.data ∧ Answer B A y top t := by
  obtain ⟨a, wa, _, c, ca, ra, _, _, fa, request, actualLabel, atC, result⟩ :=
    RamPairRecognize.run_phase (D) L.recognition K wide word input s recognize initial rankArc
      B.bundle.distinctRanks flat A ordered y keyFit rankBase labelBase left right rawRecords target
  have safeZero : Fits workCap ([.constant 5 0] : List (Op bits)) (image a) := ⟨trivial,trivial⟩
  obtain ⟨b, runB, eqB⟩ := run_ops input a [.constant 5 0] safeZero
  have rb : run (zero (hi := hi) (hw := hw)).code input 2 (Phase.initial a) = some ⟨b,2⟩ := runB
  have mb := memory_eq eqB (fun _ => rfl)
  have valueB : (image b).reg 0 = (image a).reg 0 := by rw [eqB]; rfl
  have zeroB : (image b).reg 5 = 0 := by rw [eqB]; rfl
  have frameB : L.scratch.Frame s.data b.data := by rw [mb]; exact Space.ofTape fa
  let yes := hit (hi := hi) (hw := hw) L (D).positive wide word
  let no : Phase M := miss
  have test : ((reg b (liftReg 5)).val < (reg b (liftReg 0)).val) ↔ 0 < (image a).reg 0 := by
    change (image b).reg 5 < (image b).reg 0 ↔ _
    rw [zeroB, valueB]
  have selected :
      ∃ t work, work ≤ 5357 ∧
        run (if (reg b (liftReg 5)).val < (reg b (liftReg 0)).val then yes.code else no.code)
          input work (Phase.initial b) = some ⟨t,work⟩ ∧
        L.scratch.Frame s.data t.data ∧ Answer B A y top t := by
    by_cases pos : 0 < (image a).reg 0
    · obtain ⟨e, code, atE, on⟩ := result.hit pos
      let tree := buildProperLossForest_validDepthTree rankArc flat
      have imageOn := (D).image_ancestor_iff.mpr on
      have cNotRoot : (D).image c ≠ (G).rootNode := by
        intro same
        have back : IsForestAncestor (G).parent ((D).image c) ((D).image e) := by
          rw [same]
          exact tree.isForestAncestor_root _
        have rootE := (tree.eq_of_isForestAncestor_le_depth imageOn
          (tree.depth_le_of_isForestAncestor back)).trans same
        rw [rootE, buildProperLossForest_nodeKey?_root] at atE
        cases atE
      obtain ⟨C, hc⟩ : ∃ C, (G).nodeKey? ((D).image c) = some C := by
        cases h : (G).nodeKey? ((D).image c) with
        | some C => exact ⟨C, rfl⟩
        | none =>
          exact False.elim (cNotRoot (buildProperLossForest_nodeKey?_inj H rank
            (h.trans (buildProperLossForest_nodeKey?_root H rank).symm)))
      have headerB := header.keep (fun i bound => frameB _ (.inl (by omega)))
      have requestB : RamPairKeyArgs.Request L.recognition.tape b.data A.fst.val A.snd.val y.val :=
        mb.symm ▸ request
      have labelB : atCell b.data (L.recognition.tape.start+3) c.val := mb.symm ▸ actualLabel
      let fit := Nat.lt_trans (by decide : 2 < 16) wide
      obtain ⟨d, prep, args, recD, dirD, saved, fd⟩ :=
        RamQuotientHitArgs.run_setup fit L.recognition.tape L.scratch word L.recognition.descriptor
          input b (valueB.trans code) requestB labelB headerB descriptorFit
          (addressEq.symm ▸ baseFit) (by have := A.fst.isLt; omega) (by have := A.snd.isLt; omega)
      have frameD : L.scratch.Frame s.data d.data := frameB.trans (fun i h => fd i (by
        change i ≠ L.recognition.search.board.base.val+23
        rcases h with before | after <;> omega))
      have dReady := paired.keep B (fun j h => frameD j (.inl (L.sameBoard ▸ h)))
      rw [addressEq, topEq, leftKeys, occDir] at args
      have actualArgs : Occurrence.RamPairTape.Args.ofState d =
          ⟨e.val,c.val,A.fst.val+1,A.snd.val+1,address,top,K.left,L.read.reads.directory⟩ := args
      obtain ⟨u, wu, _, cu, runU, _, _, fu, interval⟩ :=
        Occurrence.RamPair.run_phase B L.read K wide word fitD fitO input d rankBound dReady
          dropKeyAt keyFit sitesFit e c atE hc atC on actualArgs (dirD.trans dropDir) (recD.trans dropRecords)
      have leftFrame : L.recognition.tape.Frame d.data u.data := by
        have Hframe : ∀ i, i < L.read.reads.board.base.val ∨ L.read.reads.board.base.val+23 ≤ i →
          u.data[i]? = d.data[i]? := fu
        rw [L.sameBoard] at Hframe
        exact Hframe
      have savedU : atCell u.data L.scratch.result e.val :=
        cell_eq (leftFrame _ (.inr (Nat.le_refl _))) saved
      obtain ⟨v, runV, resultID, keep, memV⟩ := RamQuotientHitArgs.run_recover L.scratch word input u savedU
      let out := RamQuotientHitArgs.recover (hi := hi) (hw := hw) L.scratch word
      let child := Occurrence.RamPair.phase (hi := hi) (hw := hw) L.read (D).positive wide word
      obtain ⟨middle, _, regsM, memM, runM, _, _⟩ :=
        run_linked_pair child out.code (Nat.zero_lt_of_lt out.haltFits) runU runV
      obtain ⟨t, _, regs, mem, ran, _, _⟩ :=
        run_linked_pair (RamQuotientHitArgs.setup fit L.recognition.tape L.scratch word L.recognition.descriptor)
          (child.link out).code (Nat.zero_lt_of_lt (child.link out).haltFits) prep runM
      have ranYes : run yes.code input (33+(wu+3)) (Phase.initial b) = some ⟨t,33+(wu+3)⟩ := ran
      refine ⟨t,33+(wu+3),by omega,by simpa only [ite_eq_left (test.mpr pos)] using ranYes,?_,?_⟩
      · rw [mem, memM, memV]
        exact frameD.trans (Space.ofTape leftFrame)
      · apply Answer.move B (s := v) ?_ (regs.trans regsM)
        refine ⟨?_,?_⟩
        · rw [resultID]
          exact ⟨fun bad => (Nat.ne_of_gt pos (code.trans bad)).elim,
            fun noLoss => (Nat.ne_of_gt pos (result.miss.mpr noLoss)).elim⟩
        · intro _
          exact ⟨e,resultID,atE,⟨(keep 0 (by decide)).trans interval.leftLo,
            (keep 1 (by decide)).trans interval.leftHi,
            (keep 2 (by decide)).trans interval.rightLo,
            (keep 3 (by decide)).trans interval.rightHi⟩⟩
    · have noLoss := result.miss.mp (by omega : (image a).reg 0 = 0)
      have safe : Fits workCap ([.constant 4 0] : List (Op bits)) (image b) := ⟨trivial,trivial⟩
      obtain ⟨t, ran, eq⟩ := run_ops input b [.constant 4 0] safe
      have ranNo : run no.code input 2 (Phase.initial b) = some ⟨t,2⟩ := ran
      have reject := fun h => pos (test.mp h)
      have tz : (image t).reg 4 = 0 := by rw [eq]; rfl
      refine ⟨t,2,by decide,by simpa only [ite_eq_right reject] using ranNo,?_,?_⟩
      · rw [memory_eq eq (fun _ => rfl)]
        exact frameB
      · exact ⟨⟨fun _ => noLoss,fun _ => tz⟩, fun h => (Nat.ne_of_gt h tz).elim⟩
  obtain ⟨z, work, limit, ran, mem, ans⟩ := selected
  obtain ⟨j, branch, regs, data⟩ := Compare.run_branch input b (liftReg 5) (liftReg 0) yes.code no.code ran
  let time := wa+(2+((work+2)+1))
  have chain : PhasesRun input (pieces L (D).positive wide word) s (Phase.initial j) time :=
    .cons ra (.cons rb (.cons branch .nil))
  obtain ⟨t, states, regsT, dataT, finalRun, trace, peak⟩ := run_pipeline chain
  refine ⟨t,time,states,by dsimp [time]; omega,?_,?_,peak,?_,?_⟩
  · simpa only [phase, linked_code] using finalRun
  · simpa only [phase, linked_code] using trace
  · rw [dataT]
    change L.scratch.Frame s.data j.data
    rw [data]
    exact mem
  · have same : t.regs = z.regs := regsT.trans regs
    exact Answer.move B ans same

end PaperB.StaticLookup.RamQuotientReader
