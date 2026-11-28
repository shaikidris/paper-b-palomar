module

public import PaperB.RamPairResources

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace PaperB.StaticLookup.Occurrence.RamPair

open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open ExitMap
open ExitMap.Retention (RankBound)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords)
open RamEndpointRows (Banks)
open RamQuotientSeed (image)
open RamDecodeDrops (regEq)
open RamPairTape (Args Tape)
open RamLadder (atCell)
open _root_.EX24.PreStep (boundedJumpParent)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def phases {F : JumpForest} (L : Layout F bits workCap) (pos : 0 < F.size)
    (wide : 16 < 2^bits) (word : workCap < 2^bits) : List (Phase M) :=
  let small := Nat.lt_trans (by decide : 2 < 16) wide
  let read := RamRead.native L.reads wide word
  [RamPairTape.save L.tape word, RamDecodeDrops.decode L.drops L.dropKeys pos wide word,
   RamPairTape.stashRight L.tape word, RamPairTape.setup false small L.tape word, read,
   RamPairTape.stashLeft L.tape word, RamPairTape.setup true small L.tape word, read,
   RamPairTape.finish L.tape word]

private def linked : List (Phase M) → Phase M
  | [] => Phase.ofLast #[.halt] 0 rfl rfl rfl
  | p :: tail => p.link (linked tail)

private theorem linked_code (ps : List (Phase M)) : (linked ps).code = pipeline ps := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    change join p.code (linked tail).code p.haltPC p.haltFits = _
    rw [ih]
    rfl

/-- Decode both drops once, then recover the intervals for the two
starting endpoints. The resident tables are reused without copying. -/
def phase {F : JumpForest} (L : Layout F bits workCap) (pos : 0 < F.size)
    (wide : 16 < 2^bits) (word : workCap < 2^bits) : Phase M :=
  linked (phases L pos wide word)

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
local notation "G" => buildProperLossForest H rank

structure Result (A : CutPair H) (y : Vertex H) (top : Nat) (s : State M) : Prop where
  leftLo : (image s).reg 0 = Weights.encode false top (Two.get (B.model.ref A y) 0)
  leftHi : (image s).reg 1 = Weights.encode true top (Two.get (B.model.ref A y) 0)
  rightLo : (image s).reg 2 = Weights.encode false top (Two.get (B.model.ref A y) 1)
  rightHi : (image s).reg 3 = Weights.encode true top (Two.get (B.model.ref A y) 1)

theorem run_phase (L : Layout (F) bits workCap) (K : Banks (F).size workCap)
    (wide : 16 < 2^bits) (word : workCap < 2^bits)
    (fitD : sliceWords (F).size < 2^bits) (fitO : sliceWords (4*(F).size+1) < 2^bits)
    (input : Input M) (s : State M) {top address : Nat} {y : Vertex H}
    (ranks : ∀ z, RankBound top ((O).entering z).2)
    (ready : Resident B L K wide fitD fitO top address y s)
    (dirAt : L.dropKeys.val = K.descriptor)
    (keyFit : H.vertexCount < 2^bits) (sitesFit : 4*(F).size+1 ≤ 2^bits)
    (a c : Fin (F).size) {A C : CutPair H}
    (ha : (G).nodeKey? ((D).image a) = some A)
    (hc : (G).nodeKey? ((D).image c) = some C)
    (target : (D).image c = (G).label y)
    (path : IsForestAncestor (boundedJumpParent B.decoded.valid) a c)
    (argsAt : Args.ofState s =
      ⟨a.val, c.val, A.fst.val+1, A.snd.val+1, address, top, K.left, L.reads.directory⟩)
    (dropDir : (image s).reg 9 = L.drops.directory)
    (dropRows : (image s).reg 7 = L.drops.records) :
    ∃ t work states, work ≤ 5321 ∧
      run (phase L (D).positive wide word).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (phase L (D).positive wide word).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ L.tape.Frame s.data t.data ∧ Result B A y top t := by
  let args : Args := ⟨a.val, c.val, A.fst.val+1, A.snd.val+1, address, top, K.left, L.reads.directory⟩
  let small := Nat.lt_trans (by decide : 2 < 16) wide
  have siteBound : 4*args.first+2 < 2^bits := by
    change 4*a.val+2 < 2^bits
    have := a.isLt
    omega
  obtain ⟨v, saveRun, saved, saveFrame, stable⟩ := RamPairTape.run_save L.tape word input s
  have savedV : RamPairTape.Saved L.tape v.data args := by
    rw [argsAt] at saved
    exact saved
  have fv : L.tape.Frame s.data v.data := Tape.ofSuffix saveFrame
  have reV := ready.keep B (fun i h => fv i (.inl h))
  obtain ⟨d, wd, _, cd, decodeRun, _, _, fDrop, left, right⟩ :=
    RamDecodeDrops.run_decode (D) rankArc flat L.drops wide word fitD input v reV.drop K L.dropKeys dirAt
      keyFit sitesFit ready.layout.decoderSafe reV.directory reV.keys reV.rows a c ha path
      ((stable 10 (by decide)).trans (congrArg Args.first argsAt))
      ((stable 11 (by decide)).trans (congrArg Args.last argsAt))
      ((stable 9 (by decide)).trans dropDir) ((stable 7 (by decide)).trans dropRows)
  have fd : L.reads.board.Frame v.data d.data := L.sameBoard ▸ fDrop
  have frameD := fv.trans (Tape.ofBoard fd)
  have savedD := savedV.keep fd
  obtain ⟨e, stashR, leftE, rightE, fe⟩ := RamPairTape.run_stashRight L.tape word input d
  have frameE : L.tape.Frame s.data e.data := frameD.trans (fun i h => fe i (by
    change i ≠ L.reads.board.base.val+12+8
    rcases h with below | above <;> omega))
  have savedE := savedD.keepFirst (fun k h => fe _ (by omega))
  obtain ⟨l, runL, argL, memL⟩ := RamPairTape.run_setup false small L.tape word input e savedE siteBound
  have frameL : L.tape.Frame s.data l.data := by
    rw [memL]; exact frameE
  have openL := ready.keep B (fun i h => frameL i (.inl h))
  have ends := ActualBuiltBank.canonicalRows B
  have decodedL : RamDecodeDrops.Result (D) (B.model.endpoint A 0) a c ((image l).reg 0) := by
    rw [ends.first, argL.word, leftE]
    exact left
  have nameL : (image l).reg 3 = (B.model.endpoint A 0).val+1 := by
    rw [ends.first]
    exact argL.name
  obtain ⟨lout, wl, _, cl, readL, _, _, fl, loL, hiL⟩ :=
    RamRead.run_native B L.reads wide word fitO input l ranks openL.read K openL.keys a c 0
      ha hc target path decodedL argL.row nameL argL.keys argL.zero sitesFit argL.site
      argL.top argL.dir argL.baseRow (openL.sealedTarget B)
  have leftFrame := frameL.trans (Tape.ofBoard fl)
  have savedL : RamPairTape.Saved L.tape lout.data args := (memL.symm ▸ savedE).keep fl
  have keptRight : atCell lout.data (L.tape.start+8) ((image d).reg 9) :=
    RamPairTape.cell_board (T := L.tape) fl (memL.symm ▸ rightE)
  obtain ⟨f, stashL, rightF, loF, hiF, ff⟩ := RamPairTape.run_stashLeft L.tape word input lout keptRight
  have frameF : L.tape.Frame s.data f.data := leftFrame.trans (fun i h => by
    have no9 : i ≠ L.tape.start+9 := by
      change i ≠ L.reads.board.base.val+12+9
      rcases h with below | above <;> omega
    have no10 : i ≠ L.tape.start+10 := by
      change i ≠ L.reads.board.base.val+12+10
      rcases h with below | above <;> omega
    exact ff i no9 no10)
  have savedF := savedL.keepFirst (fun k hk => ff _ (by omega) (by omega))
  obtain ⟨rr, runR, argR, memR⟩ := RamPairTape.run_setup true small L.tape word input f savedF siteBound
  have frameR : L.tape.Frame s.data rr.data := by
    rw [memR]; exact frameF
  have openR := ready.keep B (fun i h => frameR i (.inl h))
  have decodedR : RamDecodeDrops.Result (D) (B.model.endpoint A 1) a c ((image rr).reg 0) := by
    rw [ends.second, argR.word, rightF]
    exact right
  have nameR : (image rr).reg 3 = (B.model.endpoint A 1).val+1 := by
    rw [ends.second]
    exact argR.name
  obtain ⟨rout, wr, _, cr, readR, _, _, fr, loR, hiR⟩ :=
    RamRead.run_native B L.reads wide word fitO input rr ranks openR.read K openR.keys a c 1
      ha hc target path decodedR argR.row nameR argR.keys argR.zero sitesFit argR.site
      argR.top argR.dir argR.baseRow (openR.sealedTarget B)
  have keptLo : atCell rout.data (L.tape.start+9) ((image lout).reg 0) :=
    RamPairTape.cell_board (T := L.tape) fr (memR.symm ▸ loF)
  have keptHi : atCell rout.data (L.tape.start+10) ((image lout).reg 1) :=
    RamPairTape.cell_board (T := L.tape) fr (memR.symm ▸ hiF)
  obtain ⟨z, runZ, z0, z1, z2, z3, memZ⟩ := RamPairTape.run_finish L.tape word input rout keptLo keptHi
  let work := 17+(wd+(4+(20+(wl+(7+(20+(wr+(7+1))))))))
  have stage : PhasesRun input (phases L (D).positive wide word) s (Phase.initial z) work :=
    .cons saveRun (.cons decodeRun (.cons stashR (.cons runL (.cons readL
      (.cons stashL (.cons runR (.cons readR (.cons runZ .nil))))))))
  obtain ⟨out, states, regs, memory, ran, checked, peak⟩ := run_pipeline stage
  refine ⟨out,work,states, by dsimp [work]; omega, ?_, ?_, peak, ?_, ?_⟩
  · simpa only [phase, linked_code] using ran
  · simpa only [phase, linked_code] using checked
  · rw [memory]
    change L.tape.Frame s.data z.data
    rw [memZ]
    exact frameR.trans (Tape.ofBoard fr)
  · exact ⟨(regEq regs 0).trans (z0.trans loL), (regEq regs 1).trans (z1.trans hiL),
      (regEq regs 2).trans (z2.trans loR), (regEq regs 3).trans (z3.trans hiR)⟩

end PaperB.StaticLookup.Occurrence.RamPair
