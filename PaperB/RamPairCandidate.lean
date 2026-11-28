module

public import PaperB.RamPairStaticWindow
public import PaperB.TreeLookupExistence
public import PaperB.PackedPairRecognition
public import PaperB.RamPairCandidateArgs
public import PaperB.RamPairTape

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace PaperB.StaticLookup.RamPairCandidate

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout Slot)
open RamDropControl (Board)
open RamReadWindow (localInput localLayout)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (regEq memory_eq)
open RamLayoutStraight (Op Fits eval)
open RamLadder (atCell)
open RamForestProgram.DepthSeek (Records)
open _root_.EX24.PreStep (boundedJumpParent)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Layout (bits cap : Nat) where
  board : Board bits cap
  window : Slot cap
  pin : Word bits
  ptr : Word bits
  records : Nat
  windowSafe : board.Separate window.base window.words
  pinSafe : board.Outside pin.val
  ptrSafe : board.Outside ptr.val

variable {F : JumpForest} {valid : ValidJumpForest F}
local notation "par" => boundedJumpParent valid
local notation "dep" => (fun (v : Fin F.size) => F.depthOf (Fin.val v))

/-- Both static lookup payloads for the same packed forest. Root row zero
is the pair forest's artificial root. -/
structure Tables (L : Layout bits workCap)
    (vf : ValidJumpForest F) (positive : 0 < F.size)
    (input : Input (localLayout L.window L.board.scratch.slot hw)) where
  length : Nat
  width : Nat
  extra : Nat
  arena : Nat
  header : Nat
  firstBase : Nat
  visitBase : Nat
  positiveWidth : 0 < width
  lengthFit : length ≤ 2^bits
  twiceWidth : width+width < 2^bits
  depthWidth : F.size+width < 2^bits
  tour : EulerColumns (⟨0,positive⟩ : Fin F.size) (boundedJumpParent vf) length
  order : LadderHeights.Order (⟨0,positive⟩ : Fin F.size) (boundedJumpParent vf)
  banks : RamStaticEulerTables.Banks length width (extra+1) arena
  euler : RamStaticEulerTables.QueryPayload banks input (fun i => F.depthOf (tour.vertex i).val)
    positiveWidth (Fin.pos (tour.first ⟨0,positive⟩))
  columns : RamEulerLCA.Columns tour firstBase visitBase input.words
  ladders : RamLevelQuery.Payload (depth := dep) input header tour order
    positiveWidth (Fin.pos (tour.first ⟨0,positive⟩))

structure Resident (L : Layout bits workCap) (valid : ValidJumpForest F)
    (positive : 0 < F.size) (s : State M) where
  tables : Tables L valid positive (localInput L.window L.board.scratch.slot s)
  rows : Records L.records F s.data
  recordSafe : L.board.Separate L.records (3*F.size)
  readPtr : atCell s.data L.pin.val L.window.base
  scratchPtr : atCell s.data L.ptr.val L.board.scratch.base

private theorem local_eq {L : Layout bits workCap} {s t : State M} (frame : L.board.Frame s.data t.data) :
    localInput L.window L.board.scratch.slot s = localInput L.window L.board.scratch.slot t := by
  have same := L.window.viewFrame s.data_size t.data_size
    (fun j fit => (frame _ (L.windowSafe.outside fit)).symm)
  unfold localInput
  congr 1

private def Resident.keep {L : Layout bits workCap} {pos : 0 < F.size} {s t : State M}
    (R : Resident L valid pos s) (frame : L.board.Frame s.data t.data) :
    Resident L valid pos t := by
  refine ⟨(local_eq frame) ▸ R.tables, ?_, R.recordSafe,
    Occurrence.RamPairTape.cell_eq (frame _ L.pinSafe) R.readPtr,
    Occurrence.RamPairTape.cell_eq (frame _ L.ptrSafe) R.scratchPtr⟩
  have read {j : Nat} (inside : j < 3*F.size) := frame _ (R.recordSafe.outside inside)
  refine ⟨R.rows.valid, (t.data_size.trans s.data_size.symm).symm ▸ R.rows.fit, ?_, ?_, ?_⟩
  · intro v fit
    rw [read (by omega)]
    exact R.rows.parent v fit
  · intro v fit
    rw [Nat.add_assoc, read (by omega), ← Nat.add_assoc]
    exact R.rows.depth v fit
  · intro v fit
    rw [Nat.add_assoc, read (by omega), ← Nat.add_assoc]
    exact R.rows.jump v fit

private theorem scratchOutside {C : Board bits workCap} {i : Nat} (h : C.Outside i) :
    i < C.scratch.base ∨ C.scratch.base+4 ≤ i := by
  rcases h with before | after
  · exact .inl (by change i < C.base.val+8; omega)
  · exact .inr after

private theorem Resident.place {L : Layout bits workCap} {pos : 0 < F.size} {s : State M}
    (R : Resident L valid pos s) :
    RamReadWindow.Placement L.window L.board.scratch.slot L.pin L.ptr s := by
  refine ⟨R.readPtr, R.scratchPtr, scratchOutside L.pinSafe, scratchOutside L.ptrSafe, ?_⟩
  change L.window.base+L.window.words ≤ L.board.base.val+8 ∨ L.board.base.val+12 ≤ L.window.base
  rcases L.windowSafe with before | after
  · exact .inl (by omega)
  · exact .inr after

private theorem id_le {a c : Fin F.size} (path : IsForestAncestor par a c) : a.val ≤ c.val := by
  obtain ⟨_, inv⟩ := valid.exists_forestInvariant
  induction path with
  | refl => exact Nat.le_refl _
  | step v _ ih =>
    change _ ≤ v.val
    change _ ≤ F.parentOf v.val at ih
    by_cases zero : v.val = 0
    · rw [zero, inv.root_parent] at ih
      rw [zero]; exact ih
    · exact Nat.le_trans ih (Nat.le_of_lt ((inv.nodes v.val v.isLt).pos_parent_lt (Nat.pos_of_ne_zero zero)))

private def onChild (L : Layout bits workCap) (wide : 16 < 2^bits) : Phase M :=
  let count := Nat.lt_trans (by decide : 1 < 16) wide
  let ladder := Nat.lt_trans (by decide : 11 < 16) wide
  (RamPairCandidateArgs.depth count).link
    ((RamPairStaticWindow.ancestor ladder L.window L.board.scratch L.pin L.ptr).link
      (opsPhase [.copy 0 3]))

private def chooseChild (L : Layout bits workCap) (wide : 16 < 2^bits) : Phase M :=
  Compare.branch (RamDataSliceAdapter.liftReg 0) (RamDataSliceAdapter.liftReg 3)
    (onChild L wide).code (opsPhase [.constant 0 0]).code

private def pieces (L : Layout bits workCap) (wide : 16 < 2^bits) (word : workCap < 2^bits) :
    List (Phase M) :=
  [RamPairCandidateArgs.stash L.board word,
   RamPairStaticWindow.common (Nat.lt_trans (by decide : 1 < 16) wide)
      L.window L.board.scratch L.pin L.ptr,
   RamPairCandidateArgs.restore L.board word,
   chooseChild L wide]

private def linked : List (Phase M) → Phase M
  | [] => Phase.ofLast #[.halt] 0 rfl rfl rfl
  | k :: ks => k.link (linked ks)

private theorem linked_code (ps : List (Phase M)) : (linked ps).code = pipeline ps := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    change join p.code (linked tail).code p.haltPC p.haltFits = _
    rw [ih]
    rfl

/-- The pair-forest candidate lookup returns zero when the target label
is itself a common ancestor, and otherwise returns its ancestor one
level below the deepest common ancestor. -/
def phase (L : Layout bits workCap) (wide : 16 < 2^bits) (word : workCap < 2^bits) : Phase M :=
  linked (pieces L wide word)

def resultCode (candidate : Option (Fin F.size)) : Nat :=
  (candidate.map Fin.val).getD 0

theorem candidate_positive (positive : 0 < F.size) (Q : TreeLookups par dep)
    {a c v : Fin F.size} (found : RamCanonicalDrops.candidate Q a c = some v) : 0 < v.val := by
  let tree := RamDropWeightInputs.validTree valid positive
  unfold RamCanonicalDrops.candidate at found
  dsimp only at found
  split at found
  · cases found
  · rename_i unequal
    have enough : F.depthOf (Q.lca a c).val+1 ≤ F.depthOf c.val := by
      apply Classical.byContradiction
      intro small
      exact unequal (tree.eq_of_isForestAncestor_le_depth (Q.lca_right a c) (by omega)).symm
    have height := Q.level_depth c _ enough
    rw [Option.some.inj found] at height
    by_cases zero : v.val = 0
    · have root : v = (⟨0,positive⟩ : Fin F.size) := Fin.ext zero
      rw [root, tree.depth_root] at height
      omega
    · exact Nat.pos_of_ne_zero zero

theorem run_phase (L : Layout bits workCap) (wide : 16 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) {positive : 0 < F.size} (R : Resident L valid positive s)
    (Q : TreeLookups par dep) (a c : Fin F.size)
    (rA : (image s).reg 10 = a.val) (rC : (image s).reg 11 = c.val)
    (header : (image s).reg 9 = R.tables.header) (records : (image s).reg 8 = L.records)
    (first : (image s).reg 2 = R.tables.firstBase) (visit : (image s).reg 3 = R.tables.visitBase)
    (owner : (image s).reg 0 = R.tables.banks.euler.metadata.source+R.tables.length)
    (micro : (image s).reg 12 = R.tables.banks.micro.base)
    (control : (image s).reg 13 = R.tables.banks.euler.control)
    (depths : (image s).reg 14 = R.tables.banks.euler.metadata.source) :
    ∃ re w trace, w ≤ 1039 ∧
      run (phase L wide word).code input w (Phase.initial s) = some ⟨re,w⟩ ∧
      SuccessfulTrace (phase L wide word).code input (Phase.initial s) trace ⟨re,w⟩ ∧
      tracePeakWords input trace = footprint M ∧
      (image re).reg 0 = resultCode (RamCanonicalDrops.candidate Q a c) ∧ L.board.Frame s.data re.data := by
  let tree := RamDropWeightInputs.validTree valid positive
  let cmp := Nat.lt_trans (by decide : 1 < 16) wide
  let ladder := Nat.lt_trans (by decide : 11 < 16) wide
  obtain ⟨u, ru, saved, fu, regs⟩ := RamPairCandidateArgs.run_stash L.board word input s
  rw [rC, header, records] at saved
  let Ru := R.keep fu
  have eqU : localInput L.window L.board.scratch.slot s = localInput L.window L.board.scratch.slot u := local_eq fu
  let eulerFor (tableInput : Input (localLayout L.window L.board.scratch.slot hw)) :=
    RamStaticEulerTables.QueryPayload R.tables.banks tableInput
      (fun i => F.depthOf (R.tables.tour.vertex i).val) R.tables.positiveWidth
      (Fin.pos (R.tables.tour.first ⟨0,positive⟩))
  have eu : eulerFor (localInput L.window L.board.scratch.slot u) :=
    Eq.mp (congrArg eulerFor eqU) R.tables.euler
  have col : RamEulerLCA.Columns R.tables.tour R.tables.firstBase R.tables.visitBase (L.window.view u.data) := by
    rw [L.window.viewFrame u.data_size s.data_size (fun j fit => fu _ (L.windowSafe.outside fit))]
    exact R.tables.columns
  obtain ⟨v, wv, common, cv, rv, rid, onA, onC, greatest, fv⟩ :=
    RamPairStaticWindow.run_common cmp word input u L.window L.board.scratch L.pin L.ptr
      Ru.place tree R.tables.tour R.tables.banks R.tables.positiveWidth R.tables.lengthFit eu
      R.tables.firstBase R.tables.visitBase col a c
      ((regs 2 (by decide)).trans first) ((regs 3 (by decide)).trans visit)
      ((regs 10 (by decide)).trans rA) ((regs 11 (by decide)).trans rC)
      ((regs 0 (by decide)).trans owner) ((regs 12 (by decide)).trans micro)
      ((regs 13 (by decide)).trans control) ((regs 14 (by decide)).trans depths)
  have commonEq := Q.lca_unique tree onA onC greatest
  have safeV : L.board.Frame u.data v.data := fun j h => fv j (scratchOutside h)
  have savedV : RamPairCandidateArgs.Saved L.board v.data c.val R.tables.header L.records := by
    refine ⟨?_,?_,?_⟩
    · exact Occurrence.RamPairTape.cell_eq (fv _ (.inl (by change _ < L.board.base.val+8; omega))) saved.target
    · exact Occurrence.RamPairTape.cell_eq (fv _ (.inl (by change _ < L.board.base.val+8; omega))) saved.header
    · exact Occurrence.RamPairTape.cell_eq (fv _ (.inl (by change _ < L.board.base.val+8; omega))) saved.records
  obtain ⟨b, rb, atC, atH, atRows, atCommon, bm⟩ := RamPairCandidateArgs.run_restore L.board word input v savedV
  have bc : (image b).reg 0 = common.val := atCommon.trans rid
  have frameB : L.board.Frame s.data b.data := by rw [bm]; exact fu.trans safeV
  let Rb := R.keep frameB
  let yes := onChild (hi := hi) (hw := hw) L wide
  let no : Phase M := opsPhase [.constant 0 0]
  have branch :
      ∃ t work, work ≤ 424 ∧
        run (if (reg b (RamDataSliceAdapter.liftReg 0)).val < (reg b (RamDataSliceAdapter.liftReg 3)).val
          then yes.code else no.code) input work (Phase.initial b) = some ⟨t,work⟩ ∧
        (image t).reg 0 = resultCode (RamCanonicalDrops.candidate Q a c) ∧ L.board.Frame b.data t.data := by
    have test : ((reg b (RamDataSliceAdapter.liftReg 0)).val < (reg b (RamDataSliceAdapter.liftReg 3)).val) ↔
        common.val < c.val := by
      change (image b).reg 0 < (image b).reg 3 ↔ _
      rw [bc, atC]
    by_cases equal : c = common
    · have noChild := fun h => Nat.lt_irrefl _ (equal ▸ test.mp h)
      have safe : Fits workCap ([.constant 0 0] : List (Op bits)) (image b) := ⟨trivial,trivial⟩
      obtain ⟨t, runT, eq⟩ := run_ops input b [.constant 0 0] safe
      have halted : run no.code input 2 (Phase.initial b) = some ⟨t,2⟩ := runT
      refine ⟨t, 2, by decide, by simpa only [ite_eq_right noChild] using halted, ?_, ?_⟩
      · rw [eq]
        have same : c = Q.lca a c := equal.trans commonEq
        unfold resultCode RamCanonicalDrops.candidate
        dsimp only
        rw [ite_eq_left same]
        rfl
      · rw [memory_eq eq (fun _ => rfl)]
        exact fun _ _ => rfl
    · have strict : common.val < c.val := Nat.lt_of_le_of_ne (id_le onC) (fun eq => equal (Fin.ext eq).symm)
      have yesChild := test.mpr strict
      have next : F.depthOf common.val+1 ≤ F.depthOf c.val := by
        apply Classical.byContradiction
        intro bad
        exact equal (tree.eq_of_isForestAncestor_le_depth onC (by omega)).symm
      have wordDepth : F.depthOf c.val < F.size := by
        obtain ⟨_, inv⟩ := valid.exists_forestInvariant
        exact Nat.lt_of_le_of_lt (inv.depthOf_le_self c.isLt) c.isLt
      have room : F.depthOf common.val+1+R.tables.width < 2^bits := by
        have := R.tables.depthWidth
        omega
      obtain ⟨z, rz, hz, zc, zh, mz⟩ :=
        RamPairCandidateArgs.run_depth cmp word input b Rb.rows common bc atRows (by omega)
      have frameZ : L.board.Frame s.data z.data := by rw [mz]; exact frameB
      let ladderFor (tableInput : Input (localLayout L.window L.board.scratch.slot hw)) :=
        RamLevelQuery.Payload (depth := dep) tableInput R.tables.header R.tables.tour R.tables.order
          R.tables.positiveWidth (Fin.pos (R.tables.tour.first ⟨0,positive⟩))
      have ladders : ladderFor (localInput L.window L.board.scratch.slot z) :=
        Eq.mp (congrArg ladderFor (local_eq frameZ)) R.tables.ladders
      obtain ⟨v', w', p, cost, runP, getP, near, height, fv'⟩ :=
        RamPairStaticWindow.run_ancestor ladder word input z L.window L.board.scratch L.pin L.ptr
          (R.keep frameZ).place tree ladders c (F.depthOf common.val+1) next room R.tables.twiceWidth
          (zc.trans atC) hz (zh.trans atH)
      have chose := Q.level_unique tree next near height
      have safe : Fits workCap ([.copy 0 3] : List (Op bits)) (image v') := ⟨trivial,trivial⟩
      obtain ⟨out, runOut, eq⟩ := run_ops input v' [.copy 0 3] safe
      let finish : Phase M := opsPhase [.copy 0 3]
      have finishRan : run finish.code input 2 (Phase.initial v') = some ⟨out,2⟩ := runOut
      let la : Phase M := RamPairStaticWindow.ancestor ladder L.window L.board.scratch L.pin L.ptr
      obtain ⟨m, _, regsM, memM, runM, _, _⟩ :=
        run_linked_pair la finish.code (Nat.zero_lt_of_lt finish.haltFits) runP finishRan
      obtain ⟨t, _, rt, mt, ranT, _, _⟩ :=
        run_linked_pair (RamPairCandidateArgs.depth cmp) (la.link finish).code
          (Nat.zero_lt_of_lt (la.link finish).haltFits) rz runM
      have runYes : run yes.code input (8+(w'+2)) (Phase.initial b) = some ⟨t,8+(w'+2)⟩ := ranT
      refine ⟨t,8+(w'+2), by omega, by simpa only [ite_eq_left yesChild] using runYes, ?_, ?_⟩
      · rw [regEq (rt.trans regsM) 0, eq]
        change (image v').reg 3 = _
        rw [getP, chose]
        unfold resultCode RamCanonicalDrops.candidate
        dsimp only
        rw [← commonEq, ite_eq_right equal]
        rfl
      · rw [mt, memM, memory_eq eq (fun _ => rfl)]
        intro j outside
        rw [fv' j (scratchOutside outside), mz]
  obtain ⟨t, w, bound, searched, value, keep⟩ := branch
  obtain ⟨j, rj, jregs, jmem⟩ := Compare.run_branch input b
    (RamDataSliceAdapter.liftReg 0) (RamDataSliceAdapter.liftReg 3) yes.code no.code searched
  let time := 7+(wv+(7+((w+2)+1)))
  have chain : PhasesRun input (pieces L wide word) s (Phase.initial j) time :=
    .cons ru (.cons rv (.cons rb (.cons rj .nil)))
  obtain ⟨out, states, regs, data, runOut, proof, peak⟩ := run_pipeline chain
  refine ⟨out,time,states,by dsimp [time]; omega,?_,?_,peak,
    (regEq (regs.trans jregs) 0).trans value,?_⟩
  · simpa only [phase, linked_code] using runOut
  · simpa only [phase, linked_code] using proof
  · rw [data]
    change L.board.Frame s.data j.data
    rw [jmem]
    exact frameB.trans keep

end PaperB.StaticLookup.RamPairCandidate
