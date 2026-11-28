module

public import PaperB.RamDropControlSetup

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace PaperB.StaticLookup.RamDropControl

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout Slot sliceWords WeightedAt)
open RamWeightedWindow (retainedWords retainedSlot retained_fits CallDirectory)
open RamLadder (atCell)
open RamQuotientSeed (seedPipeline seedPipeline_code)
open RamForestProgram.DepthSeek (Records)
open _root_.EX24.PreStep (boundedJumpParent)
open RamDropThreshold (Answer Reports)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Layout (bits cap : Nat) (F : JumpForest) where
  board : Board bits cap
  window : Slot cap
  windowSize : window.words = sliceWords F.size
  records : Nat
  directory : Nat
  pin : Word bits
  ptr : Word bits
  windowSafe : board.Separate window.base window.words
  recordsSafe : board.Separate records (3*F.size)
  directorySafe : board.Separate directory 9
  dirFit : directory+9 ≤ cap
  pinSafe : board.Outside pin.val
  ptrSafe : board.Outside ptr.val

structure Ready {F : JumpForest} (L : Layout bits workCap F)
    (valid : ValidJumpForest F) (pos : 0 < F.size) (wide : 16 < 2^bits)
    (fit : sliceWords F.size < 2^bits) (top : Nat) (weight : Fin F.size → Nat)
    (data : Array (Word bits)) : Prop where
  rows : Records L.records F data
  args : CallDirectory F.size L.directory data
  inputPtr : atCell data L.pin.val L.window.base
  dataPtr : atCell data L.ptr.val L.board.scratch.base
  index : WeightedAt wide fit (RamDropWeightInputs.validTree valid pos) true top weight (L.window.view data)

private theorem read_frame {x y : Array (Word bits)} {j val : Nat}
    (read : atCell x j val) (same : y[j]? = x[j]?) : atCell y j val := by
  unfold atCell
  rw [same]
  exact read

private theorem Ready.keep {F : JumpForest} {L : Layout bits workCap F} {valid : ValidJumpForest F}
    {pos : 0 < F.size} {wide : 16 < 2^bits} {fit : sliceWords F.size < 2^bits}
    {top : Nat} {weight : Fin F.size → Nat} {x y : Array (Word bits)}
    (ok : Ready L valid pos wide fit top weight x) (xs : x.size = workCap) (ys : y.size = workCap)
    (frame : L.board.Frame x y) : Ready L valid pos wide fit top weight y := by
  have column {j : Nat} (bound : j < 3*F.size) :
      y[L.records+j]? = x[L.records+j]? := frame _ (L.recordsSafe.outside bound)
  have rows : Records L.records F y := by
    refine ⟨ok.rows.valid, by rw [ys]; exact Nat.le_trans ok.rows.fit (Nat.le_of_eq xs), ?_, ?_, ?_⟩
    · intro u bound
      rw [column (by omega)]; exact ok.rows.parent u bound
    · intro u bound
      rw [Nat.add_assoc, column (by omega), ← Nat.add_assoc]; exact ok.rows.depth u bound
    · intro u bound
      rw [Nat.add_assoc, column (by omega), ← Nat.add_assoc]; exact ok.rows.jump u bound
  exact ⟨rows, fun j => read_frame (ok.args j) (frame _ (L.directorySafe.outside j.isLt)),
    read_frame ok.inputPtr (frame _ L.pinSafe), read_frame ok.dataPtr (frame _ L.ptrSafe),
    by rw [L.window.viewFrame ys xs (fun j bound => frame _ (L.windowSafe.outside bound))]; exact ok.index⟩

private theorem Board.outsideScratch (B : Board bits workCap) {j : Nat} (outside : B.Outside j) :
    j < B.scratch.base ∨ B.scratch.base+4 ≤ j := by
  unfold Board.Outside at outside
  change j < B.base.val+8 ∨ B.base.val+8+4 ≤ j
  omega

private def thresholdPhase {F : JumpForest} (L : Layout bits workCap F)
    (pos : 0 < F.size) (wide : 16 < 2^bits) (word : workCap < 2^bits) : Phase M :=
  RamDropThreshold.phase (by omega) L.window (by rw [L.windowSize]; exact retained_fits F.size pos)
    L.board.scratch L.pin L.ptr (L.board.cutoff word)

private theorem run_one {F : JumpForest} {L : Layout bits workCap F} {valid : ValidJumpForest F}
    {pos : 0 < F.size} {wide : 16 < 2^bits} {fit : sliceWords F.size < 2^bits}
    (word : workCap < 2^bits) (input : Input M) (s : State M)
    {top : Nat} {weight : Fin F.size → Nat} (bounded : ∀ e, weight e ≤ top)
    (ok : Ready L valid pos wide fit top weight s.data)
    (a c : Fin F.size) (path : IsForestAncestor (boundedJumpParent valid) a c)
    {cut : Nat} (cutAt : atCell s.data (L.board.base.val+4) cut)
    (ra : (reg s (liftReg 10)).val = a.val) (rc : (reg s (liftReg 11)).val = c.val)
    (rd : (reg s (liftReg 9)).val = L.directory) :
    ∃ t cost, cost ≤ 702 ∧
      run (thresholdPhase (hi := hi) (hw := hw) L pos wide word).code input cost (Phase.initial s) = some ⟨t, cost⟩ ∧
      Answer (parent := boundedJumpParent valid) weight a c cut (reg t (liftReg 0)).val ∧
      (∀ j, j < L.board.base.val+8 ∨ L.board.base.val+12 ≤ j → t.data[j]? = s.data[j]?) := by
  have room : retainedWords F.size ≤ L.window.words := by rw [L.windowSize]; exact retained_fits F.size pos
  have disjoint : (retainedSlot L.window F.size room).base + (retainedSlot L.window F.size room).words ≤ L.board.scratch.base ∨
      L.board.scratch.base+4 ≤ (retainedSlot L.window F.size room).base := by
    change L.window.base+retainedWords F.size ≤ L.board.base.val+8 ∨ L.board.base.val+8+4 ≤ L.window.base
    rcases L.windowSafe with lo | hi <;> omega
  have place : RamReadWindow.Placement (retainedSlot L.window F.size room) L.board.scratch.slot L.pin L.ptr s :=
    ⟨ok.inputPtr, ok.dataPtr, L.board.outsideScratch L.pinSafe, L.board.outsideScratch L.ptrSafe, disjoint⟩
  have boardFit := L.board.fits
  exact RamDropThreshold.run_phase valid pos wide word fit input s L.window room L.board.scratch
    L.pin L.ptr (L.board.cutoff word) place (by change L.board.base.val+4 < workCap; omega)
    (Or.inl (by change L.board.base.val+4 < L.board.base.val+8; omega)) cutAt bounded ok.index
    a c path L.dirFit rd ok.args ra rc

private theorem Board.ofScratchFrame {B : Board bits workCap} {x y : Array (Word bits)}
    (keep : ∀ j, j < B.base.val+8 ∨ B.base.val+12 ≤ j → y[j]? = x[j]?) : B.Frame x y := by
  intro j outside
  unfold Board.Outside at outside
  exact keep j (by omega)

private theorem Board.ofStoreFrame {B : Board bits workCap} {x y : Array (Word bits)} {k : Nat}
    (inside : k < 12) (keep : ∀ j, j ≠ B.base.val+k → y[j]? = x[j]?) : B.Frame x y := by
  intro j outside
  unfold Board.Outside at outside
  exact keep j (by omega)

private def residualPhase {F : JumpForest} (L : Layout bits workCap F)
    (pos : 0 < F.size) (wide : 16 < 2^bits) (word : workCap < 2^bits) : Phase M :=
  let call := thresholdPhase (hi := hi) (hw := hw) L pos wide word
  seedPipeline [setupLeft (by omega) L.board.base, call, setupRight (by omega) L.board.base, call]

private theorem run_residual {F : JumpForest} {L : Layout bits workCap F} {valid : ValidJumpForest F}
    {pos : 0 < F.size} {wide : 16 < 2^bits} {fit : sliceWords F.size < 2^bits}
    (word : workCap < 2^bits) (input : Input M) (s : State M)
    {top : Nat} {weight : Fin F.size → Nat} (bounded : ∀ e, weight e ≤ top)
    (ok : Ready L valid pos wide fit top weight s.data)
    (a c e : Fin F.size) (path : IsForestAncestor (boundedJumpParent valid) a c)
    (hit : OnDownPath (boundedJumpParent valid) a c e)
    {cut : Nat} (saved : Saved L.board a.val c.val L.directory L.records cut s.data)
    (first : atCell s.data (L.board.base.val+5) e.val) (seen : (reg s (liftReg 0)).val = e.val) :
    ∃ t cost left, cost ≤ 1432 ∧
      run (residualPhase (hi := hi) (hw := hw) L pos wide word).code input cost (Phase.initial s) = some ⟨t, cost⟩ ∧
      atCell t.data (L.board.base.val+5) e.val ∧ atCell t.data (L.board.base.val+6) left ∧
      Saved L.board a.val c.val L.directory L.records cut t.data ∧ Answer (parent := boundedJumpParent valid) weight a (boundedJumpParent valid e) cut left ∧
      Answer (parent := boundedJumpParent valid) weight e c cut (reg t (liftReg 0)).val ∧
      L.board.Frame s.data t.data := by
  let small : 6 < 2^bits := by omega
  let call := thresholdPhase (hi := hi) (hw := hw) L pos wide word
  obtain ⟨b, rb, bd, ba, bp, dataB⟩ := run_setupLeft (valid := valid) small word input s L.board
    a c e ok.rows saved seen
  have okB : Ready L valid pos wide fit top weight b.data := by rw [dataB]; exact ok
  have cutoffB : atCell b.data (L.board.base.val+4) cut := by rw [dataB]; exact saved.cutoff
  obtain ⟨x, wx, costX, rx, leftAnswer, frameX⟩ := run_one word input b bounded okB a
    (boundedJumpParent valid e) (hit.aboveParent (RamDropWeightInputs.validTree valid pos) path)
    cutoffB ba bp bd
  have savedX : Saved L.board a.val c.val L.directory L.records cut x.data := by
    apply saved.keep
    intro j below
    rw [frameX j (.inl (by omega)), dataB]
  have firstX := read_frame first (by rw [frameX _ (.inl (by omega)), dataB])
  obtain ⟨y, ry, yd, ye, yc, leftY, frameY⟩ := run_setupRight small word input x L.board savedX firstX
  have frameXY : L.board.Frame s.data y.data := by
    apply Board.Frame.trans (B := L.board) (y := x.data)
    · intro j outside
      rw [frameX j (L.board.outsideScratch outside), dataB]
    · exact Board.ofStoreFrame (by decide : 6 < 12) frameY
  have okY := ok.keep s.data_size y.data_size frameXY
  have cutoffY := read_frame savedX.cutoff (frameY _ (by omega))
  obtain ⟨z, wz, costZ, rz, rightAnswer, frameZ⟩ := run_one word input y bounded okY e c hit.1
    cutoffY ye yc yd
  have phases : PhasesRun input [setupLeft small L.board.base, call, setupRight small L.board.base, call]
      s (Phase.initial z) (13+(wx+(14+(wz+1)))) :=
    .cons rb (.cons rx (.cons ry (.cons rz .nil)))
  obtain ⟨t, _, regsT, dataT, ran, _, _⟩ := run_pipeline phases
  rw [← seedPipeline_code] at ran
  rw [Phase.initial_data] at dataT
  refine ⟨t, 13+(wx+(14+(wz+1))), (reg x (liftReg 0)).val, (by omega), (by exact ran), ?_, ?_, ?_, leftAnswer, ?_, ?_⟩
  · apply read_frame first
    rw [dataT, frameZ _ (.inl (by omega)), frameY _ (by omega), frameX _ (.inl (by omega)), dataB]
  · exact read_frame leftY (by rw [dataT, frameZ _ (.inl (by omega))])
  · apply saved.keep
    intro j below
    rw [dataT, frameZ _ (.inl (by omega)), frameY _ (by omega), frameX _ (.inl (by omega)), dataB]
  · change Answer (parent := boundedJumpParent valid) weight e c cut (t.regs[0]'_).val
    simp only [regsT]
    exact rightAnswer
  · intro j outside
    rw [dataT, frameZ j (L.board.outsideScratch outside), frameXY j outside]

/-- Run the full interval and, on a hit, its two residual intervals. The
first and left outputs are saved on the board. Register 0 holds the right
output. A zero first output skips both residual calls. -/
def controller {F : JumpForest} (L : Layout bits workCap F)
    (pos : 0 < F.size) (wide : 16 < 2^bits) (word : workCap < 2^bits) : Phase M :=
  let small : 6 < 2^bits := by omega
  let call := thresholdPhase (hi := hi) (hw := hw) L pos wide word
  let residual := Compare.branch (liftReg 8) (liftReg 0)
    (residualPhase (hi := hi) (hw := hw) L pos wide word).code #[.halt]
  seedPipeline [start small L.board.base, call, saveMain small L.board.base, residual]

private theorem answer_fits {n : Nat} {p : Fin n → Fin n} {w : Fin n → Nat} {a c : Fin n}
    {h k : Nat} (pos : 0 < n) (answer : Answer (parent := p) w a c h k) : k < n := by
  rcases answer with ⟨rfl, _⟩ | ⟨e, rfl, _, _, _, _⟩
  · exact pos
  · exact e.isLt

/-- The three output words use zero for absent edges. The residual words
are also zero when the full-range test has no hit. -/
structure ReportWords (n main before after : Nat) : Prop where
  mainFit : main < n
  beforeFit : before < n
  afterFit : after < n
  empty : main = 0 → before = 0 ∧ after = 0

/-- The executable controller reports exactly the native edges on which
an endpoint of the starting pair drops. -/
theorem run_controller
    {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F}
    (D : RamCanonicalDrops.Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    (L : Layout bits workCap F) (wide : 16 < 2^bits) (word : workCap < 2^bits)
    (fit : sliceWords F.size < 2^bits) (input : Input M) (s : State M)
    (ok : Ready L valid D.positive wide fit F.size (RamDropWeightInputs.dropWeightAt D) s.data)
    (a c : Fin F.size) {A : CutPair H}
    (key : (buildProperLossForest H rank).nodeKey? (D.image a) = some A)
    (path : IsForestAncestor (boundedJumpParent valid) a c)
    (ra : (reg s (liftReg 10)).val = a.val) (rc : (reg s (liftReg 11)).val = c.val)
    (rd : (reg s (liftReg 9)).val = L.directory) (rr : (reg s (liftReg 7)).val = L.records) :
    ∃ t work states first left, work ≤ 2163 ∧
      run (controller (hi := hi) (hw := hw) L D.positive wide word).code input work (Phase.initial s) =
        some ⟨t, work⟩ ∧
      SuccessfulTrace (controller (hi := hi) (hw := hw) L D.positive wide word).code
        input (Phase.initial s) states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      atCell t.data (L.board.base.val+5) first ∧ atCell t.data (L.board.base.val+6) left ∧
      Saved L.board a.val c.val L.directory L.records (F.depthOf a.val) t.data ∧
      ReportWords F.size first left (reg t (liftReg 0)).val ∧
      (∀ e, Reports first left (reg t (liftReg 0)).val e ↔
        OnDownPath (boundedJumpParent valid) a c e ∧ DropsFrom (buildProperLossForest H rank) A (D.image e)) ∧
      L.board.Frame s.data t.data := by
  let small : 6 < 2^bits := by omega
  let call := thresholdPhase (hi := hi) (hw := hw) L D.positive wide word
  let rest := residualPhase (hi := hi) (hw := hw) L D.positive wide word
  let skip : Program M := #[.halt]
  let choose : Phase M := Compare.branch (liftReg 8) (liftReg 0) rest.code skip
  let w := RamDropWeightInputs.dropWeightAt D
  let par := boundedJumpParent valid
  let h := F.depthOf a.val
  have bounded (e : Fin F.size) : w e ≤ F.size := RamDropWeightInputs.dropWeightAt_le D rankArc flat e
  obtain ⟨b, rb, savedB, frameB, ba, bc, bd⟩ :=
    run_start small word input s L.board a c ok.rows L.recordsSafe ra rc rd rr
  have okB := ok.keep s.data_size b.data_size frameB
  obtain ⟨u, wu, cb, ru, full, frameU⟩ :=
    run_one word input b bounded okB a c path savedB.cutoff ba bc bd
  obtain ⟨v, rv, zero, mainV, firstV, left0, frameV⟩ := run_saveMain small word input u L.board
  let first := (reg u (liftReg 0)).val
  have mainAt : (reg v (liftReg 0)).val = first := mainV
  have frameBV : L.board.Frame s.data v.data :=
    (frameB.trans (Board.ofScratchFrame frameU)).trans (fun j outside => by
      unfold Board.Outside at outside; exact frameV j (by omega) (by omega))
  have okV := ok.keep s.data_size v.data_size frameBV
  have savedV : Saved L.board a.val c.val L.directory L.records h v.data := by
    apply savedB.keep
    intro j below
    rw [frameV j (by omega) (by omega), frameU _ (.inl (by omega))]
  obtain ⟨q, cost, left, reportBound, selected, firstQ, leftQ, cutQ, ids, answers, frameQ⟩ :
      ∃ q cost left, cost ≤ 1432 ∧
        run (if (reg v (liftReg 8)).val < (reg v (liftReg 0)).val then rest.code else skip)
          input cost (Phase.initial v) = some ⟨q, cost⟩ ∧
        atCell q.data (L.board.base.val+5) first ∧ atCell q.data (L.board.base.val+6) left ∧
        Saved L.board a.val c.val L.directory L.records h q.data ∧
        ReportWords F.size first left (reg q (liftReg 0)).val ∧
        (∀ e : Fin F.size, first = e.val → 0 < first →
          Answer (parent := par) w a (par e) h left ∧ Answer (parent := par) w e c h (reg q (liftReg 0)).val) ∧
        L.board.Frame v.data q.data := by
    rcases full with ⟨absent, _⟩ | ⟨edge, id, positive, hit, _⟩
    · change first = 0 at absent
      have no : ¬ (reg v (liftReg 8)).val < (reg v (liftReg 0)).val := by rw [zero, mainAt, absent]; omega
      have rightNone : (reg (Phase.initial v) (liftReg 0)).val = 0 := mainAt.trans absent
      refine ⟨Phase.initial v, 1, 0, by decide, ?_, firstV, left0, savedV,
        ⟨absent ▸ D.positive, D.positive, rightNone ▸ D.positive, fun _ => ⟨rfl, rightNone⟩⟩,
        ?_, fun _ _ => rfl⟩
      · rw [ite_eq_right no]
        exact (Steps.zero (Phase.initial v)).halts (step_halt_at rfl)
      · intro e eq pos
        omega
    · change first = edge.val at id
      change 0 < first at positive
      have yes : (reg v (liftReg 8)).val < (reg v (liftReg 0)).val := by rw [zero, mainAt]; exact positive
      have edgeAt : atCell v.data (L.board.base.val+5) edge.val := by rw [← id]; exact firstV
      obtain ⟨q, used, left, bound, ran, saved, result, cut, above, below, frame⟩ :=
        run_residual word input v bounded okV a c edge path hit savedV edgeAt (mainAt.trans id)
      refine ⟨q, used, left, bound, ?_, ?_, result, cut,
        ⟨id ▸ edge.isLt, answer_fits D.positive above, answer_fits D.positive below,
          fun zero => (Nat.ne_of_gt positive zero).elim⟩, ?_, frame⟩
      · rw [ite_eq_left yes]; exact ran
      · rw [id]; exact saved
      · intro e eq _
        have same : e = edge := Fin.ext (eq.symm.trans id)
        subst e
        exact ⟨above, below⟩
  obtain ⟨z, rz, regsZ, dataZ⟩ := Compare.run_branch input v (liftReg 8) (liftReg 0) rest.code skip selected
  have phases : PhasesRun input [start small L.board.base, call, saveMain small L.board.base, choose]
      s (Phase.initial z) (17+(wu+(9+(cost+2+1)))) :=
    .cons rb (.cons ru (.cons rv (.cons rz .nil)))
  obtain ⟨t, states, regsT, dataT, ran, trace, peak⟩ := run_pipeline phases
  rw [← seedPipeline_code] at ran trace
  rw [Phase.initial_data, dataZ] at dataT
  have out : (reg t (liftReg 0)).val = (reg q (liftReg 0)).val := by
    change (t.regs[0]'_).val = (q.regs[0]'_).val
    simp only [regsT, Phase.initial, regsZ]
    rfl
  refine ⟨t, 17+(wu+(9+(cost+2+1))), states, first, left, by omega, ran, trace, peak, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dataT]; exact firstQ
  · rw [dataT]; exact leftQ
  · rw [dataT]; exact cutQ
  · rw [out]; exact ids
  · rw [out]
    exact RamDropThreshold.reports_native_iff D rankArc flat key path full answers
  · intro j outside
    rw [dataT, frameQ j outside, frameBV j outside]

end PaperB.StaticLookup.RamDropControl
