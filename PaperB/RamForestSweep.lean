module

public import PaperB.RamForestSweepInit
public import PaperB.RamForestSweepDriver
public import PaperB.RamForestSweepStage2c

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.Sweep

open PaperB
open PaperB.LabelledQuotient
open PaperB.Machine (Word)
open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram
open PaperB.RamForestProgram.Finish
open PaperB.RamForestProgram.RawBuild
open PaperB.RamForestProgram.DictSort
open PaperB.ForestHead _root_.EX24 _root_.EX24.PreStep _root_.EX24.PreparedSweep
open PaperB.ForestDictionary (Rows)
open PaperB.EX24.FinalDFS (nodeCount)

/-! ### Full Linked Stage 2 RAM Phase & Top-Level Theorem (`sweepPhase`, `sweepProgram`, `run_sweep`) -/

section TopLevelSweep

private noncomputable def stage2Output_of_regs_data {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {dictRows : Rows H} {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
    {r : PaperB.OrderedReaderResult dictRows order size_order rank large}
    {width : 1 + 18 * H.vertexCount < 2 ^ bits}
    {u v : State (layout bits inputCap workCap hi hw)}
    (hRegs : v.regs = u.regs) (hData : v.data = u.data)
    (out : Stage2Output H r width u) :
    Stage2Output H r width v :=
  let hRegEq : ∀ regId : Fin 15, reg v regId = reg u regId := fun regId => by
    cases u; cases v; dsimp at hRegs; subst hRegs; rfl
  { arena := out.arena
    ctrl :=
      { count_eq := (congrArg Fin.val (hRegEq count)).trans out.ctrl.count_eq
        one := (congrArg Fin.val (hRegEq registers.one)).trans out.ctrl.one
        zero := (congrArg Fin.val (hRegEq registers.zero)).trans out.ctrl.zero
        stackBase_eq := (congrArg Fin.val (hRegEq registers.stackBase)).trans out.ctrl.stackBase_eq
        tin_eq := (congrArg Fin.val (hRegEq tinBase)).trans out.ctrl.tin_eq
        tout_eq := (congrArg Fin.val (hRegEq toutBase)).trans out.ctrl.tout_eq
        offset_eq := (congrArg Fin.val (hRegEq offsetBase)).trans out.ctrl.offset_eq
        child_eq := (congrArg Fin.val (hRegEq childrenBase)).trans out.ctrl.child_eq }
    rootVal := (congrArg Fin.val (hRegEq cmd)).trans out.rootVal
    parents := fun a => by rw [hData]; exact out.parents a
    mass := out.mass
    children := out.children
    place := out.place
    src := out.src
    fits := out.fits
    apart := out.apart
    params :=
      { cursor := (congrArg Fin.val (hRegEq registers.ptr)).trans out.params.cursor
        src := (congrArg Fin.val (hRegEq registers.childBase)).trans out.params.src
        unit := (congrArg Fin.val (hRegEq clk)).trans out.params.unit
        count := (congrArg Fin.val (hRegEq registers.remain)).trans out.params.count }
    sourceAt := fun j hj => by rw [hData]; exact out.sourceAt j hj }

def sweepFactor {bits : Nat} (mode : SearchMode bits) (L : Nat) : Nat :=
  match mode with
  | .legacy => L ^ 2
  | .cutoff _ => L

theorem sweepFactor_pos {bits : Nat} (mode : SearchMode bits) {L : Nat}
    (positive : 1 ≤ L) : 1 ≤ sweepFactor mode L := by
  cases mode with
  | legacy => exact Nat.pow_pos positive
  | cutoff => exact positive

theorem log_le_sweepFactor {bits : Nat} (mode : SearchMode bits) {L : Nat}
    (positive : 1 ≤ L) : L ≤ sweepFactor mode L := by
  cases mode with
  | legacy =>
    simp only [sweepFactor, Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ positive
  | cutoff => exact Nat.le_refl _

private theorem factor_le_sweepFactor {bits : Nat} (mode : SearchMode bits) {L : Nat}
    (positive : 1 ≤ L) : mode.factor L ≤ 4 * sweepFactor mode L := by
  cases mode with
  | legacy =>
    change (L + 1) ^ 2 ≤ 4 * L ^ 2
    have le : L + 1 ≤ 2 * L := by omega
    calc
      (L + 1) ^ 2 ≤ (2 * L) ^ 2 := by
        simp only [Nat.pow_two]; exact Nat.mul_le_mul le le
      _ = 4 * L ^ 2 := by
        simp only [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  | cutoff => change L + 1 ≤ 4 * L; omega

private theorem initial_modeInvariant {bits : Nat} (mode : SearchMode bits)
    {H : LabelledQuotient} (cfg : Config H) (rank : Vertex H → Nat)
    {mem : Array Nat} (lay : JumpWordLayout cfg.region JumpForest.init mem)
    (valid : ValidJumpForest JumpForest.init)
    (flat : match mode with | .legacy => True | .cutoff _ => H.IsFlat) :
    mode.Invariant cfg (initial cfg mem H.vertexCount) valid rank 0 := by
  cases mode with
  | legacy => trivial
  | cutoff wide =>
    have E := initial_embedding cfg rank lay H.vertexCount
    have up : initialUp = boundedJumpParent valid := by
      funext a
      exact Fin.ext (initialUp_val a)
    rw [up] at E
    exact ⟨flat, ⟨⟨E.image, E.injective, E.root_eq,
      fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ h => False.elim (Nat.not_lt_zero _ h),
      E.depth_eq, E.parent_eq, E.back_eq⟩⟩⟩

/-- Finish at the forest banks, before the legacy interval serializer
reuses the construction arena. -/
def modeForestColumnsPhase {bits inputCap workCap : Nat}
    (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits) (h8 : 8 ≤ 2 ^ bits)
    (mode : SearchMode bits) : Phase (layout bits inputCap workCap hi hw) :=
  (sweepInitPhase hi hw h8).link (modeSweepLoopPhase hi hw h8 mode)

theorem run_modeForestColumns {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h8 : 8 ≤ 2 ^ bits) (mode : SearchMode bits)
    (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (input : Input (layout bits inputCap workCap hi hw))
    (hRaw : RawQuotientInput input H)
    (hCap : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (dictRows : Rows H) (large : 3 ≤ H.vertexCount)
    {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {rows : Rows H}
    {s : State (layout bits inputCap workCap hi hw)}
    (dso : DictSortOutput H s order size_order rank rows (Nat.le_trans hCap hw))
    (r : PaperB.OrderedReaderResult dictRows order size_order rank large)
    (flat : match mode with | .legacy => True | .cutoff _ => H.IsFlat) :
    ∃ F t states work,
      work ≤ 120 * (H.vertexCount + 1) + 36 +
        1200 * (H.vertexCount + H.arcCount) * mode.factor (OracleContract.L H.vertexCount) ∧
      run (modeForestColumnsPhase hi hw h8 mode).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (modeForestColumnsPhase hi hw h8 mode).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = inputCap + workCap + 15 ∧
      ∃ done : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
        (order := order) (size_order := size_order) (rank := rank) (large := large) F r.out H.vertexCount t,
        mode.Invariant (orderedConfig dictRows large) r.out done.records.valid rank H.vertexCount := by
  let p1 := sweepInitPhase hi hw h8
  let p2 := modeSweepLoopPhase hi hw h8 mode
  obtain ⟨t1, _, c1, hc1, run1, _, _, _, _, _, inv1⟩ :=
    run_sweepInit h8 H input hRaw hCap dictRows large dso
  obtain ⟨F, t2, _, c2, hc2, run2, _, _, _, inv2, sem⟩ :=
    run_modeSweepLoop h8 mode H input hCap dictRows large r inv1
      (initial_modeInvariant mode _ rank inv1.grounded.layout inv1.records.valid flat)
  have p2pos : 0 < p2.code.size := Nat.zero_lt_of_lt p2.haltFits
  obtain ⟨t, states, _, mem, runAll, trace, peak⟩ :=
    run_linked_pair p1 p2.code p2pos run1 run2
  have invT := inv2.of_scratch19 (fun _ _ => by rw [mem])
  exact ⟨F, t, states, c1 + c2, by omega, runAll, trace, peak, invT, sem⟩

def modeSweepPhase {bits inputCap workCap : Nat}
    (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits) (h8 : 8 ≤ 2 ^ bits)
    (mode : SearchMode bits) : Phase (layout bits inputCap workCap hi hw) :=
  (sweepInitPhase hi hw h8).link
    ((modeSweepLoopPhase hi hw h8 mode).link (sweepStage2cPhase hi hw h8))

def sweepPhase {bits inputCap workCap : Nat}
    (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits) (h8 : 8 ≤ 2 ^ bits) :
    Phase (layout bits inputCap workCap hi hw) :=
  modeSweepPhase hi hw h8 .legacy

def sweepProgram {bits inputCap workCap : Nat}
    (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits) (h8 : 8 ≤ 2 ^ bits) :
    Program (layout bits inputCap workCap hi hw) :=
  (sweepPhase hi hw h8).code

/-- The linked sweep exposes its completed forest and the frame of its
existing serialization in the same successful trace. -/
theorem run_modeSweep_with_frame {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h8 : 8 ≤ 2 ^ bits) (mode : SearchMode bits)
    (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (input : Input (layout bits inputCap workCap hi hw))
    (hRaw : RawQuotientInput input H)
    (hCap : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (dictRows : Rows H) (large : 3 ≤ H.vertexCount)
    {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {rows : Rows H}
    {s : State (layout bits inputCap workCap hi hw)}
    (dso : DictSortOutput H s order size_order rank rows (Nat.le_trans hCap hw))
    (r : PaperB.OrderedReaderResult dictRows order size_order rank large)
    (width : 1 + 18 * H.vertexCount < 2 ^ bits)
    (flat : match mode with | .legacy => True | .cutoff _ => H.IsFlat) :
    ∃ t : State (layout bits inputCap workCap hi hw),
    ∃ states : List (State (layout bits inputCap workCap hi hw)),
    ∃ work : Nat,
      work ≤ 5200 * ((H.vertexCount + H.arcCount + 1) * sweepFactor mode (OracleContract.L H.vertexCount)) ∧
      run (modeSweepPhase hi hw h8 mode).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (modeSweepPhase hi hw h8 mode).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = inputCap + workCap + 15 ∧
      Nonempty (Stage2Output H r width t) ∧
      ∃ F mid, ∃ done : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
        (order := order) (size_order := size_order) (rank := rank) (large := large)
        F r.out H.vertexCount mid,
        mode.Invariant (orderedConfig dictRows large) r.out done.records.valid rank H.vertexCount ∧
        (∀ w, w < sourceBase H.vertexCount H.arcCount →
          (w < 2 * H.vertexCount + 3 ∨
            ranksBase H.vertexCount H.arcCount ≤ w) →
          t.data[w]? = mid.data[w]?) ∧
        t.data.size = mid.data.size := by
  let p1 := sweepInitPhase hi hw h8
  let p2 := modeSweepLoopPhase hi hw h8 mode
  let p3 := sweepStage2cPhase hi hw h8
  obtain ⟨t1, _, c1, hc1, run1, _, _, _, _, _, inv1⟩ :=
    run_sweepInit h8 H input hRaw hCap dictRows large dso
  obtain ⟨F2, t2, _, c2, hc2, run2, _, _, _, inv2, sem⟩ :=
    run_modeSweepLoop h8 mode H input hCap dictRows large r inv1
      (initial_modeInvariant mode _ rank inv1.grounded.layout inv1.records.valid flat)
  obtain ⟨t3, _, c3, hc3, run3, _, _, _, ⟨out3⟩, frame⟩ :=
    run_sweepStage2c_with_frame h8 H input hCap r width inv2
  have hp3Pos : 0 < p3.code.size := by have := p3.haltFits; omega
  obtain ⟨t23, _, rt23, dt23, run23, _, _⟩ :=
    run_linked_pair p2 p3.code hp3Pos run2 run3
  have hp23Pos : 0 < (p2.link p3).code.size := by have := (p2.link p3).haltFits; omega
  obtain ⟨t, states, rt, dt, runAll, chkAll, peakAll⟩ :=
    run_linked_pair p1 (p2.link p3).code hp23Pos run1 run23
  have hLPos : 1 ≤ OracleContract.L H.vertexCount := by
    unfold OracleContract.L; omega
  have factorLe := factor_le_sweepFactor mode hLPos
  have hWorkLe : c1 + (c2 + c3) ≤
      5200 * ((H.vertexCount + H.arcCount + 1) * sweepFactor mode (OracleContract.L H.vertexCount)) := by
    let n := H.vertexCount
    let m := H.arcCount
    let LSq := sweepFactor mode (OracleContract.L n)
    have hLSqPos : 1 ≤ LSq := sweepFactor_pos mode hLPos
    have hA : c1 + c3 ≤ 240 * (n + 1) := by omega
    have hB : 240 * (n + 1) ≤ 240 * ((n + m + 1) * LSq) := by
      have h1 : n + 1 ≤ (n + m + 1) * LSq :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hLSqPos)
      exact Nat.mul_le_mul_left _ h1
    have hC : 36 ≤ 36 * ((n + m + 1) * LSq) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hLSqPos)
    have hD : 1200 * (n + m) * mode.factor (OracleContract.L n) ≤ 4800 * ((n + m + 1) * LSq) := by
      calc 1200 * (n + m) * mode.factor (OracleContract.L n)
          ≤ 1200 * (n + m + 1) * (4 * LSq) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) factorLe
        _ = 4800 * ((n + m + 1) * LSq) := by
          rw [← Nat.mul_assoc (1200 * (n + m + 1)) 4 LSq, Nat.mul_right_comm 1200 (n + m + 1) 4,
            Nat.mul_assoc (1200 * 4) (n + m + 1) LSq]
    dsimp only [n, m, LSq] at hA hB hC hD
    have hSum : c1 + (c2 + c3) ≤ 5076 * ((H.vertexCount + H.arcCount + 1) * sweepFactor mode (OracleContract.L H.vertexCount)) := by
      omega
    have h52 : 5076 * ((H.vertexCount + H.arcCount + 1) * sweepFactor mode (OracleContract.L H.vertexCount)) ≤
        5200 * ((H.vertexCount + H.arcCount + 1) * sweepFactor mode (OracleContract.L H.vertexCount)) :=
      Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_trans hSum h52
  refine ⟨t, states, c1 + (c2 + c3), hWorkLe, runAll, chkAll, peakAll,
    ⟨stage2Output_of_regs_data (rt.trans rt23) (dt.trans dt23) out3⟩,
    F2, t2, inv2, sem, fun w hSrc hKeep => by rw [dt.trans dt23, frame w hSrc hKeep], ?_⟩
  rw [t.data_size, t2.data_size]

theorem run_modeSweep {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h8 : 8 ≤ 2 ^ bits) (mode : SearchMode bits)
    (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (input : Input (layout bits inputCap workCap hi hw))
    (hRaw : RawQuotientInput input H)
    (hCap : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (dictRows : Rows H) (large : 3 ≤ H.vertexCount)
    {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {rows : Rows H}
    {s : State (layout bits inputCap workCap hi hw)}
    (dso : DictSortOutput H s order size_order rank rows (Nat.le_trans hCap hw))
    (r : PaperB.OrderedReaderResult dictRows order size_order rank large)
    (width : 1 + 18 * H.vertexCount < 2 ^ bits)
    (flat : match mode with | .legacy => True | .cutoff _ => H.IsFlat) :
    ∃ t : State (layout bits inputCap workCap hi hw),
    ∃ states : List (State (layout bits inputCap workCap hi hw)),
    ∃ work : Nat,
      work ≤ 5200 * ((H.vertexCount + H.arcCount + 1) * sweepFactor mode (OracleContract.L H.vertexCount)) ∧
      run (modeSweepPhase hi hw h8 mode).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (modeSweepPhase hi hw h8 mode).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = inputCap + workCap + 15 ∧
      Nonempty (Stage2Output H r width t) := by
  obtain ⟨t, states, work, bound, ran, trace, peak, output, _⟩ :=
    run_modeSweep_with_frame h8 mode H input hRaw hCap dictRows large dso r width flat
  exact ⟨t, states, work, bound, ran, trace, peak, output⟩

theorem run_sweep {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h8 : 8 ≤ 2 ^ bits)
    (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (input : Input (layout bits inputCap workCap hi hw))
    (hRaw : RawQuotientInput input H)
    (hCap : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (dictRows : Rows H) (large : 3 ≤ H.vertexCount)
    {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {rows : Rows H}
    {s : State (layout bits inputCap workCap hi hw)}
    (dso : DictSortOutput H s order size_order rank rows (Nat.le_trans hCap hw))
    (r : PaperB.OrderedReaderResult dictRows order size_order rank large)
    (width : 1 + 18 * H.vertexCount < 2 ^ bits) :
    ∃ t : State (layout bits inputCap workCap hi hw),
    ∃ states : List (State (layout bits inputCap workCap hi hw)),
    ∃ work : Nat,
      work ≤ 5200 * ((H.vertexCount + H.arcCount + 1) * (OracleContract.L H.vertexCount) ^ 2) ∧
      run (sweepProgram hi hw h8) input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (sweepProgram hi hw h8) input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = inputCap + workCap + 15 ∧
      Nonempty (Stage2Output H r width t) :=
  run_modeSweep h8 .legacy H input hRaw hCap dictRows large dso r width True.intro

/-- The v1.4 sweep, including serialization staging, with the packed
one-pass search in each active row. -/
def cutoffSweepPhase {bits inputCap workCap : Nat}
    (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits) (wide : 30 ≤ 2 ^ bits) :
    Phase (layout bits inputCap workCap hi hw) :=
  modeSweepPhase hi hw (Nat.le_trans (by decide : 8 ≤ 30) wide) (.cutoff wide)

theorem run_cutoffSweep {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (wide : 30 ≤ 2 ^ bits)
    (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (input : Input (layout bits inputCap workCap hi hw))
    (hRaw : RawQuotientInput input H)
    (hCap : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (dictRows : Rows H) (large : 3 ≤ H.vertexCount)
    {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {rows : Rows H}
    {s : State (layout bits inputCap workCap hi hw)}
    (dso : DictSortOutput H s order size_order rank rows (Nat.le_trans hCap hw))
    (r : PaperB.OrderedReaderResult dictRows order size_order rank large)
    (width : 1 + 18 * H.vertexCount < 2 ^ bits) (flat : H.IsFlat) :
    ∃ t : State (layout bits inputCap workCap hi hw),
    ∃ states : List (State (layout bits inputCap workCap hi hw)),
    ∃ work : Nat,
      work ≤ 5200 * ((H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount) ∧
      run (cutoffSweepPhase hi hw wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (cutoffSweepPhase hi hw wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = inputCap + workCap + 15 ∧
      Nonempty (Stage2Output H r width t) :=
  run_modeSweep (Nat.le_trans (by decide : 8 ≤ 30) wide) (.cutoff wide) H input
    hRaw hCap dictRows large dso r width flat

end TopLevelSweep

end PaperB.RamForestProgram.Sweep
