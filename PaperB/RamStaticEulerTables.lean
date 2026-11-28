module

public import PaperB.RamMicroPrepare

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamStaticEulerTables

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamStaticMacroTables (EulerLayout eulerMacroPhase outside_before metadata_kept)
open MacroSparseBuild (Written)

variable {bits inputCap workCap extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

structure Banks (length width levels capacity : Nat) where
  euler : EulerLayout length width levels capacity
  micro : MicroTableBuild.Banks width capacity
  macroBefore : euler.macroBank.base +
    RamMacroMinimum.payloadWords (blockCount length width) levels ≤ micro.base
  controlsBefore : euler.control + 7 ≤ euler.macroBank.base

private def microTail (wide : 4 < 2 ^ bits) : Phase M :=
  (RamMicroPrepare.setupPhase (hi := hi) (hw := hw) wide).link
    (MicroTableBuild.buildPhase (by omega))

/-- All static range-minimum tables are built in the same working arena. -/
def tablesPhase (wide : 4 < 2 ^ bits) : Phase M :=
  (eulerMacroPhase (hi := hi) (hw := hw) (by omega)).link (microTail wide)

structure Filled {length width : Nat} (B : Banks length width (extra + 1) workCap)
    (values : Fin length → Nat) (positive : 0 < width) (nonempty : 0 < length)
    (data : Array (Machine.Word bits)) : Prop where
  depths : ∀ i : Fin length,
    (data[B.euler.metadata.source + i.val]?).map Fin.val = some (values i)
  metadata : ∀ k, RamBlockMetadata.BlockPublished B.euler.metadata values k data
  log : ∀ j ≤ blockCount length width, (data[B.euler.macroBank.base + j]?).map Fin.val = some j.log2
  minima : ∃ minAt : Fin (blockCount length width) → Fin length,
    Written B.euler.macroBank (SparseMinimumTable.build (fun j => values (minAt j)) extra)
      (extra + 1) data ∧
    ∀ j, let P := uniformPartition length width positive nonempty
      IsMinimum values (P.start j) (P.stop j) (minAt j) ∧
      (data[B.euler.macroBank.depthBase + j.val]?).map Fin.val = some (values (minAt j)) ∧
      (data[B.euler.macroBank.positionBase + j.val]?).map Fin.val = some (minAt j).val
  micro : MicroTableBuild.Completed B.micro (2 ^ width) data
  macroControl : RamMacroPrepare.Control B.euler.control B.euler.macroBank data

/-- Preserve all words below the macro-table end across the disjoint
microtable build. These include the original Euler depths, owners,
descriptors and every macro lookup cell. -/
theorem run_tablesPhase (wide : 4 < 2 ^ bits) (input : Input M)
    {length width : Nat} (B : Banks length width (extra + 1) workCap)
    (values : Fin length → Nat) (s : State M)
    (positive : 0 < width) (nonempty : 0 < length) (widthFits : width ≤ bits)
    (cursorFits : length + width < 2 ^ bits)
    (capacity : B.euler.macroBank.base +
      RamMacroMinimum.payloadWords (blockCount length width) (extra + 1) < 2 ^ bits)
    (maxWidth : 2 ^ extra ≤ blockCount length width + 1)
    (source : (reg s 0).val = B.euler.metadata.source) (start : (reg s 1).val = 0)
    (desc : (reg s 10).val = B.euler.metadata.descriptor)
    (md : (reg s 11).val = B.euler.metadata.depthMinimum)
    (mp : (reg s 12).val = B.euler.metadata.positionMinimum)
    (size : (reg s 13).val = length) (span : (reg s 14).val = width)
    (macroControl : RamMacroPrepare.Control B.euler.control B.euler.macroBank s.data)
    (microControl : RamMicroPrepare.Control (B.euler.macroBank.base - 4) B.micro s.data)
    (euler : ∀ i : Fin length, (s.data[B.euler.metadata.source + i.val]?).map Fin.val = some (values i)) :
    let blocks := blockCount length width
    ∃ t states work,
      work ≤ 36 * length + 2 + (extra * (18 * blocks + 14) + (5 * blocks + 10) + 10 * (blocks + 1) + 21) +
        16 + (2 ^ width * ((24 * width + 29) * width + 29) + (4 * width + 25)) ∧
      run (tablesPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (tablesPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Filled B values positive nonempty t.data ∧
      (reg t 14).val = B.micro.descriptor ∧
      (∀ a, (a < B.euler.metadata.source + length ∨ B.euler.metadata.source + 2 * length ≤ a) →
        (a < B.euler.metadata.descriptor ∨ B.euler.control ≤ a) →
        RamStaticMacroTables.Outside B.euler.macroBank a →
        (a < B.euler.macroBank.depthBase ∨ B.euler.macroBank.depthBase + blocks ≤ a) →
        (a < B.euler.macroBank.positionBase ∨ B.euler.macroBank.positionBase + blocks ≤ a) →
        (a < B.micro.base ∨ B.micro.base + RamMicroMinimum.payloadWords width ≤ a) →
        (a < B.micro.heights ∨ B.micro.heights + width ≤ a) →
        (a < B.micro.descriptor ∨ B.micro.descriptor + 5 ≤ a) → t.data[a]? = s.data[a]?) := by
  let blocks := blockCount length width
  let E := B.euler
  let Q := E.macroBank
  let limit := Q.base + RamMacroMinimum.payloadWords blocks (extra + 1)
  have two : 2 < 2 ^ bits := by omega
  obtain ⟨u, _, macroWork, macroCost, ranMacro, _, _, published, logs,
    ⟨minAt, table, minima⟩, macroFrame, pointers⟩ :=
    RamStaticMacroTables.run_eulerMacroPhase two input E values s positive nonempty widthFits cursorFits
      capacity maxWidth source start desc md mp size span macroControl euler
  have ctrlBefore : E.control + 7 ≤ Q.base := B.controlsBefore
  have ownerBefore := E.metadata.ownerBefore
  have controlAddr : E.metadata.descriptor + 4 * blocks = E.control := rfl
  have depthAfter : Q.base + (blocks + 1) ≤ Q.depthBase := by
    unfold RamMacroMinimum.Banks.depthBase RamMacroMinimum.Banks.directoryBase RamMacroMinimum.Banks.powerBase
    omega
  have posAfter : Q.depthBase ≤ Q.positionBase := by unfold RamMacroMinimum.Banks.positionBase; omega
  have microBefore : limit ≤ B.micro.base := B.macroBefore
  have reserved : 4 ≤ Q.base := by omega
  have controlU : RamMicroPrepare.Control (Q.base - 4) B.micro u.data := by
    have keeps (j : Nat) (h : j < 4) : u.data[Q.base - 4 + j]? = s.data[Q.base - 4 + j]? := by
      have below : Q.base - 4 + j < Q.base := by omega
      have belowDepth : Q.base - 4 + j < Q.depthBase := by omega
      have belowPos : Q.base - 4 + j < Q.positionBase := by omega
      exact macroFrame _ (Or.inr (by omega)) (Or.inr (by omega)) (outside_before Q below)
        (Or.inl belowDepth) (Or.inl belowPos)
    exact ⟨by rw [show Q.base - 4 = Q.base - 4 + 0 from rfl, keeps 0 (by decide)]; exact microControl.base,
      by rw [keeps 1 (by decide)]; exact microControl.span,
      by rw [keeps 2 (by decide)]; exact microControl.heights,
      by rw [keeps 3 (by decide)]; exact microControl.descriptor⟩
  obtain ⟨v, setup, base, widthReg, heights, descriptor, dataV⟩ :=
    RamMicroPrepare.run_setupPhase wide input Q B.micro u pointers reserved controlU
  obtain ⟨w, _, microWork, microCost, ranMicro, _, _, micro, returnPtr, microFrame⟩ :=
    MicroTableBuild.run_buildPhase B.micro two input v base widthReg heights descriptor
  let worker := MicroTableBuild.buildPhase (hi := hi) (hw := hw) two
  obtain ⟨z, _, regsZ, dataZ, ranTail, _, _⟩ :=
    run_linked_pair (RamMicroPrepare.setupPhase (hi := hi) (hw := hw) wide) worker.code
      (Nat.zero_lt_of_lt worker.haltFits) setup ranMicro
  let suffix := microTail (hi := hi) (hw := hw) wide
  obtain ⟨t, states, regsT, dataT, ran, trace, peak⟩ :=
    run_linked_pair (eulerMacroPhase (hi := hi) (hw := hw) two) suffix.code
      (Nat.zero_lt_of_lt suffix.haltFits) ranMacro ranTail
  have data : t.data = w.data := dataT.trans dataZ
  have beforeHeights := B.micro.tableBefore
  have beforeDescriptor := B.micro.heightsBefore
  have earlier (a : Nat) (before : a < limit) : t.data[a]? = u.data[a]? := by
    rw [data, microFrame a (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), dataV]
  let short : RamMacroMinimum.Banks blocks (extra + 1) limit := ⟨Q.base, Nat.le_refl _⟩
  have depthBound (j : Fin blocks) : Q.depthBase + j.val < limit := short.depth_fits j
  have posBound (j : Fin blocks) : Q.positionBase + j.val < limit := short.positions_fit j
  have rowsBound : Q.rowsBase ≤ limit := by
    unfold limit RamMacroMinimum.Banks.rowsBase RamMacroMinimum.Banks.positionBase
      RamMacroMinimum.Banks.depthBase RamMacroMinimum.Banks.directoryBase
      RamMacroMinimum.Banks.powerBase RamMacroMinimum.payloadWords
    omega
  have powerBound (l : Fin (extra + 1)) :
      B.euler.macroBank.powerBase + l.val < limit := short.power_fits l
  have directoryBound (l : Fin (extra + 1)) :
      B.euler.macroBank.directoryBase + l.val < limit := short.directory_fits l
  have rowBound (l : Fin (extra + 1)) (j : Fin blocks) :
      B.euler.macroBank.rowBase l + j.val < limit := short.cell_fits l j
  have logBound (j : Nat) (fit : j ≤ blocks) : Q.base + j < limit := short.log_fits fit
  refine ⟨t, states, macroWork + (16 + microWork), by omega, ran, trace, peak,
    ⟨?_, ?_, ?_, ?_, data.symm ▸ micro, ?_⟩, ?_, ?_⟩
  · intro i
    have fit := i.isLt
    have below : E.metadata.source + i.val < Q.base := by omega
    have baseBefore : Q.base < limit := logBound 0 (Nat.zero_le _)
    have belowDepth : E.metadata.source + i.val < Q.depthBase := by omega
    have belowPos : E.metadata.source + i.val < Q.positionBase := by omega
    rw [earlier _ (Nat.lt_trans below baseBefore),
      macroFrame _ (Or.inl (by omega)) (Or.inl (by omega)) (outside_before Q below)
        (Or.inl belowDepth) (Or.inl belowPos)]
    exact euler i
  · intro k
    exact metadata_kept E (fun a bound _ => earlier a (Nat.lt_of_lt_of_le bound rowsBound)) k (published k)
  · intro j fit
    rw [earlier _ (logBound j fit)]
    exact logs j fit
  · refine ⟨minAt, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro l fit
      rw [earlier _ (powerBound l)]
      exact table.power l fit
    · intro l fit
      rw [earlier _ (directoryBound l)]
      exact table.directory l fit
    · intro l j fit
      rw [earlier _ (rowBound l j)]
      exact table.row l j fit
    · intro j
      obtain ⟨minimum, depth, position⟩ := minima j
      exact ⟨minimum, by rw [earlier _ (depthBound j)]; exact depth,
        by rw [earlier _ (posBound j)]; exact position⟩
  · have kept (j : Nat) (fit : j < 3) : t.data[E.control + j]? = s.data[E.control + j]? := by
      have below : E.control + j < Q.base := by omega
      have baseBefore : Q.base < limit := logBound 0 (Nat.zero_le _)
      rw [earlier _ (Nat.lt_trans below baseBefore)]
      have belowDepth : E.control + j < Q.depthBase := by omega
      have belowPos : E.control + j < Q.positionBase := by omega
      exact macroFrame _ (Or.inr (by omega)) (Or.inr (by omega)) (outside_before Q below)
        (Or.inl belowDepth) (Or.inl belowPos)
    exact ⟨by rw [show E.control = E.control + 0 from rfl, kept 0 (by decide)]; exact macroControl.logBase,
      by rw [kept 1 (by decide)]; exact macroControl.logCount,
      by rw [kept 2 (by decide)]; exact macroControl.levels⟩
  · rw [MicroTableBuild.linked_register_eq regsT, MicroTableBuild.linked_register_eq regsZ, returnPtr]
  · intro a h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rw [data, microFrame a h₆ h₇ h₈, dataV, macroFrame a h₁ h₂ h₃ h₄ h₅]

/-- All static-table work is linear at the canonical width, including
the fixed setup that recovers the four microtable arguments. -/
theorem tables_work_linear (length : Nat) (nonempty : 0 < length)
    (levelsFit : extra + 1 ≤ OracleContract.L length) :
    let width := blockWidth length
    let blocks := blockCount length width
    36 * length + 2 + (extra * (18 * blocks + 14) + (5 * blocks + 10) + 10 * (blocks + 1) + 21) +
      16 + (2 ^ width * ((24 * width + 29) * width + 29) + (4 * width + 25)) ≤
        3028 * (length + 1) + 41 := by
  intro width blocks
  have macroWork := RamStaticMacroTables.euler_macro_work_linear (extra := extra) length nonempty levelsFit
  have microWork := MicroTableBuild.build_work_linear length
  change 36 * length + 2 + (extra * (18 * blocks + 14) +
    (5 * blocks + 10) + 10 * (blocks + 1) + 21) ≤ 400 * (length + 1) at macroWork
  change 2 ^ width * ((24 * width + 29) * width + 29) + (4 * width + 25) ≤
    2628 * (length + 1) + 25 at microWork
  omega

/-- Interface of the immutable query banks at their original addresses.
Only information read by the queries is required after construction. -/
structure QueryPayload {length width arenaCap : Nat} (B : Banks length width (extra + 1) arenaCap)
    (input : Input M) (values : Fin length → Nat) (positive : 0 < width) (nonempty : 0 < length) : Prop where
  depths : ∀ i : Fin length, (input.words[B.euler.metadata.source + i.val]?).map Fin.val = some (values i)
  metadata : ∀ k, RamBlockMetadata.BlockPublished B.euler.metadata values k input.words
  micro : RamMicroMinimum.Payload input B.micro.base width
  macroControl : RamMacroPrepare.Control B.euler.control B.euler.macroBank input.words
  macroReady : ∃ (Q : RamMacroMinimum.Banks (blockCount length width) (extra + 1) inputCap),
    ∃ (minAt : Fin (blockCount length width) → Fin length),
      Q.base = B.euler.macroBank.base ∧
      (∀ j, let P := uniformPartition length width positive nonempty
        IsMinimum values (P.start j) (P.stop j) (minAt j)) ∧
      RamMacroMinimum.Payload input Q values minAt
        (SparseMinimumTable.build (fun j => values (minAt j)) extra)

/-- Bind the constructed tables to the existing micro and macro readers
when the immutable input contains those words at the same addresses. -/
theorem Filled.query_payload {length width arenaCap : Nat} {B : Banks length width (extra + 1) arenaCap}
    {input : Input M} {values : Fin length → Nat} {positive : 0 < width} {nonempty : 0 < length}
    (built : Filled B values positive nonempty input.words)
    (macroFits : B.euler.macroBank.base +
      RamMacroMinimum.payloadWords (blockCount length width) (extra + 1) ≤ inputCap)
    (microFits : B.micro.base + RamMicroMinimum.payloadWords width ≤ inputCap)
    (levelsFit : ∀ j, 0 < j → j ≤ blockCount length width → j.log2 < extra + 1) :
    QueryPayload B input values positive nonempty := by
  let Q : RamMacroMinimum.Banks (blockCount length width) (extra + 1) inputCap :=
    ⟨B.euler.macroBank.base, macroFits⟩
  obtain ⟨minAt, rows, minima⟩ := built.minima
  refine ⟨built.depths, built.metadata, MicroTableBuild.Completed.sealed_payload input microFits built.micro,
    built.macroControl, ⟨Q, minAt, rfl, fun j => (minima j).1, ?_⟩⟩
  exact Written.sealed_payload input B.euler.macroBank Q rfl values minAt rows built.log levelsFit
    (fun j => (minima j).2.1) (fun j => (minima j).2.2)

end PaperB.StaticLookup.RamStaticEulerTables
