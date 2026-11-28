module

public import PaperB.RamMacroPrepare
public import PaperB.RamStaticLogTable
public import PaperB.RamBlockMetadata

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamStaticMacroTables

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamMacroMinimum
open MacroSparseBuild (Written SparseFrame ResultPointers)
open RamMacroPrepare (Control)

variable {bits inputCap workCap blocks extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def sparseTail (wide : 2 < 2 ^ bits) : Phase M :=
  (RamMacroPrepare.sparseSetupPhase (hi := hi) (hw := hw)).link (MacroSparseBuild.buildPhase (by omega))

private def logTail (wide : 2 < 2 ^ bits) : Phase M :=
  (RamLogTable.buildPhase (hi := hi) (hw := hw) wide).link (sparseTail wide)

/-- Read the control record, fill the log column, prepare the sparse
bank pointers and build the sparse block table in the same arena. -/
def macroPhase (wide : 2 < 2 ^ bits) : Phase M :=
  (RamMacroPrepare.logSetupPhase (hi := hi) (hw := hw) (by omega)).link (logTail wide)

def Outside (B : Banks blocks (extra + 1) workCap) (a : Nat) : Prop :=
  (a < B.base ∨ B.base + (blocks + 1) ≤ a) ∧ SparseFrame B a

theorem outside_before (B : Banks blocks (extra + 1) workCap) {a : Nat}
    (before : a < B.base) : Outside B a := by
  have power : B.base ≤ B.powerBase := by unfold Banks.powerBase; omega
  have directory : B.powerBase ≤ B.directoryBase := by unfold Banks.directoryBase; omega
  have depths : B.directoryBase ≤ B.depthBase := by unfold Banks.depthBase; omega
  have positions : B.depthBase ≤ B.positionBase := by unfold Banks.positionBase; omega
  have rows : B.positionBase ≤ B.rowsBase := by unfold Banks.rowsBase; omega
  exact ⟨Or.inl before, Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩

theorem outside_depth (B : Banks blocks (extra + 1) workCap) (k : Fin blocks) :
    Outside B (B.depthBase + k.val) := by
  have fit := k.isLt
  unfold Outside SparseFrame Banks.rowsBase Banks.positionBase Banks.depthBase Banks.directoryBase Banks.powerBase
  exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inl (by omega)⟩

theorem outside_position (B : Banks blocks (extra + 1) workCap) (k : Fin blocks) :
    Outside B (B.positionBase + k.val) := by
  have fit := k.isLt
  unfold Outside SparseFrame Banks.rowsBase Banks.positionBase Banks.depthBase Banks.directoryBase Banks.powerBase
  exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inl (by omega)⟩

/-- All macro lookup banks are constructed on one trace, with the
preexisting block minima and other arena words preserved. -/
theorem run_macroPhase (wide : 2 < 2 ^ bits) (input : Input M)
    (addr : Nat) (B : Banks blocks (extra + 1) workCap) (values : Fin blocks → Nat) (s : State M)
    (ptr : (reg s 10).val = addr) (configBefore : addr + 3 ≤ B.base)
    (control : Control addr B s.data)
    (depths : ∀ j : Fin blocks, (s.data[B.depthBase + j.val]?).map Fin.val = some (values j))
    (capacity : B.base + payloadWords blocks (extra + 1) < 2 ^ bits)
    (maxWidth : 2 ^ extra ≤ blocks + 1) :
    ∃ t states work,
      work ≤ extra * (18 * blocks + 14) + (5 * blocks + 10) + 10 * (blocks + 1) + 21 ∧
      run (macroPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (macroPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Written B (SparseMinimumTable.build values extra) (extra + 1) t.data ∧
      (∀ j ≤ blocks, (t.data[B.base + j]?).map Fin.val = some j.log2) ∧
      (∀ a, Outside B a → t.data[a]? = s.data[a]?) ∧ ResultPointers B t := by
  have wordOne : 1 < 2 ^ bits := by omega
  have logFit : B.base + (blocks + 1) ≤ workCap := by
    have := B.fits
    unfold payloadWords at this
    omega
  have configFit : addr + 3 ≤ workCap := by omega
  obtain ⟨a, setup, base, count, one, addrA, frameA⟩ :=
    RamMacroPrepare.run_logSetup wordOne input addr B s ptr configFit control
  obtain ⟨b, _, logWork, logCost, logPass, _, _, _, logs, logFrame, keep⟩ :=
    RamLogTable.run_buildPhase wide input a B.base (blocks + 1) base count logFit
  have configB : Control addr B b.data := by
    refine ⟨?_, ?_, ?_⟩
    · rw [logFrame _ (Or.inl (by omega)), frameA]
      exact control.logBase
    · rw [logFrame _ (Or.inl (by omega)), frameA]
      exact control.logCount
    · rw [logFrame _ (Or.inl (by omega)), frameA]
      exact control.levels
  obtain ⟨c, sparseSetup, depth, row, blockCount, power, dir, endDir, frameC⟩ :=
    RamMacroPrepare.run_sparseSetup wide input addr B b
      (by rw [keep 10 (by decide), addrA]) configFit configB
      (by rw [keep 0 (by decide), base]) (by rw [keep 1 (by decide), count])
      (by rw [keep 9 (by decide), one]) capacity
  have depthsC (j : Fin blocks) : (c.data[B.depthBase + j.val]?).map Fin.val = some (values j) := by
    rw [frameC, logFrame _ (outside_depth B j).1, frameA]
    exact depths j
  obtain ⟨d, _, sparseWork, sparseCost, sparse, _, _, rows, sparseFrame, pointers⟩ :=
    MacroSparseBuild.run_buildPhase B values wordOne input c depthsC
      depth row blockCount power dir endDir capacity maxWidth
  let worker := MacroSparseBuild.buildPhase (hi := hi) (hw := hw) wordOne
  obtain ⟨u, _, regsU, dataU, runSparse, _, _⟩ :=
    run_linked_pair (RamMacroPrepare.sparseSetupPhase (hi := hi) (hw := hw)) worker.code
      (Nat.zero_lt_of_lt worker.haltFits) sparseSetup sparse
  let second := sparseTail (hi := hi) (hw := hw) wide
  obtain ⟨v, _, regsV, dataV, runLog, _, _⟩ :=
    run_linked_pair (RamLogTable.buildPhase (hi := hi) (hw := hw) wide) second.code
      (Nat.zero_lt_of_lt second.haltFits) logPass runSparse
  let first := logTail (hi := hi) (hw := hw) wide
  obtain ⟨t, states, regsT, dataT, ran, trace, peak⟩ :=
    run_linked_pair (RamMacroPrepare.logSetupPhase (hi := hi) (hw := hw) wordOne) first.code
      (Nat.zero_lt_of_lt first.haltFits) setup runLog
  have data : t.data = d.data := dataT.trans (dataV.trans dataU)
  refine ⟨t, states, 5 + (logWork + (11 + sparseWork)), by omega, ran, trace, peak, data.symm ▸ rows, ?_, ?_, pointers.ofRegsEq (regsT.trans (regsV.trans regsU))⟩
  · intro j le
    have sparseOutside : SparseFrame B (B.base + j) := by
      unfold SparseFrame Banks.rowsBase Banks.positionBase Banks.depthBase Banks.directoryBase Banks.powerBase
      exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
    rw [data, sparseFrame _ sparseOutside, frameC]
    exact logs j (by omega)
  · intro addr ⟨outsideLog, outsideSparse⟩
    rw [data, sparseFrame addr outsideSparse, frameC, logFrame addr outsideLog, frameA]

/-- The metadata writer fills the actual source banks of the macro table.
A control record sits between the block descriptors and the log column. -/
structure EulerLayout (length width levels capacity : Nat) where
  metadata : RamBlockMetadata.Banks length (blockCount length width) capacity
  macroBank : Banks (blockCount length width) levels capacity
  depths : metadata.depthMinimum = macroBank.depthBase
  positions : metadata.positionMinimum = macroBank.positionBase
  controlBefore : metadata.descriptor + 4 * blockCount length width + 3 ≤ macroBank.base

def EulerLayout.control {length width levels capacity : Nat}
    (B : EulerLayout length width levels capacity) : Nat :=
  B.metadata.descriptor + 4 * blockCount length width

def eulerMacroPhase (wide : 2 < 2 ^ bits) : Phase M :=
  (RamBlockMetadata.metadataPhase (hi := hi) (hw := hw) (by omega)).link (macroPhase wide)

theorem metadata_kept {length width : Nat}
    (B : EulerLayout length width (extra + 1) workCap) {values : Fin length → Nat}
    {old final : Array (Machine.Word bits)}
    (frame : ∀ a, a < B.macroBank.rowsBase → Outside B.macroBank a → final[a]? = old[a]?)
    (k : Fin (blockCount length width))
    (published : RamBlockMetadata.BlockPublished B.metadata values k old) :
    RamBlockMetadata.BlockPublished B.metadata values k final := by
  obtain ⟨p, fit, short, best, row⟩ := published.minPos
  have count := k.isLt
  have before := B.controlBefore
  have ownerBefore := B.metadata.ownerBefore
  have rowsAfterBase : B.macroBank.base ≤ B.macroBank.rowsBase := by
    unfold Banks.rowsBase Banks.positionBase Banks.depthBase Banks.directoryBase Banks.powerBase
    omega
  have descriptor (d : Nat) (fits : d < 4) :
      final[B.metadata.descriptor + 4 * k.val + d]? = old[B.metadata.descriptor + 4 * k.val + d]? :=
    frame _ (by omega) (outside_before B.macroBank (by omega))
  have minDepth : final[B.metadata.depthMinimum + k.val]? = old[B.metadata.depthMinimum + k.val]? := by
    rw [B.depths]
    exact frame _ (by unfold Banks.rowsBase Banks.positionBase; omega) (outside_depth B.macroBank k)
  have minPosition : final[B.metadata.positionMinimum + k.val]? = old[B.metadata.positionMinimum + k.val]? := by
    rw [B.positions]
    exact frame _ (by unfold Banks.rowsBase; omega) (outside_position B.macroBank k)
  refine ⟨⟨p, fit, short, best, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [show B.metadata.descriptor + 4 * k.val = B.metadata.descriptor + 4 * k.val + 0 from rfl,
      descriptor 0 (by decide)]
    exact row.start
  · rw [descriptor 1 (by decide)]
    exact row.stop
  · rw [descriptor 2 (by decide)]
    exact row.code
  · rw [descriptor 3 (by decide)]
    exact row.positionCell
  · rw [minDepth]
    exact row.minimumDepth
  · rw [minPosition]
    exact row.minimumPosition
  · intro i lower upper
    have below : i < length := by omega
    rw [frame _ (by omega) (outside_before B.macroBank (by omega))]
    exact row.owner i lower upper

/-- Build the Euler metadata and all macro tables without materializing
a second copy of the block minima. The single final arena already has
the shape and owner data needed by the micro reader. -/
theorem run_eulerMacroPhase (wide : 2 < 2 ^ bits) (input : Input M)
    {length width : Nat} (B : EulerLayout length width (extra + 1) workCap)
    (values : Fin length → Nat) (s : State M)
    (positive : 0 < width) (nonempty : 0 < length) (widthFits : width ≤ bits)
    (cursorFits : length + width < 2 ^ bits)
    (capacity : B.macroBank.base + payloadWords (blockCount length width) (extra + 1) < 2 ^ bits)
    (maxWidth : 2 ^ extra ≤ blockCount length width + 1)
    (source : (reg s 0).val = B.metadata.source) (start : (reg s 1).val = 0)
    (desc : (reg s 10).val = B.metadata.descriptor)
    (depthReg : (reg s 11).val = B.metadata.depthMinimum)
    (posReg : (reg s 12).val = B.metadata.positionMinimum)
    (size : (reg s 13).val = length) (span : (reg s 14).val = width)
    (control : Control B.control B.macroBank s.data)
    (euler : ∀ i : Fin length, (s.data[B.metadata.source + i.val]?).map Fin.val = some (values i)) :
    let blocks := blockCount length width
    ∃ t states work,
      work ≤ 36 * length + 2 + (extra * (18 * blocks + 14) +
        (5 * blocks + 10) + 10 * (blocks + 1) + 21) ∧
      run (eulerMacroPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (eulerMacroPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ k, RamBlockMetadata.BlockPublished B.metadata values k t.data) ∧
      (∀ j ≤ blocks, (t.data[B.macroBank.base + j]?).map Fin.val = some j.log2) ∧
      (∃ minAt : Fin blocks → Fin length,
        Written B.macroBank (SparseMinimumTable.build (fun j => values (minAt j)) extra)
          (extra + 1) t.data ∧
        ∀ j, let P := uniformPartition length width positive nonempty
          IsMinimum values (P.start j) (P.stop j) (minAt j) ∧
          (t.data[B.macroBank.depthBase + j.val]?).map Fin.val = some (values (minAt j)) ∧
          (t.data[B.macroBank.positionBase + j.val]?).map Fin.val = some (minAt j).val) ∧
      (∀ a, (a < B.metadata.source + length ∨ B.metadata.source + 2 * length ≤ a) →
        (a < B.metadata.descriptor ∨ B.control ≤ a) → Outside B.macroBank a →
        (a < B.macroBank.depthBase ∨ B.macroBank.depthBase + blocks ≤ a) →
        (a < B.macroBank.positionBase ∨ B.macroBank.positionBase + blocks ≤ a) → t.data[a]? = s.data[a]?) ∧ ResultPointers B.macroBank t := by
  let blocks := blockCount length width
  have one : 1 < 2 ^ bits := by omega
  have cap : B.metadata.positionMinimum + blocks < 2 ^ bits := by
    rw [B.positions]
    unfold Banks.positionBase Banks.depthBase Banks.directoryBase Banks.powerBase payloadWords at *
    omega
  obtain ⟨u, _, metaWork, metaCost, ranMeta, _, _, published, ptr, metaFrame⟩ :=
    RamBlockMetadata.run_metadataCode one input B.metadata values s positive nonempty widthFits
      cursorFits cap source start desc depthReg posReg size span euler
  have configBefore : B.control + 3 ≤ B.macroBank.base := B.controlBefore
  have controlU : Control B.control B.macroBank u.data := by
    have descStart := B.metadata.ownerBefore
    have depthStart : B.macroBank.base ≤ B.metadata.depthMinimum := by
      rw [B.depths]
      unfold Banks.depthBase Banks.directoryBase Banks.powerBase
      omega
    have posStart : B.macroBank.base ≤ B.metadata.positionMinimum := by
      rw [B.positions]
      unfold Banks.positionBase Banks.depthBase Banks.directoryBase Banks.powerBase
      omega
    have keep (j : Nat) (hj : j < 3) : u.data[B.control + j]? = s.data[B.control + j]? := by
      apply metaFrame
      · exact Or.inr (by unfold EulerLayout.control; omega)
      · exact Or.inr (by unfold EulerLayout.control; omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    exact ⟨by rw [show B.control = B.control + 0 from rfl, keep 0 (by decide)]; exact control.logBase,
      by rw [keep 1 (by decide)]; exact control.logCount,
      by rw [keep 2 (by decide)]; exact control.levels⟩
  obtain ⟨minAt, minima⟩ := RamBlockMetadata.macro_readback positive nonempty published
  have macroDepths (j : Fin blocks) :
      (u.data[B.macroBank.depthBase + j.val]?).map Fin.val = some (values (minAt j)) := by
    rw [← B.depths]
    exact (minima j).2.1
  obtain ⟨v, _, macroWork, macroCost, ranMacro, _, _, rows, logs, macroFrame, pointers⟩ :=
    run_macroPhase wide input B.control B.macroBank (fun j => values (minAt j)) u
      ptr configBefore controlU macroDepths capacity maxWidth
  let tail := macroPhase (hi := hi) (hw := hw) wide
  obtain ⟨t, states, regs, data, ran, trace, peak⟩ :=
    run_linked_pair (RamBlockMetadata.metadataPhase (hi := hi) (hw := hw) one) tail.code
      (Nat.zero_lt_of_lt tail.haltFits) ranMeta ranMacro
  refine ⟨t, states, metaWork + macroWork, by omega, ran, trace, peak, ?_, ?_, ?_, ?_, pointers.ofRegsEq regs⟩
  · intro k
    rw [data]
    exact metadata_kept B (fun a _ => macroFrame a) k (published k)
  · intro j fit
    rw [data]
    exact logs j fit
  · refine ⟨minAt, data.symm ▸ rows, ?_⟩
    intro j
    obtain ⟨minimizes, md, mp⟩ := minima j
    refine ⟨minimizes, ?_, ?_⟩
    · rw [data, macroFrame _ (outside_depth B.macroBank j), ← B.depths]
      exact md
    · rw [data, macroFrame _ (outside_position B.macroBank j), ← B.positions]
      exact mp
  · intro addr hOwner hDesc hMacro hDepth hPos
    rw [data, macroFrame addr hMacro]
    exact metaFrame addr hOwner hDesc (B.depths.symm ▸ hDepth) (B.positions.symm ▸ hPos)

/-- At the canonical block width, charge the metadata sweep, the log
column and every sparse row to the Euler length. -/
theorem euler_macro_work_linear (length : Nat) (nonempty : 0 < length)
    (levelsFit : extra + 1 ≤ OracleContract.L length) :
    let blocks := blockCount length (blockWidth length)
    36 * length + 2 + (extra * (18 * blocks + 14) + (5 * blocks + 10) +
      10 * (blocks + 1) + 21) ≤ 400 * (length + 1) := by
  intro blocks
  have packing : blocks ≤ length / blockWidth length + 1 := by
    unfold blocks blockCount
    exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _))
  have count : blocks ≤ length := by
    have div := Nat.div_le_self (length - 1) (blockWidth length)
    unfold blocks blockCount
    omega
  have sparse := MacroSparseBuild.build_work_linear (fun _ : Fin blocks => 0) length packing levelsFit
  omega

end PaperB.StaticLookup.RamStaticMacroTables
