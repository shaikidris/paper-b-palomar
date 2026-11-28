module

public import PaperB.RamStaticEulerTables

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamStaticEulerSeal

open RamProgram
open RamForestProgram (layout)
open RamStaticEulerTables
open Machine (Word)

variable {bits inputCap workCap extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The immutable range index is the prefix ending at the last retained
microtable cell. The decoded heights and build descriptor are after it. -/
def prefixInput (data : Array (Word bits)) (fits : inputCap ≤ data.size) : Input M where
  words := data.extract 0 inputCap
  size_eq := by simp only [Array.size_extract, Nat.min_eq_left fits, Nat.sub_zero]

theorem prefix_read (data : Array (Word bits)) (fits : inputCap ≤ data.size) {a : Nat}
    (below : a < inputCap) : (prefixInput (hi := hi) (hw := hw) data fits).words[a]? = data[a]? := by
  change (data.extract 0 inputCap)[a]? = data[a]?
  rw [Array.getElem?_extract, Nat.min_eq_left fits, Nat.sub_zero, ite_eq_left below, Nat.zero_add]

private theorem micro_prefix {width arenaCap : Nat} {T : MicroTableBuild.Banks width arenaCap}
    {data retained : Array (Word bits)} (F : MicroTableBuild.Completed T (2 ^ width) data)
    (same : ∀ a < T.base + RamMicroMinimum.payloadWords width, retained[a]? = data[a]?) :
    MicroTableBuild.Completed T (2 ^ width) retained := by
  have dirFit (c : Fin (2 ^ width)) : T.base + c.val < T.base + RamMicroMinimum.payloadWords width := by
    have bound := c.isLt
    have powLe : 2 ^ width ≤ RamMicroMinimum.payloadWords width :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have shapeFit (c : Fin (2 ^ width)) :
      RamMicroMinimum.shapeStart T.base width c.val + width + width * width ≤
        T.base + RamMicroMinimum.payloadWords width := by
    have count := Nat.mul_le_mul_right (width + width * width) (Nat.succ_le_of_lt c.isLt)
    simp only [Nat.succ_mul] at count
    unfold RamMicroMinimum.shapeStart RamMicroMinimum.payloadWords
    simp only [Nat.mul_add, Nat.mul_one] at count ⊢
    omega
  refine ⟨?_, ?_⟩
  · intro c fit
    rw [same _ (dirFit c)]
    exact F.pointer c fit
  · intro c fit
    let row := F.shape c fit
    have room := shapeFit c
    refine ⟨?_, ?_⟩
    · intro i
      have iFit := i.isLt
      have cell : (T.shape c).shapeBase + i.val < T.base + RamMicroMinimum.payloadWords width := by
        change RamMicroMinimum.shapeStart T.base width c.val + i.val < _
        omega
      rw [same _ cell]
      exact row.directory i
    · intro i j
      have jFit := j.isLt
      have rowFit := Nat.mul_le_mul_right width (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at rowFit
      have cell : (T.shape c).answerRow i.val + j.val < T.base + RamMicroMinimum.payloadWords width := by
        change RamMicroMinimum.shapeStart T.base width c.val + width + i.val * width + j.val < _
        omega
      rw [same _ cell]
      exact row.answer i j

/-- An address-preserving retained prefix satisfies the same exact
contracts as the completed construction arena. This proof covers only
the retained cells and works for an independent query scratch capacity. -/
theorem filled_prefix {length width arenaCap : Nat}
    {B : Banks length width (extra + 1) arenaCap} {values : Fin length → Nat}
    {positive : 0 < width} {nonempty : 0 < length} {data retained : Array (Word bits)}
    (F : Filled B values positive nonempty data)
    (same : ∀ a < B.micro.base + RamMicroMinimum.payloadWords width, retained[a]? = data[a]?) :
    Filled B values positive nonempty retained := by
  let blocks := blockCount length width
  let Q := B.euler.macroBank
  let limit := Q.base + RamMacroMinimum.payloadWords blocks (extra + 1)
  have macroBefore : limit ≤ B.micro.base := B.macroBefore
  have keep (a : Nat) (below : a < limit) : retained[a]? = data[a]? := same a (by omega)
  let short : RamMacroMinimum.Banks blocks (extra + 1) limit := ⟨Q.base, Nat.le_refl _⟩
  have rowsBound : Q.rowsBase ≤ limit := by
    unfold limit RamMacroMinimum.Banks.rowsBase RamMacroMinimum.Banks.positionBase
      RamMacroMinimum.Banks.depthBase RamMacroMinimum.Banks.directoryBase
      RamMacroMinimum.Banks.powerBase RamMacroMinimum.payloadWords
    omega
  have powerBound (l : Fin (extra + 1)) :
      B.euler.macroBank.powerBase + l.val < limit := short.power_fits l
  have dirBound (l : Fin (extra + 1)) :
      B.euler.macroBank.directoryBase + l.val < limit := short.directory_fits l
  have rowBound (l : Fin (extra + 1)) (j : Fin blocks) :
      B.euler.macroBank.rowBase l + j.val < limit := short.cell_fits l j
  have depthBound (j : Fin blocks) : B.euler.macroBank.depthBase + j.val < limit := short.depth_fits j
  have posBound (j : Fin blocks) : B.euler.macroBank.positionBase + j.val < limit := short.positions_fit j
  have logsBound (j : Nat) (le : j ≤ blocks) : B.euler.macroBank.base + j < limit := short.log_fits le
  refine ⟨?_, ?_, ?_, ?_, micro_prefix F.micro same, ?_⟩
  · intro i
    have fit := i.isLt
    have before := B.euler.controlBefore
    have owners := B.euler.metadata.ownerBefore
    have after : B.euler.macroBank.base < limit := logsBound 0 (Nat.zero_le _)
    rw [keep _ (by omega)]
    exact F.depths i
  · intro k
    exact RamStaticMacroTables.metadata_kept B.euler (fun a bound _ =>
      keep a (Nat.lt_of_lt_of_le bound rowsBound)) k (F.metadata k)
  · intro j le
    rw [keep _ (logsBound j le)]
    exact F.log j le
  · obtain ⟨minAt, rows, minima⟩ := F.minima
    refine ⟨minAt, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro l fit
      rw [keep _ (powerBound l)]
      exact rows.power l fit
    · intro l fit
      rw [keep _ (dirBound l)]
      exact rows.directory l fit
    · intro l j fit
      rw [keep _ (rowBound l j)]
      exact rows.row l j fit
    · intro j
      obtain ⟨best, depth, position⟩ := minima j
      exact ⟨best, by rw [keep _ (depthBound j)]; exact depth, by rw [keep _ (posBound j)]; exact position⟩

  · have retainedControl (j : Nat) (fit : j < 3) :
        retained[B.euler.control + j]? = data[B.euler.control + j]? := by
      have before := B.euler.controlBefore
      have baseLt : Q.base < limit := logsBound 0 (Nat.zero_le _)
      change B.euler.control + 3 ≤ Q.base at before
      exact keep _ (by omega)
    exact ⟨by rw [show B.euler.control = B.euler.control + 0 from rfl, retainedControl 0 (by decide)]
              exact F.macroControl.logBase,
      by rw [retainedControl 1 (by decide)]; exact F.macroControl.logCount,
      by rw [retainedControl 2 (by decide)]; exact F.macroControl.levels⟩

theorem prefix_query_payload {length width arenaCap : Nat}
    {B : Banks length width (extra + 1) arenaCap} {values : Fin length → Nat}
    {positive : 0 < width} {nonempty : 0 < length} {data : Array (Word bits)}
    (F : Filled B values positive nonempty data) (fits : inputCap ≤ data.size)
    (retains : B.micro.base + RamMicroMinimum.payloadWords width ≤ inputCap)
    (levelsFit : ∀ j, 0 < j → j ≤ blockCount length width → j.log2 < extra + 1) :
    QueryPayload B (prefixInput (hi := hi) (hw := hw) data fits) values positive nonempty := by
  have copied := filled_prefix F (retained := (prefixInput (hi := hi) (hw := hw) data fits).words)
    (fun a below => prefix_read data fits (Nat.lt_of_lt_of_le below retains))
  exact copied.query_payload (Nat.le_trans B.macroBefore (Nat.le_trans (Nat.le_add_right _ _) retains)) retains levelsFit

end PaperB.StaticLookup.RamStaticEulerSeal
