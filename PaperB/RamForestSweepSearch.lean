module

public import PaperB.RamForestSweepProbe
public import PaperB.RamForestCutoffSweep

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.Sweep

open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram.RawBuild
open PaperB.LabelledQuotient
open PaperB.ForestHead (Vertex probe measuredLog)
open PaperB.ForestDictionary (Rows)
open _root_.EX24 (Config selectors)
open _root_.EX24.PreStep (Embedding boundedJumpParent)
open _root_.EX24.PreparedSweep (orderedConfig)

inductive SearchMode (bits : Nat) where
  | legacy
  | cutoff (wide : 30 ≤ 2 ^ bits)

namespace SearchMode

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

def block (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits) (h8 : 8 ≤ 2 ^ bits)
    (mode : SearchMode bits) (pc after : Nat) : List (Instr bits 15) :=
  match mode with
  | .legacy => sweepBSBlock (hi := hi) (hw := hw) h8 pc after
  | .cutoff wide => CutoffRowLoop.searchCode hi hw wide pc after

theorem block_nonHalt (h8 : 8 ≤ 2 ^ bits) (mode : SearchMode bits) (pc after : Nat) :
    (block hi hw h8 mode pc after).all (@nonHalt bits L) = true := by
  cases mode with
  | legacy => exact sweepBSBlock_nonHalt h8 pc after
  | cutoff wide => exact CutoffRowLoop.searchCode_nonHalt wide pc after

theorem block_length (h8 : 8 ≤ 2 ^ bits) (mode : SearchMode bits) (pc after : Nat) :
    (block hi hw h8 mode pc after).length = (block hi hw h8 mode 0 0).length := by
  cases mode with
  | legacy => exact sweepBSBlock_length h8 pc after
  | cutoff wide => rw [block, block, CutoffRowLoop.searchCode_length, CutoffRowLoop.searchCode_length]

def factor (mode : SearchMode bits) (logBound : Nat) : Nat :=
  match mode with
  | .legacy => (logBound + 1) ^ 2
  | .cutoff _ => logBound + 1

theorem le_factor (mode : SearchMode bits) (n : Nat) : n + 1 ≤ mode.factor n := by
  cases mode with
  | legacy =>
    rw [factor, Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  | cutoff => exact Nat.le_refl _

/-- The optimized sweep needs the canonical embedding of the processed
ranks. This proposition has no representation in its RAM state. -/
def Invariant {H : LabelledQuotient} (mode : SearchMode bits) (c : Config H)
    (s : _root_.EX24.State H) {F : JumpForest} (valid : ValidJumpForest F)
    (rank : Vertex H → Nat) (idx : Nat) : Prop :=
  match mode with
  | .legacy => True
  | .cutoff _ => H.IsFlat ∧ Nonempty (Embedding c s F rank (boundedJumpParent valid)
      (fun v => rank v < idx))

theorem run_block (h8 : 8 ≤ 2 ^ bits) (mode : SearchMode bits)
    {code : Program L} {input : Input L}
    {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {rows dictRows : Rows H} {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
    {F : JumpForest} {sRef : _root_.EX24.State H} {idx : Nat} {s : State L}
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large) F sRef idx s)
    (modeInv : mode.Invariant (orderedConfig dictRows large) sRef inv.records.valid rank idx)
    (hWork : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (hidx : idx < H.vertexCount) {pc after : Nat}
    (afterFits : after < code.size) (room : pc + (block hi hw h8 mode pc after).length < code.size)
    (p : Placed code pc (block hi hw h8 mode pc after))
    {y m : Vertex H} (yRank : rank y = idx) (latest : H.HasQuotientArc m y)
    {rowLo rowHi : Nat} (ordered : rowLo ≤ rowHi) (rowEnd : rowHi ≤ H.arcCount)
    (diff : rowHi - rowLo = (rows.row y).length)
    (row : ∀ i : Fin (rows.row y).length,
      (s.data[predBufBase H.vertexCount H.arcCount + rowLo + i.val]?).map Fin.val =
        some ((rows.row y)[i.val]'i.isLt).val)
    (atPC : s.pc = pc) (zero : (reg s rZero).val = 0) (one : (reg s rOne).val = 1)
    (lo : (s.data[slLoBS]?).map Fin.val = some 0)
    (hiCell : (s.data[slHiBS]?).map Fin.val = some (F.depthOf (sRef.labelAt m.val) + 1))
    (mCell : (s.data[slMNode]?).map Fin.val = some (sRef.labelAt m.val))
    (startCell : (s.data[slRowLo]?).map Fin.val = some rowLo)
    (endCell : (s.data[slRowHi]?).map Fin.val = some rowHi) :
    let cut := (measuredLog (probe (selectors (orderedConfig dictRows large) sRef) (rows.row y) m)
      (F.depthOf (sRef.labelAt m.val) + 1)).cut
    ∃ t k, k ≤ 400 * ((rows.row y).length + 1) * mode.factor (OracleContract.L H.vertexCount) ∧
      Steps code input k s t ∧ t.pc = after ∧ (reg t rZero).val = 0 ∧ (reg t rOne).val = 1 ∧
      (t.data[slLoBS]?).map Fin.val = some cut ∧
      ∀ w, w = slLoBS ∨ w = slHiBS ∨ w = slMidBS ∨ w = slAncNode ∨ w = slPredJ ∨
        t.data[w]? = s.data[w]? := by
  let d := (rows.row y).length
  let lev := OracleContract.L H.vertexCount
  cases mode with
  | legacy =>
    obtain ⟨t, k, time, run, tp, tz, to, ans, frame⟩ :=
      sweepBSBlock_step h8 (input := input) inv hWork hidx afterFits room p ordered rowEnd diff row
        atPC zero one lo hiCell mCell startCell endCell
    have term : lev * (d + 1) * (175 + 60 * (lev + 1)) ≤
        235 * ((d + 1) * (lev + 1) ^ 2) := by
      calc
        _ ≤ ((lev + 1) * (d + 1)) * (235 * (lev + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _)) (by omega)
        _ = _ := by simp only [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have base : 35 ≤ 165 * ((d + 1) * (lev + 1) ^ 2) :=
      Nat.le_trans (by decide) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))))
    refine ⟨t, k, ?_, run, tp, tz, to, ans, frame⟩
    change k ≤ 400 * (d + 1) * (lev + 1) ^ 2
    change k ≤ 35 + lev * (d + 1) * (175 + 60 * (lev + 1)) at time
    rw [Nat.mul_assoc]
    omega
  | cutoff wide =>
    obtain ⟨flat, ⟨E⟩⟩ := modeInv
    have headE : Embedding (orderedConfig dictRows large) sRef F rank
        (boundedJumpParent inv.records.valid) (fun v => rank v < rank y) := by
      rw [yRank]
      exact E
    have distinct : ∀ u v : Vertex H, rank u = rank v → u = v :=
      fun _ _ h => distinctRanks_of_stage1 inv.stage1 h
    have ready := packed_ready_of_embedding inv headE inv.stage1.rank_arc distinct flat latest
    obtain ⟨t, k, time, run, tp, ans, tz, to, frame⟩ :=
      sweepCutoffBlock_step input wide inv hWork ready ordered diff row p atPC room afterFits zero one
        startCell endCell mCell hiCell
    have charged : d * (336 * lev + 175) ≤ 336 * (d * (lev + 1)) := by
      calc
        _ ≤ d * (336 * (lev + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm d, Nat.mul_assoc]
    refine ⟨t, k, ?_, run, tp, tz, to, ans, fun w => ?_⟩
    · change k ≤ 400 * (d + 1) * (lev + 1)
      change k ≤ 14 + d * (336 * lev + 175) at time
      rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
      omega
    · by_cases hj : w = slPredJ
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hj))))
      · by_cases hm : w = slLoBS
        · exact Or.inl hm
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (frame w hj hm)))))

end SearchMode

end PaperB.RamForestProgram.Sweep
