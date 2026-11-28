module

public import PaperB.RamDepthSeekFrame
public import PaperB.RamForestSweepBase
public import PaperB.StaticEulerLevel

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.SampledJumpCell

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout registers)
open RamForestProgram.DepthSeek
open RamForestProgram.Sweep (step_storeData_val)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def seekPhase : Phase M :=
  Phase.ofLast depthLookupProgram 28 (by rfl') (by rfl') (by rfl')

private def stampCode : Program M := #[.storeData 6 registers.ptr, .halt]

private def stampPhase : Phase M :=
  Phase.ofLast (stampCode (hi := hi) (hw := hw)) 1 rfl rfl rfl

private theorem run_stamp (input : Input M) (s : State M) (addr value : Nat)
    (pointer : (reg s 6).val = addr) (fits : addr < workCap)
    (node : (reg s registers.ptr).val = value) :
    ∃ t, run (stampPhase (hi := hi) (hw := hw)).code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      (t.data[addr]?).map Fin.val = some value ∧
      (∀ j, j ≠ addr → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, reg t r = reg s r) := by
  let code := stampCode (hi := hi) (hw := hw)
  obtain ⟨t, write, pos, data, frame, stable⟩ := step_storeData_val (input := input)
    (code := code) (s := Phase.initial s) (addrReg := 6) (src := registers.ptr)
    rfl (by change 1 < 2; decide) (by change (reg s 6).val < workCap; rwa [pointer])
  have halt : step code input t = some (.halted t) :=
    step_halt_at (by rw [pos]; rfl)
  exact ⟨t, (Steps.cons write (.zero t)).halts halt,
    by change (t.data[addr]?).map Fin.val = some value
       change (t.data[(reg s 6).val]?).map Fin.val = some (reg s registers.ptr).val at data
       rwa [pointer, node] at data,
    fun j other => frame j (by change j ≠ (reg s 6).val; rwa [pointer]), stable⟩

/-- Use the existing logarithmic seek during construction and store
    its result in one reserved jump-table cell. -/
def jumpCellPhase : Phase M :=
  (seekPhase (hi := hi) (hw := hw)).link stampPhase

theorem run_jumpCell (input : Input M) {base node address power : Nat} (F : JumpForest) (s : State M)
    (records : Records base F s.data) (nodeFit : node < F.size)
    (validPower : power ≤ F.depthOf node)
    (fixed : Fixed base (F.depthOf node - power) s)
    (start : (reg s registers.ptr).val = node)
    (destination : (reg s 6).val = address) (fits : address < workCap)
    (nodes exponent : Nat) (sizeBound : F.numInserted ≤ nodes) (wordBound : nodes + 2 ≤ 2 ^ exponent) :
    ∃ t states work answer, work ≤ 60 * exponent + 9 ∧ answer < F.size ∧
      IsAncestor F answer node ∧ F.depthOf answer + power = F.depthOf node ∧
      run (jumpCellPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (jumpCellPhase (hi := hi) (hw := hw)).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (t.data[address]?).map Fin.val = some answer ∧
      (∀ j, j ≠ address → t.data[j]? = s.data[j]?) := by
  let target := F.depthOf node - power
  obtain ⟨u, _, seekWork, bound, sought, got, memory, _, _⟩ :=
    run_depth_lookup input s fixed records nodeFit start nodes exponent sizeBound wordBound
  have addressU : (reg u 6).val = address := by
    rw [depthLookup_register_frame input sought 6 (by decide), destination]
  obtain ⟨v, stamped, read, frame, _⟩ :=
    run_stamp input u address (F.ancestorAtDepth node target) addressU fits got
  let suffix := stampPhase (hi := hi) (hw := hw)
  obtain ⟨t, states, _, same, ran, trace, peak⟩ :=
    run_linked_pair (seekPhase (hi := hi) (hw := hw)) suffix.code
      (Nat.zero_lt_of_lt suffix.haltFits) sought stamped
  obtain ⟨within, ancestor, level⟩ :=
    records.valid.ancestorAtDepth_spec nodeFit (show target ≤ F.depthOf node from Nat.sub_le _ _)
  exact ⟨t, states, seekWork + 2, F.ancestorAtDepth node target, by omega, within, ancestor,
    by rw [level]; exact Nat.sub_add_cancel validPower, ran, trace, peak,
    by rw [same]; exact read, fun j other => by rw [same, frame j other, memory]⟩

/-- The parent, depth and jump bases are live across the worker, along
    with the sampled vertex, row end, power and output cursor. -/
theorem jumpCell_register_frame (input : Input M) {s t : State M} {work : Nat}
    (execution : run (jumpCellPhase (hi := hi) (hw := hw)).code input work
      (Phase.initial s) = some ⟨t, work⟩)
    (r : Fin 15) (saved : r ∈ ([1, 5, 6, 7, 9, 11, 12, 13, 14] : List (Fin 15))) :
    reg t r = reg s r := by
  apply run_register_frame execution r
  unfold jumpCellPhase
  apply link_register_frame
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at saved
    rcases saved with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at saved
    rcases saved with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl'

/-- Charging a logarithmic seek per retained sampled entry stays within
    the single-log construction budget. -/
theorem seek_budget (n exponent : Nat) :
    (blockCount n (blockWidth n) * OracleContract.L n) * (60 * exponent + 9) ≤
      (9 * (n + 1)) * (60 * exponent + 9) :=
  Nat.mul_le_mul_right _ (boundaryJumpCells_le n)

end PaperB.StaticLookup.SampledJumpCell
