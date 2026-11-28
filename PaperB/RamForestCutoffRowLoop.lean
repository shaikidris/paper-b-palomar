module

public import PaperB.RamForestCutoffRowControl

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.CutoffRowLoop

open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram.Sweep (slPredJ slLoBS slRowLo slRowHi slHiBS word_mem_eq_of_map_val
  relocatedSubroutine placed_append_left placed_append_right placed_right_eq)
open PaperB.RamForestProgram.CutoffRowInput (Cells cutoffCode cutoffCode_nonHalt run_cutoff)
open PaperB.RamForestProgram.CutoffRowControl (Frame frame_of_data header header_length header_nonHalt
  advance advance_length advance_nonHalt run_header run_advance
  initCode initialize_length initialize_nonHalt run_initialize)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

def advancePC (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits)
    (width : 30 ≤ 2 ^ bits) (pc : Nat) : Nat :=
  pc + 5 + (cutoffCode hi hw width 0 0).length

theorem cutoff_length (width : 30 ≤ 2 ^ bits) (pc ret : Nat) :
    (cutoffCode hi hw width pc ret).length = (cutoffCode hi hw width 0 0).length := by
  simp only [cutoffCode, relocatedSubroutine, List.length_append, List.length_map]

def code (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits)
    (width : 30 ≤ 2 ^ bits) (pc after : Nat) : List (Instr bits 15) :=
  let tail := advancePC hi hw width pc
  header width pc after ++ (cutoffCode hi hw width (pc + 5) tail ++ advance width tail pc)

theorem code_nonHalt (width : 30 ≤ 2 ^ bits) (pc after : Nat) :
    (code hi hw width pc after).all (@nonHalt bits L) = true := by
  simp only [code, List.all_append, header_nonHalt, cutoffCode_nonHalt, advance_nonHalt, Bool.and_self]

theorem code_length (width : 30 ≤ 2 ^ bits) (pc after : Nat) :
    (code hi hw width pc after).length = 5 + ((cutoffCode hi hw width 0 0).length + 9) := by
  simp only [code, List.length_append, header_length, cutoff_length, advance_length]

/-- On a prepared row, each iterative visit reads one predecessor,
runs its cutoff and updates the minimum. The loop stops exactly at the
row's exclusive end, retaining the minimum in the old parent band's slot. -/
theorem run_loop (input : Input L) {prog : Program L} {initial : State L}
    (width : 30 ≤ 2 ^ bits) {pc after first stop predBase labelBase base left right c : Nat}
    {F : JumpForest} {endpoints : Nat → Nat × Nat} {cutAt : Nat → Nat}
    (p : Placed prog pc (code hi hw width pc after))
    (room : advancePC hi hw width pc + 8 < prog.size) (afterFits : after < prog.size)
    (scratch : slPredJ < workCap)
    (endCell : (initial.data[slRowHi]?).map Fin.val = some stop)
    (entries : ∀ {s : State L}, Frame initial s → ∀ j, first ≤ j → j < stop →
      ∃ u z, Cells j predBase labelBase base left right c z u F endpoints s ∧
        cutAt j ≤ F.depthOf c ∧
        ∀ a, IsAncestor F a c →
          ((IsAncestor F a z ∨ (endpoints a).1 = u + 1 ∨ (endpoints a).2 = u) ↔
            F.depthOf a ≤ cutAt j))
    {n logBound : Nat} (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∀ fuel {s : State L} {j acc : Nat}, Frame initial s → first ≤ j → j + fuel = stop →
      s.pc = pc → (reg s registers.zero).val = 0 → (reg s registers.one).val = 1 →
      (s.data[slPredJ]?).map Fin.val = some j →
      (s.data[slLoBS]?).map Fin.val = some acc →
      ∃ t work, work ≤ 5 + fuel * (336 * logBound + 175) ∧
        Steps prog input work s t ∧ t.pc = after ∧
        (t.data[slPredJ]?).map Fin.val = some stop ∧
        (t.data[slLoBS]?).map Fin.val = some
          (((List.range' j fuel).map cutAt).foldl min acc) ∧
        (reg t registers.zero).val = 0 ∧ (reg t registers.one).val = 1 ∧ Frame s t := by
  let tail := advancePC hi hw width pc
  have placeHead : Placed prog pc (header width pc after) := placed_append_left p
  have placeBody := placed_append_right p
  rw [header_length] at placeBody
  have placeCut : Placed prog (pc + 5) (cutoffCode hi hw width (pc + 5) tail) :=
    placed_append_left placeBody
  have placeTail : Placed prog tail (advance width tail pc) :=
    placed_right_eq placeBody (by rw [cutoff_length]; rfl)
  have tailRoom : tail + 8 < prog.size := room
  have cutRoom : pc + 5 + 15 < prog.size := by
    have len : 15 ≤ (cutoffCode hi hw width 0 0).length := by
      rw [cutoffCode, List.length_append, CutoffRowInput.code_length]
      omega
    change pc + 5 + (cutoffCode hi hw width 0 0).length + 8 < prog.size at tailRoom
    omega
  have headRoom : pc + 5 < prog.size := by omega
  have stopFits : stop < 2 ^ bits := by
    obtain ⟨w, _, hwVal⟩ := word_mem_eq_of_map_val endCell
    rw [← hwVal]
    exact w.isLt
  intro fuel
  induction fuel with
  | zero =>
    intro s j acc inv _ endEq atPC zero one cursor minimum
    have eq : j = stop := by omega
    have endCell' : (s.data[slRowHi]?).map Fin.val = some stop := by
      rw [inv _ (by decide) (by decide)]
      exact endCell
    obtain ⟨t, run, tp, _, tm, tz, to⟩ :=
      run_header input width placeHead atPC headRoom afterFits cursor endCell' zero one
    rw [ite_eq_right (show ¬ j < stop by omega)] at tp
    exact ⟨t, 5, by simp, run, tp, by rw [tm, ← eq]; exact cursor,
      by rw [tm]; exact minimum, tz, to, frame_of_data tm⟩
  | succ fuel ih =>
    intro s j acc inv jLo endEq atPC zero one cursor minimum
    have jLt : j < stop := by omega
    have endCell' : (s.data[slRowHi]?).map Fin.val = some stop := by
      rw [inv _ (by decide) (by decide)]
      exact endCell
    obtain ⟨a, runHead, ap, av, am, az, ao⟩ :=
      run_header input width placeHead atPC headRoom afterFits cursor endCell' zero one
    rw [ite_eq_left jLt] at ap
    obtain ⟨u, z, cells, cutFits, coverage⟩ := entries (inv.trans (frame_of_data am)) j jLo jLt
    obtain ⟨b, kCut, cutTime, runCut, bp, bv, _, bm, bz, bo⟩ :=
      run_cutoff input width placeCut ap cutRoom (by omega) cells av az ao cutFits coverage nodes power
    have preMem := bm.trans am
    obtain ⟨d, kAdv, advTime, runAdv, dp, dCursor, dMin, dz, dOne, df⟩ :=
      run_advance input width (acc := acc) (j := j) placeTail bp tailRoom (by omega) scratch (by omega)
        (by rw [preMem]; exact minimum) (by rw [preMem]; exact cursor) bv bz bo
    have sd := (frame_of_data preMem).trans df
    obtain ⟨t, kRest, restTime, runRest, tp, tCursor, tMin, tz, to, dt⟩ :=
      ih (inv.trans sd) (by omega) (by omega) dp dz dOne dCursor dMin
    have charge : 5 + kCut + kAdv + kRest ≤ 5 + (fuel + 1) * (336 * logBound + 175) := by
      rw [Nat.add_mul]
      omega
    refine ⟨t, 5 + kCut + kAdv + kRest, charge,
      ((runHead.append runCut).append runAdv).append runRest, tp, tCursor, ?_, tz, to, sd.trans dt⟩
    exact tMin

/-- Initializer and one-pass scan with the same scratch inputs and
cutoff destination as the legacy sweep search. -/
def searchCode (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits)
    (width : 30 ≤ 2 ^ bits) (pc after : Nat) : List (Instr bits 15) :=
  initCode width ++ code hi hw width (pc + 9) after

theorem searchCode_nonHalt (width : 30 ≤ 2 ^ bits) (pc after : Nat) :
    (searchCode hi hw width pc after).all (@nonHalt bits L) = true := by
  simp only [searchCode, List.all_append, initialize_nonHalt, code_nonHalt, Bool.and_self]

theorem searchCode_length (width : 30 ≤ 2 ^ bits) (pc after : Nat) :
    (searchCode hi hw width pc after).length =
      9 + (5 + ((cutoffCode hi hw width 0 0).length + 9)) := by
  simp only [searchCode, List.length_append, initialize_length, code_length]

theorem run_from_scan (input : Input L) {prog : Program L} {s : State L}
    (width : 30 ≤ 2 ^ bits) {pc after first stop predBase labelBase base left right c : Nat}
    {F : JumpForest} {endpoints : Nat → Nat × Nat} {cutAt : Nat → Nat}
    (p : Placed prog pc (searchCode hi hw width pc after)) (atPC : s.pc = pc)
    (room : pc + (searchCode hi hw width pc after).length < prog.size) (afterFits : after < prog.size)
    (scratch : slPredJ < workCap) (ordered : first ≤ stop)
    (rowStart : (s.data[slRowLo]?).map Fin.val = some first)
    (rowEnd : (s.data[slRowHi]?).map Fin.val = some stop)
    (depthCell : (s.data[slHiBS]?).map Fin.val = some (F.depthOf c + 1))
    (zero : (reg s registers.zero).val = 0) (one : (reg s registers.one).val = 1)
    (entries : ∀ {t : State L}, Frame s t → ∀ j, first ≤ j → j < stop →
      ∃ u z, Cells j predBase labelBase base left right c z u F endpoints t ∧
        cutAt j ≤ F.depthOf c ∧ ∀ a, IsAncestor F a c →
          ((IsAncestor F a z ∨ (endpoints a).1 = u + 1 ∨ (endpoints a).2 = u) ↔
            F.depthOf a ≤ cutAt j))
    {n logBound : Nat} (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t work, work ≤ 14 + (stop - first) * (336 * logBound + 175) ∧
      Steps prog input work s t ∧ t.pc = after ∧ (t.data[slPredJ]?).map Fin.val = some stop ∧
      (t.data[slLoBS]?).map Fin.val = some
        (((List.range' first (stop - first)).map cutAt).foldl min (F.depthOf c)) ∧
      (reg t registers.zero).val = 0 ∧ (reg t registers.one).val = 1 ∧ Frame s t := by
  rw [searchCode_length] at room
  have roomLoop : advancePC hi hw width (pc + 9) + 8 < prog.size := by
    unfold advancePC
    omega
  have pp := placed_append_right p
  rw [initialize_length] at pp
  obtain ⟨a, initRun, ap, aj, am, az, ao, af⟩ :=
    run_initialize input width (placed_append_left p) atPC (by omega) scratch rowStart depthCell zero one
  obtain ⟨t, k, time, run, tp, tj, tm, tz, to, tf⟩ :=
    run_loop input width pp roomLoop afterFits scratch rowEnd entries nodes power (stop - first)
      af (Nat.le_refl _) (by omega) ap az ao aj am
  exact ⟨t, 9 + k, by omega, initRun.append run, tp, tj, tm, tz, to, af.trans tf⟩

end PaperB.RamForestProgram.CutoffRowLoop
