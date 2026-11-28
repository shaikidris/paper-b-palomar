module

public import PaperB.RamForestDepthSeek
public import PaperB.SkewJumpLCA

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! A fixed ROM for the synchronized phase of the growing-tree LCA. Registers
1 and 2 hold the cursors, 3 and 4 hold the proposed successors, and the work
arena holds the original three-word records. -/

namespace PaperB.RamForestProgram.SkewJumpClimb

open PaperB.RamProgram
open PaperB.RamForestProgram.DepthSeek
open PaperB.WordOps (ltb)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

private abbrev left : Fin 15 := 1
private abbrev right : Fin 15 := 2
private abbrev nextLeft : Fin 15 := 3
private abbrev nextRight : Fin 15 := 4
private abbrev zeroReg : Fin 15 := 0

/-- Read the jump fields first, or the parent fields on an equal jump. -/
def program : Program L :=
  ([Instr.branchLt left right 2 1, .branchLt right left 2 24] ++
    recordField nextLeft offsetBase left ++ recordField nextRight offsetBase right ++
    [Instr.branchLt nextLeft nextRight 12 11, .branchLt nextRight nextLeft 12 15,
      .add left nextLeft zeroReg, .add right nextRight zeroReg, .goto 0] ++
    recordField nextLeft tinBase left ++ recordField nextRight tinBase right ++
    [Instr.goto 12, .halt]).toArray

structure AtLoop (base : Nat) (F : JumpForest) (u v : Nat) (s : State L) : Prop where
  pc : s.pc = 0
  records : Records base F s.data
  leftFit : u < F.size
  rightFit : v < F.size
  leftVal : (reg s left).val = u
  rightVal : (reg s right).val = v
  parentBase : (reg s tinBase).val = base
  jumpBase : (reg s offsetBase).val = base + 2
  zeroVal : (reg s zeroReg).val = 0

private theorem lt_false {x y : PaperB.Machine.Word bits} (h : ¬ x.val < y.val) :
    ltb x y = false := by
  cases he : ltb x y
  · rfl
  · exact False.elim (h ((PaperB.WordOps.ltb_eq_true _ _).mp he))

private theorem compare (input : Input L) {code : Program L} {s : State L}
    {entry different same : Nat} {x y : Fin 15}
    (pc : s.pc = entry)
    (first : code[entry]? = some (.branchLt x y different (entry + 1)))
    (second : code[entry + 1]? = some (.branchLt y x different same))
    (exitDiff : different < code.size) (exitSame : same < code.size) :
    ∃ k, k ≤ 2 ∧ Steps code input k s
        {s with pc := if (reg s x).val = (reg s y).val then same else different} := by
  have fetch : code[s.pc]? = some (.branchLt x y different (entry + 1)) := by
    rw [pc]; exact first
  by_cases xy : (reg s x).val < (reg s y).val
  · have cmp := (PaperB.WordOps.ltb_eq_true _ _).mpr xy
    have st := step_branchLt_at (input := input) fetch (by rw [cmp]; exact exitDiff)
    have ne : (reg s x).val ≠ (reg s y).val := by omega
    refine ⟨1, by decide, ?_⟩
    rw [ite_eq_right ne]
    exact .cons (by simpa only [cmp, ite_true] using st) (.zero _)
  · let mid : State L := {s with pc := entry + 1}
    have cmp := lt_false xy
    have midFits : entry + 1 < code.size := by
      by_cases h : entry + 1 < code.size
      · exact h
      · simp [h] at second
    have stepMid : step code input s = some (.next mid) := by
      simpa only [cmp, Bool.false_eq_true, ite_false, mid] using
        step_branchLt_at (input := input) fetch
          (by rw [cmp]; exact midFits)
    have fetchMid : code[mid.pc]? = some (.branchLt y x different same) := second
    by_cases sameVal : (reg s x).val = (reg s y).val
    · have cmpMid : ltb (reg mid y) (reg mid x) = false :=
        lt_false (show ¬ (reg s y).val < (reg s x).val by omega)
      refine ⟨2, by decide, ?_⟩
      rw [ite_eq_left sameVal]
      exact .cons stepMid (.cons (by
        simpa only [cmpMid, Bool.false_eq_true, ite_false, mid] using
          step_branchLt_at (input := input) fetchMid (by rw [cmpMid]; exact exitSame))
        (.zero _))
    · have cmpMid : ltb (reg mid y) (reg mid x) = true :=
        (PaperB.WordOps.ltb_eq_true _ _).mpr
          (show (reg s y).val < (reg s x).val by omega)
      refine ⟨2, by decide, ?_⟩
      rw [ite_eq_right sameVal]
      exact .cons stepMid (.cons (by
        simpa only [cmpMid, ite_true, mid] using
          step_branchLt_at (input := input) fetchMid (by rw [cmpMid]; exact exitDiff))
        (.zero _))

private theorem field_at {code : Program L} {pc : Nat} {dst base cursor : Fin 15}
    (a : code[pc]? = some (.add dst cursor cursor))
    (b : code[pc + 1]? = some (.add dst dst cursor))
    (c : code[pc + 2]? = some (.add dst base dst))
    (d : code[pc + 3]? = some (.loadData dst dst)) :
    Placed code pc (recordField dst base cursor) := by
  intro i op h
  rcases i with _ | _ | _ | _ | i
  · rw [Nat.add_zero]; exact a.trans h
  · exact b.trans h
  · exact c.trans h
  · exact d.trans h
  · simp [recordField] at h

private theorem read_pair (input : Input L) {s : State L} {entry base : Nat}
    {field : Fin 15} {F : JumpForest} {u v : Nat} {val : Nat → Nat}
    (pc : s.pc = entry) (room : base + 3 * (F.size - 1) < workCap)
    (fieldVal : (reg s field).val = base)
    (lVal : (reg s left).val = u) (rVal : (reg s right).val = v)
    (lu : u < F.size) (rv : v < F.size)
    (inMem : ∀ i < F.size, (s.data[base + 3 * i]?).map Fin.val = some (val i))
    (fstRead : Placed (program (hi := hi) (hw := hw)) entry (recordField nextLeft field left))
    (sndRead : Placed (program (hi := hi) (hw := hw)) (entry + 4) (recordField nextRight field right))
    (cont : entry + 8 < 25) (fl : field ≠ nextLeft) (fr : field ≠ nextRight) :
    ∃ t, Steps program input 8 s t ∧ t.pc = entry + 8 ∧ t.data = s.data ∧
      (reg t nextLeft).val = val u ∧ (reg t nextRight).val = val v ∧
      (∀ r, r ≠ nextLeft → r ≠ nextRight → reg t r = reg s r) := by
  have boundU : (reg s field).val + 3 * (reg s left).val < workCap := by
    rw [fieldVal, lVal]; omega
  obtain ⟨a, runA, pcA, dataA, loadA, keepA⟩ := recordField_steps input fstRead pc
    (show entry + 4 < 25 by omega) fl (by decide) boundU
  have boundV : (reg a field).val + 3 * (reg a right).val < workCap := by
    rw [keepA _ fl, keepA _ (by decide : right ≠ nextLeft), fieldVal, rVal]; omega
  obtain ⟨t, runT, pcT, dataT, loadT, keepT⟩ := recordField_steps input sndRead pcA
    (show entry + 4 + 4 < 25 by omega) fr (by decide) boundV
  have gotU := inMem u lu
  rw [← fieldVal, ← lVal, loadA, Option.map_some] at gotU
  rw [lVal] at gotU
  have gotV := inMem v rv
  rw [← dataA, ← rVal, ← fieldVal, ← keepA _ fl,
    ← keepA _ (by decide : right ≠ nextLeft), loadT, Option.map_some] at gotV
  rw [keepA _ (by decide : right ≠ nextLeft), rVal] at gotV
  refine ⟨t, runA.append runT, by omega, dataT.trans dataA, ?_,
    Option.some.inj gotV, fun r hl hr => (keepT r hr).trans (keepA r hl)⟩
  rw [keepT _ (by decide : nextLeft ≠ nextRight)]
  exact Option.some.inj gotU

private theorem commit_pair (input : Input L) {s : State L}
    (pc : s.pc = 12) (zero : (reg s zeroReg).val = 0) :
    ∃ t, Steps program input 3 s t ∧ t.pc = 0 ∧ t.data = s.data ∧
      (reg t left).val = (reg s nextLeft).val ∧ (reg t right).val = (reg s nextRight).val ∧
      (∀ r, r ≠ left → r ≠ right → reg t r = reg s r) := by
  have f : (program (hi := hi) (hw := hw))[s.pc]? =
      some (.add left nextLeft zeroReg) := by rw [pc]; rfl
  obtain ⟨a, sa, pa, valA, keepA, memA⟩ :=
    step_add_at (input := input) f (by rw [pc]; exact (show 13 < 25 by decide))
  have g : (program (hi := hi) (hw := hw))[a.pc]? =
      some (.add right nextRight zeroReg) := by rw [pa, pc]; rfl
  obtain ⟨b, ab, pb, valB, keepB, memB⟩ :=
    step_add_at (input := input) g (by rw [pa, pc]; exact (show 14 < 25 by decide))
  have go : (program (hi := hi) (hw := hw))[b.pc]? = some (.goto 0) := by
    rw [pb, pa, pc]; rfl
  let t : State L := {b with pc := 0}
  have bt : step program input b = some (.next t) :=
    step_goto_at go (show 0 < 25 by decide)
  have hLeft : (reg a left).val = (reg s nextLeft).val := by
    rw [valA, PaperB.WordOps.add_val, zero, Nat.add_zero, Nat.mod_eq_of_lt (reg s nextLeft).isLt]
  have hRight : (reg b right).val = (reg s nextRight).val := by
    rw [valB, PaperB.WordOps.add_val, keepA _ (by decide : nextRight ≠ left),
      keepA _ (by decide : zeroReg ≠ left), zero, Nat.add_zero,
      Nat.mod_eq_of_lt (reg s nextRight).isLt]
  refine ⟨t, .cons sa (.cons ab (.cons bt (.zero _))), rfl, memB.trans memA,
    ?_, hRight, fun r hl hr => (keepB r hr).trans (keepA r hl)⟩
  change (reg b left).val = _
  rw [keepB _ (by decide : left ≠ right), hLeft]

/-- A nonterminal synchronized iteration costs at most 24 instructions.
The implementation reads the original packed arena and preserves every word
in it. -/
theorem round (input : Input L) {F : JumpForest} {base u v : Nat} {s : State L}
    (ready : AtLoop base F u v s) (different : u ≠ v) :
    let uv := if F.jumpOf u = F.jumpOf v then (F.parentOf u, F.parentOf v)
      else (F.jumpOf u, F.jumpOf v)
    ∃ t work, work ≤ 24 ∧ Steps program input work s t ∧ t.data = s.data ∧
      AtLoop base F uv.1 uv.2 t := by
  let code : Program L := program
  let a : State L := {s with pc := 2}
  obtain ⟨first, firstLe, firstRun⟩ := compare input (code := code) ready.pc
    (x := left) (y := right) (different := 2) (same := 24) rfl rfl
    (show 2 < 25 by decide) (show 24 < 25 by decide)
  rw [ready.leftVal, ready.rightVal, ite_eq_right different] at firstRun
  have room := ready.records.fit
  rw [s.data_size] at room
  change base + 3 * F.size ≤ workCap at room
  have nonempty := ready.leftFit
  have roomParent : base + 3 * (F.size - 1) < workCap := by omega
  obtain ⟨b, jumps, pcB, memB, ju, jv, keepB⟩ :=
    read_pair input (s := a) (entry := 2) (base := base + 2) (field := offsetBase)
      rfl (by omega) ready.jumpBase ready.leftVal ready.rightVal ready.leftFit ready.rightFit
      (by exact ready.records.jump) (field_at rfl rfl rfl rfl) (field_at rfl rfl rfl rfl)
      (by decide) (by decide) (by decide)
  obtain ⟨branch, branchLe, branchRun⟩ := compare input (code := code) pcB
    (x := nextLeft) (y := nextRight) (different := 12) (same := 15)
    rfl rfl (show 12 < 25 by decide) (show 15 < 25 by decide)
  rw [ju, jv] at branchRun
  let uv := if F.jumpOf u = F.jumpOf v then (F.parentOf u, F.parentOf v)
    else (F.jumpOf u, F.jumpOf v)
  have beforeCopy : ∃ c extra, extra ≤ 9 ∧
      Steps code input extra
        {b with pc := if F.jumpOf u = F.jumpOf v then 15 else 12} c ∧
      c.pc = 12 ∧ c.data = b.data ∧ (reg c nextLeft).val = uv.1 ∧
      (reg c nextRight).val = uv.2 ∧
      (∀ r, r ≠ nextLeft → r ≠ nextRight → reg c r = reg b r) := by
    by_cases equal : F.jumpOf u = F.jumpOf v
    · rw [ite_eq_left equal]
      let start : State L := {b with pc := 15}
      have baseB : (reg start tinBase).val = base :=
        (congrArg Fin.val (keepB _ (by decide) (by decide))).trans ready.parentBase
      have leftB : (reg start left).val = u :=
        (congrArg Fin.val (keepB _ (by decide) (by decide))).trans ready.leftVal
      have rightB : (reg start right).val = v :=
        (congrArg Fin.val (keepB _ (by decide) (by decide))).trans ready.rightVal
      obtain ⟨p, pRun, pPC, pMem, pu, pv, pKeep⟩ :=
        read_pair input (s := start) (entry := 15) rfl roomParent baseB leftB rightB
          ready.leftFit ready.rightFit
          (val := F.parentOf) (by
            change ∀ i < F.size, (b.data[base + 3 * i]?).map Fin.val = some (F.parentOf i)
            rw [memB]; exact ready.records.parent)
          (field_at rfl rfl rfl rfl) (field_at rfl rfl rfl rfl)
          (by decide) (by decide) (by decide)
      have go : code[p.pc]? = some (.goto 12) := by rw [pPC]; rfl
      let c : State L := {p with pc := 12}
      have stepC : step code input p = some (.next c) := step_goto_at go (show 12 < 25 by decide)
      exact ⟨c, 9, by decide, pRun.append (.cons stepC (.zero _)), rfl, pMem,
        by change (reg p nextLeft).val = _
           simpa only [uv, ite_eq_left equal] using pu,
        by change (reg p nextRight).val = _
           simpa only [uv, ite_eq_left equal] using pv, pKeep⟩
    · rw [ite_eq_right equal]
      exact ⟨{b with pc := 12}, 0, by decide, .zero _, rfl, rfl,
        by change (reg b nextLeft).val = _
           simpa only [uv, ite_eq_right equal] using ju,
        by change (reg b nextRight).val = _
           simpa only [uv, ite_eq_right equal] using jv, fun _ _ _ => rfl⟩
  obtain ⟨c, extra, extraLe, extraRun, pcC, memC, lu, rv, keepC⟩ := beforeCopy
  have saved (r : Fin 15) (hl : r ≠ nextLeft) (hr : r ≠ nextRight) :
      reg c r = reg s r := (keepC r hl hr).trans (keepB r hl hr)
  have zero : (reg c zeroReg).val = 0 :=
    (congrArg Fin.val (saved _ (by decide) (by decide))).trans ready.zeroVal
  obtain ⟨t, copy, pcT, memT, leftT, rightT, keepT⟩ := commit_pair input pcC zero
  have mem := memT.trans (memC.trans memB)
  have valid := ready.records.valid
  have fits : uv.1 < F.size ∧ uv.2 < F.size := by
    unfold uv
    split
    · exact ⟨valid.parentOf_lt_size ready.leftFit, valid.parentOf_lt_size ready.rightFit⟩
    · exact ⟨valid.jumpOf_lt_size ready.leftFit, valid.jumpOf_lt_size ready.rightFit⟩
  have keep (r : Fin 15) (a : r ≠ left) (b : r ≠ right) (c : r ≠ nextLeft) (d : r ≠ nextRight) :
      reg t r = reg s r := (keepT r a b).trans (saved r c d)
  refine ⟨t, first + 8 + branch + extra + 3, by omega,
    (((firstRun.append jumps).append branchRun).append extraRun).append copy, mem, ?_⟩
  exact ⟨pcT, mem.symm ▸ ready.records, fits.1, fits.2, leftT.trans lu, rightT.trans rv,
    (congrArg Fin.val (keep _ (by decide) (by decide) (by decide) (by decide))).trans ready.parentBase,
    (congrArg Fin.val (keep _ (by decide) (by decide) (by decide) (by decide))).trans ready.jumpBase,
    (congrArg Fin.val (keep _ (by decide) (by decide) (by decide) (by decide))).trans ready.zeroVal⟩

/-- Equal cursors reach the halt in at most two comparisons. -/
theorem finish (input : Input L) {F : JumpForest} {base u : Nat} {s : State L}
    (ready : AtLoop base F u u s) :
    ∃ t work, work ≤ 2 ∧ Steps program input work s t ∧
      step program input t = some (.halted t) ∧ t.data = s.data ∧ (reg t left).val = u := by
  obtain ⟨work, bound, path⟩ := compare input (code := program) ready.pc
    (x := left) (y := right) (different := 2) (same := 24) rfl rfl
    (show 2 < 25 by decide) (show 24 < 25 by decide)
  rw [ready.leftVal, ready.rightVal, ite_eq_left rfl] at path
  exact ⟨{s with pc := 24}, work, bound, path, step_halt_at rfl, rfl, ready.leftVal⟩

private theorem simulate (input : Input L) {F : JumpForest} {base : Nat}
    (fuel u v : Nat) (s : State L) (ready : AtLoop base F u v s)
    (level : F.depthOf u = F.depthOf v) (enough : F.depthOf u ≤ fuel) :
    ∃ t work, work ≤ 24 * (PaperB.SkewJumpLCA.climb F fuel u v).2 + 2 ∧
      Steps program input work s t ∧ step program input t = some (.halted t) ∧
      t.data = s.data ∧ (reg t left).val = (PaperB.SkewJumpLCA.climb F fuel u v).1 := by
  induction fuel generalizing u v s with
  | zero =>
    obtain ⟨_, inv⟩ := ready.records.valid.exists_forestInvariant
    have same : u = v :=
      ((inv.depth_eq_zero_iff ready.leftFit).mp (by omega)).trans
        ((inv.depth_eq_zero_iff ready.rightFit).mp (by omega)).symm
    subst v
    simpa only [PaperB.SkewJumpLCA.climb, Nat.mul_zero, Nat.zero_add] using finish input ready
  | succ fuel ih =>
    by_cases same : u = v
    · subst v
      simpa only [PaperB.SkewJumpLCA.climb, ite_true, Nat.mul_zero, Nat.zero_add] using finish input ready
    · let uv := if F.jumpOf u = F.jumpOf v then (F.parentOf u, F.parentOf v)
        else (F.jumpOf u, F.jumpOf v)
      obtain ⟨a, first, bound, path, frame, next⟩ := round input ready same
      have nextReady : AtLoop base F uv.1 uv.2 a := next
      obtain ⟨_, inv⟩ := ready.records.valid.exists_forestInvariant
      have positive : 0 < u := by
        apply Nat.pos_of_ne_zero
        intro h
        have vd : F.depthOf v = 0 := by rw [← level, h, inv.root_depth]
        exact same (h.trans ((inv.depth_eq_zero_iff ready.rightFit).mp vd).symm)
      have positiveV : 0 < v := by
        apply Nat.pos_of_ne_zero
        intro h
        have ud : F.depthOf u = 0 := by rw [level, h, inv.root_depth]
        exact same (((inv.depth_eq_zero_iff ready.leftFit).mp ud).trans h.symm)
      have move : F.depthOf uv.1 < F.depthOf u ∧ F.depthOf uv.1 = F.depthOf uv.2 := by
        by_cases h : F.jumpOf u = F.jumpOf v
        · have du := (inv.nodes u ready.leftFit).pos_depth positive
          have dv := (inv.nodes v ready.rightFit).pos_depth positiveV
          simp only [uv, ite_eq_left h]
          omega
        · simp only [uv, ite_eq_right h]
          exact ⟨inv.depth_jump_lt positive ready.leftFit,
            PaperB.SkewJumpLCA.jump_depth_eq ready.records.valid ready.leftFit ready.rightFit level⟩
      obtain ⟨t, rest, restLe, tail, stop, mem, result⟩ :=
        ih uv.1 uv.2 a nextReady move.2 (by have := move.1; omega)
      have nextEq : PaperB.SkewJumpLCA.climb F (fuel + 1) u v =
          ((PaperB.SkewJumpLCA.climb F fuel uv.1 uv.2).1,
           (PaperB.SkewJumpLCA.climb F fuel uv.1 uv.2).2 + 1) := by
        simp only [PaperB.SkewJumpLCA.climb, ite_eq_right same, uv]
      rw [nextEq]
      exact ⟨t, first + rest, by dsimp; omega, path.append tail, stop, mem.trans frame, result⟩

/-- Word-RAM refinement for already aligned cursors. The budget charges every
instruction including exits, and the routine uses no temporary memory beyond
its registers. The output cursor returns the existing semantic LCA. -/
theorem run_aligned (input : Input L) {F : JumpForest} {base u v n logBound : Nat}
    {s : State L} (ready : AtLoop base F u v s)
    (level : F.depthOf u = F.depthOf v)
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t trace work, work ≤ 72 * logBound + 27 ∧
      run program input work s = some ⟨t, work⟩ ∧
      (reg t left).val = (JumpForestCommonAncestor.query F u v).1 ∧ t.data = s.data ∧
      SuccessfulTrace program input s trace ⟨t, work⟩ ∧
      tracePeakWords input trace = inputCap + workCap + 15 := by
  have valid := ready.records.valid
  have shared : JumpForestCommonAncestor.sharedDepth F u v = F.depthOf u :=
    Nat.min_eq_left (by omega)
  obtain ⟨dLe, _, agreement⟩ := JumpForestCommonAncestor.cut_spec valid ready.leftFit ready.rightFit
  rw [shared] at dLe agreement
  let d := JumpForestCommonAncestor.cut F u v
  let fuel := F.depthOf u
  have model := PaperB.SkewJumpLCA.climb_spec valid d fuel u v ready.leftFit ready.rightFit
    level dLe (Nat.sub_le _ _) agreement
  have seek := traceMoves_length_le_of_bound valid ready.leftFit nodes power (d + 1)
  obtain ⟨t, work, bound, steps, stop, mem, result⟩ :=
    simulate input fuel u v s ready level (Nat.le_refl _)
  have execution := steps.halts stop
  obtain ⟨trace, replay⟩ := run_has_successfulTrace execution
  have cost := model.2
  refine ⟨t, trace, work + 1, by omega, execution, ?_, mem, replay, replay.peak_eq⟩
  rw [result, model.1, JumpForestCommonAncestor.query_vertex]

end PaperB.RamForestProgram.SkewJumpClimb
