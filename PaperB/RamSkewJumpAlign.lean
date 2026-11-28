module

public import PaperB.RamDepthSeekFrame
public import PaperB.RamSkewJumpClimb

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.SkewJumpAlign

open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram.DepthSeek
open PaperB.WordOps (ltb ltb_eq_true)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

private abbrev left : Fin 15 := 1
private abbrev right : Fin 15 := 2
private abbrev savedRight : Fin 15 := 6

private theorem sameReg {s t : State L} (h : t.regs = s.regs) (r : Fin 15) :
    reg t r = reg s r := by
  unfold reg readReg
  simp only [h]

private def copies (first second source : Fin 15) : Program L :=
  #[.add first registers.ptr registers.zero, .add second source registers.zero, .halt]

private def copyPhase (first second source : Fin 15) : Phase L :=
  Phase.ofLast (copies first second source) 2 rfl rfl rfl

private def seekPhase : Phase L :=
  Phase.ofLast depthLookupProgram 28 (by rfl') (by rfl') (by rfl')

private def climbPhase : Phase L :=
  Phase.ofLast SkewJumpClimb.program 24 rfl rfl rfl

private theorem copyAt (input : Input L) {code : Program L} {s : State L}
    {dst src : Fin 15}
    (fetch : code[s.pc]? = some (.add dst src registers.zero))
    (next : s.pc + 1 < code.size) (zero : (reg s registers.zero).val = 0) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧
      (reg t dst).val = (reg s src).val ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) := by
  obtain ⟨t, st, pc, val, keep, mem⟩ := step_add_at (input := input) fetch next
  have fit : (reg s src).val + (reg s registers.zero).val < 2 ^ bits := by
    rw [zero, Nat.add_zero]
    exact (reg s src).isLt
  exact ⟨t, st, pc, by rw [val, PaperB.WordOps.add_no_wrap _ _ fit, zero, Nat.add_zero], mem, keep⟩

private theorem runCopies (input : Input L) (s : State L)
    {first second source : Fin 15} (distinct : first ≠ second)
    (src : source ≠ first) (z : registers.zero ≠ first)
    (zero : (reg s registers.zero).val = 0) :
    ∃ t, run (copyPhase first second source).code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      (reg t first).val = (reg s registers.ptr).val ∧
      (reg t second).val = (reg s source).val ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ first → r ≠ second → reg t r = reg s r) := by
  let c : Program L := copies first second source
  let start := Phase.initial s
  have f0 : c[start.pc]? = some (.add first registers.ptr registers.zero) := rfl
  have b0 : start.pc + 1 < c.size := (show 1 < 3 by decide)
  obtain ⟨v, sv, vp, vf, vm, vr⟩ := copyAt input f0 b0 zero
  have f1 : c[v.pc]? = some (.add second source registers.zero) := by
    rw [vp]
    rfl
  have b1 : v.pc + 1 < c.size := by rw [vp]; exact (show 2 < 3 by decide)
  obtain ⟨t, vt, tp, ts, tm, tr⟩ := copyAt input f1 b1 (by rw [vr _ z]; exact zero)
  have stop : step c input t = some (.halted t) := by
    apply step_halt_at
    rw [tp, vp]
    rfl
  have run3 := (Steps.cons sv (Steps.cons vt (Steps.zero t))).halts stop
  exact ⟨t, run3, (congrArg Fin.val (tr _ distinct)).trans vf,
    ts.trans (congrArg Fin.val (vr _ src)), tm.trans vm,
    fun r h₁ h₂ => (tr r h₂).trans (vr r h₁)⟩

/-- With the minimum input depth in `cmd`, align both cursors and run the
synchronized climb in the same arena. The start nodes are in registers
0 and 6, and the result is in register 1. -/
def program : Program L :=
  pipeline [seekPhase, copyPhase left registers.ptr savedRight, seekPhase,
    copyPhase right registers.ptr registers.zero, climbPhase]

theorem run_at_shared_depth (input : Input L) (s : State L) {base u v n logBound : Nat}
    {F : JumpForest} (records : Records base F s.data)
    (fixed : Fixed base (JumpForestCommonAncestor.sharedDepth F u v) s)
    (hu : u < F.size) (hv : v < F.size)
    (uReg : (reg s registers.ptr).val = u) (vReg : (reg s savedRight).val = v)
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t trace work, work ≤ 192 * logBound + 48 ∧
      run program input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t left).val = (JumpForestCommonAncestor.query F u v).1 ∧ t.data = s.data ∧
      SuccessfulTrace program input (Phase.initial s) trace ⟨t, work⟩ ∧
      tracePeakWords input trace = inputCap + workCap + 15 := by
  let level := JumpForestCommonAncestor.sharedDepth F u v
  obtain ⟨a, _, ka, kaBound, arun, aVal, am, _, _⟩ :=
    run_depth_lookup input s fixed records hu uReg n logBound nodes power
  have ar := depthLookup_register_frame input arun
  obtain ⟨b, brun, bLeft, bPtr, bm, br⟩ := runCopies input a
    (first := left) (second := registers.ptr) (source := savedRight)
    (by decide) (by decide) (by decide) ((congrArg Fin.val (ar 7 (by decide))).trans fixed.zero)
  have bKeep (r : Fin 15) (live : r ∈ ([7, 8, 11, 12, 13] : List (Fin 15))) :
      reg b r = reg s r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at live
    rcases live with rfl | rfl | rfl | rfl | rfl <;>
      exact (br _ (by decide) (by decide)).trans (ar _ (by decide))
  have bfixed : Fixed base level b :=
    ⟨(congrArg Fin.val (bKeep 11 (by decide))).trans fixed.parent,
      (congrArg Fin.val (bKeep 12 (by decide))).trans fixed.depth,
      (congrArg Fin.val (bKeep 13 (by decide))).trans fixed.jump,
      (congrArg Fin.val (bKeep 8 (by decide))).trans fixed.targetVal,
      (congrArg Fin.val (bKeep 7 (by decide))).trans fixed.zero⟩
  have bu : (reg b registers.ptr).val = v :=
    bPtr.trans ((congrArg Fin.val (ar 6 (by decide))).trans vReg)
  have bRecords : Records base F b.data := (bm.trans am).symm ▸ records
  obtain ⟨c, _, kc, kcBound, crun, cVal, cm, _, _⟩ :=
    run_depth_lookup input b bfixed bRecords hv bu n logBound nodes power
  have cr := depthLookup_register_frame input crun
  have cz : (reg c registers.zero).val = 0 :=
    (congrArg Fin.val (cr 7 (by decide))).trans bfixed.zero
  obtain ⟨d, drun, dRight, dZero, dm, dr⟩ := runCopies input c
    (first := right) (second := registers.ptr) (source := registers.zero)
    (by decide) (by decide) (by decide) cz
  have dData : d.data = s.data := dm.trans (cm.trans (bm.trans am))
  have dKeep (r : Fin 15) (live : r ∈ ([11, 13] : List (Fin 15))) :
      reg d r = reg s r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at live
    rcases live with rfl | rfl <;>
      exact (dr _ (by decide) (by decide)).trans
        ((cr _ (by decide)).trans (bKeep _ (by decide)))
  obtain ⟨ua, _, ud⟩ := records.valid.ancestorAtDepth_spec hu (Nat.min_le_left _ _ :
    level ≤ F.depthOf u)
  obtain ⟨va, _, vd⟩ := records.valid.ancestorAtDepth_spec hv (Nat.min_le_right _ _ :
    level ≤ F.depthOf v)
  let start := Phase.initial d
  have ready : SkewJumpClimb.AtLoop base F (F.ancestorAtDepth u level)
      (F.ancestorAtDepth v level) start :=
    ⟨rfl, dData.symm ▸ records, ua, va,
      (congrArg Fin.val ((dr 1 (by decide) (by decide)).trans (cr 1 (by decide)))).trans
        (bLeft.trans aVal), dRight.trans cVal,
      (congrArg Fin.val (dKeep 11 (by decide))).trans fixed.parent,
      (congrArg Fin.val (dKeep 13 (by decide))).trans fixed.jump, dZero.trans cz⟩
  obtain ⟨f, _, kf, kfBound, frun, fVal, fm, _, _⟩ :=
    SkewJumpClimb.run_aligned input ready (ud.trans vd.symm) nodes power
  have chain : PhasesRun input [seekPhase, copyPhase left registers.ptr savedRight,
      seekPhase, copyPhase right registers.ptr registers.zero, climbPhase] s
      (Phase.initial f) (ka + (3 + (kc + (3 + (kf + 1))))) :=
    .cons arun (.cons brun (.cons crun (.cons drun (.cons frun .nil))))
  obtain ⟨out, trace, regs, mem, exec, replay, peak⟩ := run_pipeline chain
  have outReg : reg out left = reg f left := sameReg regs left
  exact ⟨out, trace, _, by omega, exec,
    (congrArg Fin.val outReg).trans (fVal.trans (SkewJumpLCA.query_aligned records.valid hu hv)),
    mem.trans (fm.trans dData), replay, peak⟩

private abbrev setupTail : List (Instr bits 15) :=
  [.branchLt clk cmd 9 10, .add cmd clk registers.zero,
    .add savedRight right registers.zero, .add registers.ptr left registers.zero, .halt]

private def setup : Program L :=
  (recordField cmd toutBase left ++ (recordField clk toutBase right ++ setupTail)).toArray

local notation "setupCode" => @setup bits inputCap workCap hi hw

private def setupPhase : Phase L := Phase.ofLast setup 12 rfl rfl rfl

/-- The caller supplies two vertex IDs and the three field bases. -/
structure Ready (base : Nat) (F : JumpForest) (u v : Nat) (s : State L) : Prop where
  records : Records base F s.data
  leftFit : u < F.size
  rightFit : v < F.size
  leftVal : (reg s left).val = u
  rightVal : (reg s right).val = v
  parentBase : (reg s tinBase).val = base
  depthBase : (reg s toutBase).val = base + 1
  jumpBase : (reg s offsetBase).val = base + 2
  zero : (reg s registers.zero).val = 0

private theorem chooseDepth (input : Input L) {s : State L} (atPC : s.pc = 8)
    (zero : (reg s registers.zero).val = 0) :
    ∃ t k, k ≤ 2 ∧ Steps setup input k s t ∧ t.pc = 10 ∧ t.data = s.data ∧
      (reg t cmd).val = min (reg s cmd).val (reg s clk).val ∧
      (∀ r : Fin 15, r ≠ cmd → reg t r = reg s r) := by
  have fetched : setupCode[s.pc]? = some (.branchLt clk cmd 9 10) := by rw [atPC]; rfl
  let j : State L := {s with pc := if ltb (reg s clk) (reg s cmd) then 9 else 10}
  have branch : step setup input s = some (.next j) := step_branchLt_at fetched (by
    change (if ltb (reg s clk) (reg s cmd) then 9 else 10) < 13
    split
    · exact (show 9 < 13 by decide)
    · exact (show 10 < 13 by decide))
  cases cmp : ltb (reg s clk) (reg s cmd) with
  | false =>
    have pc : j.pc = 10 := by simp [j, cmp]
    have le : (reg s cmd).val ≤ (reg s clk).val := by
      apply Nat.le_of_not_gt
      intro lt
      rw [(ltb_eq_true _ _).mpr lt] at cmp
      cases cmp
    exact ⟨j, 1, by decide, .cons branch (.zero j), pc, rfl,
      (Nat.min_eq_left le).symm, fun _ _ => rfl⟩
  | true =>
    have pc : j.pc = 9 := by simp [j, cmp]
    have fetched : setupCode[j.pc]? = some (.add cmd clk registers.zero) := by rw [pc]; rfl
    have next : j.pc + 1 < (setupCode).size := by rw [pc]; exact (show 10 < 13 by decide)
    obtain ⟨t, move, tp, value, mem, keep⟩ := copyAt input fetched next zero
    have le := Nat.le_of_lt ((ltb_eq_true _ _).mp cmp)
    exact ⟨t, 2, by decide, .cons branch (.cons move (.zero t)), tp.trans (congrArg (· + 1) pc),
      mem, value.trans (Nat.min_eq_right le).symm, keep⟩

private theorem run_setup (input : Input L) (s : State L) {base u v : Nat} {F : JumpForest}
    (ready : Ready base F u v s) :
    ∃ t k, k ≤ 13 ∧ run setup input k (Phase.initial s) = some ⟨t, k⟩ ∧
      (reg t registers.ptr).val = u ∧ (reg t savedRight).val = v ∧
      Fixed base (JumpForestCommonAncestor.sharedDepth F u v) t ∧ t.data = s.data := by
  let start := Phase.initial s
  have fits := ready.records.fit
  rw [s.data_size] at fits
  change base + 3 * F.size ≤ workCap at fits
  have pb : Placed setupCode 0 (recordField cmd toutBase left) :=
    @placed_link bits L [] _ (recordField clk toutBase right ++ setupTail)
  have firstRoom : (reg start toutBase).val + 3 * (reg start left).val < workCap := by
    change (reg s toutBase).val + 3 * (reg s left).val < workCap
    rw [ready.depthBase, ready.leftVal]
    have := ready.leftFit
    omega
  obtain ⟨a, sa, ap, am, loadA, ar⟩ :=
    recordField_steps input pb rfl (show 4 < 13 by decide) (by decide) (by decide) firstRoom
  have aDepth : (reg a cmd).val = F.depthOf u := by
    change s.data[(reg s toutBase).val + 3 * (reg s left).val]? = some (reg a cmd) at loadA
    rw [ready.depthBase, ready.leftVal] at loadA
    have h := ready.records.depth u ready.leftFit
    rw [loadA, Option.map_some] at h
    exact Option.some.inj h
  have aBase := ar toutBase (by decide)
  have aRight := ar right (by decide)
  have secondRoom : (reg a toutBase).val + 3 * (reg a right).val < workCap := by
    rw [aBase, aRight]
    change (reg s toutBase).val + 3 * (reg s right).val < workCap
    rw [ready.depthBase, ready.rightVal]
    have := ready.rightFit
    omega
  have qb : Placed setupCode 4 (recordField clk toutBase right) :=
    @placed_link bits L (recordField cmd toutBase left) _ setupTail
  obtain ⟨b, ab, bp, bm, loadB, br⟩ :=
    recordField_steps input qb ap (show 8 < 13 by decide) (by decide) (by decide) secondRoom
  have bDepth : (reg b clk).val = F.depthOf v := by
    rw [am, aBase, aRight] at loadB
    change s.data[(reg s toutBase).val + 3 * (reg s right).val]? = some (reg b clk) at loadB
    rw [ready.depthBase, ready.rightVal] at loadB
    have h := ready.records.depth v ready.rightFit
    rw [loadB, Option.map_some] at h
    exact Option.some.inj h
  have saved (r : Fin 15) (nc : r ≠ cmd) (nd : r ≠ clk) : reg b r = reg s r :=
    (br r nd).trans (ar r nc)
  have bz : (reg b registers.zero).val = 0 :=
    (congrArg Fin.val (saved _ (by decide) (by decide))).trans ready.zero
  obtain ⟨c, k, kBound, bc, cp, cm, cDepth, cr⟩ := chooseDepth input bp bz
  have cd : (reg c cmd).val = JumpForestCommonAncestor.sharedDepth F u v := by
    rw [cDepth, br _ (by decide : cmd ≠ clk), aDepth, bDepth]
    rfl
  have cSaved (r : Fin 15) (nc : r ≠ cmd) (nd : r ≠ clk) : reg c r = reg s r :=
    (cr r nc).trans (saved r nc nd)
  have cz : (reg c registers.zero).val = 0 :=
    (congrArg Fin.val (cSaved _ (by decide) (by decide))).trans ready.zero
  have fc : setupCode[c.pc]? = some (.add savedRight right registers.zero) := by rw [cp]; rfl
  have nc : c.pc + 1 < (setupCode).size := by rw [cp]; exact (show 11 < 13 by decide)
  obtain ⟨d, ds, dp, dv, dm, dr⟩ := copyAt input fc nc cz
  have dz : (reg d registers.zero).val = 0 := by rw [dr _ (by decide)]; exact cz
  have fd : setupCode[d.pc]? = some (.add registers.ptr left registers.zero) := by rw [dp, cp]; rfl
  have nd : d.pc + 1 < (setupCode).size := by rw [dp, cp]; exact (show 12 < 13 by decide)
  obtain ⟨t, dt, tp, tu, tm, tr⟩ := copyAt input fd nd dz
  have stop : step setup input t = some (.halted t) := by
    apply step_halt_at
    rw [tp, dp, cp]
    rfl
  have exec := (sa.append (ab.append (bc.append (.cons ds (.cons dt (.zero t)))))).halts stop
  have tFrame (r : Fin 15) (nr : r ≠ registers.ptr) (ns : r ≠ savedRight) :
      reg t r = reg c r := (tr r nr).trans (dr r ns)
  have tKeep (r : Fin 15) (nr : r ≠ registers.ptr) (ns : r ≠ savedRight)
      (nc : r ≠ cmd) (nd : r ≠ clk) : reg t r = reg s r :=
    (tFrame r nr ns).trans (cSaved r nc nd)
  refine ⟨t, 4 + (4 + (k + 2)) + 1, by omega, exec, ?_, ?_, ?_,
    tm.trans (dm.trans (cm.trans (bm.trans am)))⟩
  · exact tu.trans ((congrArg Fin.val
      ((dr _ (by decide)).trans (cSaved _ (by decide) (by decide)))).trans ready.leftVal)
  · exact (congrArg Fin.val (tr _ (by decide))).trans
      (dv.trans ((congrArg Fin.val (cSaved _ (by decide) (by decide))).trans ready.rightVal))
  · exact ⟨(congrArg Fin.val (tKeep _ (by decide) (by decide) (by decide) (by decide))).trans
        ready.parentBase,
      (congrArg Fin.val (tKeep _ (by decide) (by decide) (by decide) (by decide))).trans
        ready.depthBase,
      (congrArg Fin.val (tKeep _ (by decide) (by decide) (by decide) (by decide))).trans
        ready.jumpBase,
      (congrArg Fin.val (tFrame _ (by decide) (by decide))).trans cd,
      (congrArg Fin.val (tFrame _ (by decide) (by decide))).trans cz⟩

/-- End-to-end packed LCA, including the depth reads and minimum selection. -/
def lcaProgram : Program L :=
  join setupPhase.code program setupPhase.haltPC setupPhase.haltFits

/-- The LCA routine has a single return slot for the caller to link. -/
def lcaPhase : Phase L :=
  setupPhase.link (seekPhase.link ((copyPhase left registers.ptr savedRight).link
    (seekPhase.link ((copyPhase right registers.ptr registers.zero).link
      (climbPhase.link (Phase.ofLast #[.halt] 0 rfl rfl rfl))))))

set_option maxHeartbeats 1600000 in
theorem lca_frame (r : Fin 15) (live : r ∈ ([5, 7, 9, 11, 12, 13, 14] : List (Fin 15))) :
    ((lcaPhase : Phase L).code.toList.all fun op => @registerDestination bits L op != some r) = true := by
  unfold lcaPhase
  refine link_register_frame ?_ (link_register_frame ?_ (link_register_frame ?_
    (link_register_frame ?_ (link_register_frame ?_ (link_register_frame ?_ ?_)))))
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at live
    rcases live with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl'

/-- Caller registers that are outside the cursor and scratch allocation. -/
theorem lca_register_frame (input : Input L) {s t : State L} {work : Nat}
    (exec : run lcaProgram input work (Phase.initial s) = some ⟨t, work⟩)
    (r : Fin 15) (live : r ∈ ([5, 7, 9, 11, 12, 13, 14] : List (Fin 15))) :
    reg t r = reg s r :=
  run_register_frame exec r (@lca_frame bits inputCap workCap hi hw r live)

theorem run_lca (input : Input L) (s : State L) {base u v n logBound : Nat}
    {F : JumpForest} (ready : Ready base F u v s)
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t trace work, work ≤ 192 * logBound + 61 ∧
      run lcaProgram input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t left).val = (JumpForestCommonAncestor.query F u v).1 ∧ t.data = s.data ∧
      SuccessfulTrace lcaProgram input (Phase.initial s) trace ⟨t, work⟩ ∧
      tracePeakWords input trace = inputCap + workCap + 15 := by
  obtain ⟨mid, a, aBound, sa, uReg, vReg, fixed, sm⟩ := run_setup input s ready
  obtain ⟨last, _, b, bBound, mb, value, mem, _, _⟩ :=
    run_at_shared_depth input mid (sm.symm ▸ ready.records) fixed
      ready.leftFit ready.rightFit uReg vReg nodes power
  have codeSize : 0 < (program : Program L).size := pipeline_nonempty _
  obtain ⟨t, trace, regs, data, exec, replay, peak⟩ :=
    run_linked_pair setupPhase program codeSize sa mb
  exact ⟨t, trace, a + b, by omega, exec,
    (congrArg Fin.val (sameReg (s := last) regs left)).trans value,
    data.trans (mem.trans sm), replay, peak⟩

end PaperB.RamForestProgram.SkewJumpAlign
