module

public import PaperB.RamForestCutoffTest

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.CutoffClimb

open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram.DepthSeek
open PaperB.RamForestProgram.CutoffTest (candidate vertex commonDepth value flag firstBase
  secondBase firstVertex Columns Ready run_linked_test)
open PaperB.RamForestProgram.Sweep (step_branchLt_true step_branchLt_false relocatedSubroutine relocatedSubroutine_nonHalt
  mapHaltToGoto linked_return_of_halt_map)
open PaperB.OnlineForestCutoff

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

abbrev cursor : Fin 15 := 0
abbrev savedParent : Fin 15 := 8

private abbrev parentRead : List (Instr bits 15) := recordField candidate tinBase cursor
private abbrev jumpRead : List (Instr bits 15) := recordField candidate offsetBase cursor
private abbrev enterCode : List (Instr bits 15) :=
  [.add cursor candidate registers.zero, .goto 20, .branchLt registers.zero flag 19 3]
private abbrev parentDispatch : List (Instr bits 15) :=
  [.goto 36, .branchLt registers.zero flag 19 9, .add savedParent candidate registers.zero]
private abbrev jumpDispatch : List (Instr bits 15) :=
  [.goto 52, .branchLt registers.zero flag 16 17, .add candidate savedParent registers.zero,
    .add cursor candidate registers.zero, .goto 3, .halt]
private abbrev body : List (Instr bits 15) :=
  enterCode ++ parentRead ++ parentDispatch ++ jumpRead ++ jumpDispatch
private abbrev testBlock (entry ret : Nat) : List (Instr bits 15) :=
  relocatedSubroutine (CutoffTest.code : Program L) entry ret

local notation "block" => @testBlock bits inputCap workCap hi hw

/-- The top test handles a covered initial node. Each subsequent round
tests the parent first, then the jump when the parent is uncovered. -/
def program : Program L :=
  (body ++ (block 20 2 ++ (block 36 8 ++ block 52 15))).toArray

private theorem progSize : (program : Program L).size = 68 := by rfl'

private theorem blockPlaced {pre mid post : List (Instr bits 15)} {pc : Nat}
    (len : pre.length = pc) (codeEq : (program : Program L) = (pre ++ (mid ++ post)).toArray) :
    Placed (program : Program L) pc mid := by
  rw [codeEq, ← len]
  exact @placed_link bits L pre mid post

private theorem rootTestPlaced : Placed (program : Program L) 20 (block 20 2) :=
  blockPlaced (pre := body) (post := block 36 8 ++ block 52 15) rfl rfl

private theorem parentTestPlaced : Placed (program : Program L) 36 (block 36 8) :=
  blockPlaced (pre := body ++ block 20 2) (post := block 52 15) (by rfl') (by
    simp only [program, List.append_assoc])

private theorem jumpTestPlaced : Placed (program : Program L) 52 (block 52 15) :=
  blockPlaced (pre := body ++ block 20 2 ++ block 36 8) (post := []) (by rfl') (by
    simp only [program, List.append_nil, List.append_assoc])

private theorem parentReadPlaced : Placed (program : Program L) 3 (parentRead (bits := bits)) :=
  blockPlaced (pre := enterCode)
    (post := parentDispatch ++ jumpRead ++ jumpDispatch ++ block 20 2 ++ block 36 8 ++ block 52 15)
    rfl (by simp only [program, List.append_assoc])

private theorem jumpReadPlaced : Placed (program : Program L) 10 (jumpRead (bits := bits)) :=
  blockPlaced (pre := enterCode ++ parentRead ++ parentDispatch)
    (post := jumpDispatch ++ block 20 2 ++ block 36 8 ++ block 52 15)
    rfl (by simp only [program, List.append_assoc])

abbrev liveRegisters : List (Fin 15) :=
  [vertex, commonDepth, registers.one, registers.zero, firstBase, secondBase,
    tinBase, toutBase, offsetBase, firstVertex]

def Frame (s t : State L) : Prop :=
  ∀ r : Fin 15, r ∈ liveRegisters → reg t r = reg s r

private theorem Frame.trans {s t u : State L} (a : Frame s t) (b : Frame t u) :
    Frame s u := fun r h => (b r h).trans (a r h)

private theorem Frame.ofOnly {s t : State L} {dst : Fin 15}
    (except : dst ∉ liveRegisters) (regs : ∀ r : Fin 15, r ≠ dst → reg t r = reg s r) :
    Frame s t :=
  fun r h => regs r (fun eq => except (eq ▸ h))

private theorem readyOfFrame {s t : State L} {base left right u bound n n' : Nat}
    (old : Ready base left right n u bound s) (frame : Frame s t)
    (candidateVal : (reg t candidate).val = n') : Ready base left right n' u bound t := by
  exact ⟨candidateVal,
    (congrArg Fin.val (frame vertex (by decide))).trans old.vertexVal,
    (congrArg Fin.val (frame firstVertex (by decide))).trans old.firstVertexVal,
    (congrArg Fin.val (frame commonDepth (by decide))).trans old.depthVal,
    (congrArg Fin.val (frame toutBase (by decide))).trans old.depthBaseVal,
    (congrArg Fin.val (frame firstBase (by decide))).trans old.firstBaseVal,
    (congrArg Fin.val (frame secondBase (by decide))).trans old.secondBaseVal,
    (congrArg Fin.val (frame registers.zero (by decide))).trans old.zero,
    (congrArg Fin.val (frame registers.one (by decide))).trans old.one⟩

/-- Coverage on the searched path, using the existing two endpoint words. -/
def cover (F : JumpForest) (endpoints : Nat → Nat × Nat) (u bound : Nat) : Nat → Bool :=
  splitCover F bound (fun a => decide ((endpoints a).1 = u + 1 ∨ (endpoints a).2 = u))

theorem cover_of_common {F : JumpForest} (valid : ValidJumpForest F)
    {node label u cut : Nat} (fit : node < F.size) (labelFit : label < F.size)
    (endpoints : Nat → Nat × Nat)
    (prefixCoverage : ∀ a, IsAncestor F a node →
      ((IsAncestor F a label ∨ (endpoints a).1 = u + 1 ∨ (endpoints a).2 = u) ↔
        F.depthOf a ≤ cut)) :
    Represents F (cover F endpoints u (F.depthOf (JumpForestCommonAncestor.query F node label).1))
      node cut := by
  intro a path
  unfold cover
  rw [splitCover_spec valid fit labelFit path, decide_eq_true_eq]
  exact prefixCoverage a path

private theorem copyAt (input : Input L) {s : State L} {dst src : Fin 15}
    (fetch : (program : Program L)[s.pc]? = some (.add dst src registers.zero))
    (pc : s.pc + 1 < (program : Program L).size) (z : (reg s registers.zero).val = 0) :
    ∃ t, step program input s = some (.next t) ∧ t.pc = s.pc + 1 ∧
      (reg t dst).val = (reg s src).val ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) := by
  obtain ⟨t, st, tp, w, frame, mem⟩ := step_add_at (input := input) fetch pc
  have fits : (reg s src).val + (reg s registers.zero).val < 2 ^ bits := by
    rw [z, Nat.add_zero]
    exact (reg s src).isLt
  exact ⟨t, st, tp, by rw [w, PaperB.WordOps.add_no_wrap _ _ fits, z, Nat.add_zero], mem, frame⟩

private theorem callTest (input : Input L) {s : State L} {entry ret node base left right u bound : Nat}
    {F : JumpForest} {endpoints : Nat → Nat × Nat}
    (fetch : (program : Program L)[s.pc]? = some (.goto entry))
    (ent : entry < 68) (returns : ret < 68)
    (placed : Placed (program : Program L) entry (block entry ret))
    (cols : Columns base left right F endpoints s.data) (fit : node < F.size)
    (ready : Ready base left right node u bound s) :
    ∃ t k, k ≤ 17 ∧ Steps program input k s t ∧ t.pc = ret ∧
      (reg t flag).val = (cover F endpoints u bound node).toNat ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ value → r ≠ flag → reg t r = reg s r) := by
  let entryState : State L := {s with pc := entry}
  have go : step program input s = some (.next entryState) :=
    step_goto_at (input := input) fetch (by rw [progSize]; exact ent)
  have r : Ready base left right node u bound entryState :=
    readyOfFrame ready (fun _ _ => rfl) ready.nodeVal
  have c : Columns base left right F endpoints entryState.data := cols
  obtain ⟨t, k, work, run, pc, out, mem, frame⟩ := run_linked_test input
    (s := entryState) rfl (by rw [progSize]; exact returns) placed c fit r
  exact ⟨t, k + 1, by omega, .cons go run, pc, out, mem, frame⟩

private theorem branchCovered (input : Input L) {s : State L} {yes no : Nat}
    (fetch : (program : Program L)[s.pc]? = some (.branchLt registers.zero flag yes no))
    (yesFits : yes < 68) (noFits : no < 68) (z : (reg s registers.zero).val = 0)
    {hit : Bool} (val : (reg s flag).val = hit.toNat) :
    ∃ t, step program input s = some (.next t) ∧ t.pc = (if hit then yes else no) ∧
      t.data = s.data ∧ (∀ r : Fin 15, reg t r = reg s r) := by
  cases hit with
  | false =>
    obtain ⟨t, st, pc, frame, mem⟩ := step_branchLt_false (input := input) fetch
      (by rw [z, val]; decide) (by rw [progSize]; exact noFits)
    exact ⟨t, st, pc, mem, frame⟩
  | true =>
    obtain ⟨t, st, pc, frame, mem⟩ := step_branchLt_true (input := input) fetch
      (by rw [z, val]; decide) (by rw [progSize]; exact yesFits)
    exact ⟨t, st, pc, mem, frame⟩

private theorem readTest (input : Input L) {s : State L} {pc entry ret : Nat}
    {node old next field : Nat} {bank : Fin 15} {F : JumpForest}
    {base left right u bound : Nat} {endpoints : Nat → Nat × Nat}
    (start : s.pc = pc) (cont : pc + 4 < 68)
    (reader : Placed (program : Program L) pc (recordField candidate bank cursor))
    (call : (program : Program L)[pc + 4]? = some (.goto entry))
    (ent : entry < 68) (retFits : ret < 68)
    (test : Placed (program : Program L) entry (block entry ret))
    (cols : Columns base left right F endpoints s.data)
    (fit : next < F.size) (oldReady : Ready base left right old u bound s)
    (nb : bank ≠ candidate) (cursorVal : (reg s cursor).val = node)
    (baseVal : (reg s bank).val = field) (room : field + 3 * node < workCap)
    (cell : (s.data[field + 3 * node]?).map Fin.val = some next) :
    ∃ t k, k ≤ 21 ∧ Steps program input k s t ∧ t.pc = ret ∧
      (reg t flag).val = (cover F endpoints u bound next).toNat ∧
      (reg t candidate).val = next ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ candidate → r ≠ value → r ≠ flag → reg t r = reg s r) := by
  obtain ⟨a, sa, ap, am, found, ar⟩ := recordField_steps input reader start
    (by rw [progSize]; exact cont) nb (by decide) (by rw [baseVal, cursorVal]; exact room)
  have value : (reg a candidate).val = next := by
    rw [baseVal, cursorVal] at found
    have actual := cell
    rw [found, Option.map_some] at actual
    exact Option.some.inj actual
  have pre : Ready base left right next u bound a :=
    readyOfFrame oldReady (Frame.ofOnly (by decide) ar) value
  obtain ⟨t, k, work, at', tp, hit, tm, tr⟩ :=
    callTest input (ap.symm ▸ call) ent retFits test (am.symm ▸ cols) fit pre
  exact ⟨t, 4 + k, by omega, sa.append at', tp, hit,
    (congrArg Fin.val (tr candidate (by decide) (by decide))).trans value,
    tm.trans am, fun r nc nv nf => (tr r nv nf).trans (ar r nc)⟩

private theorem checkedFrame {s t : State L}
    (regs : ∀ r : Fin 15, r ≠ candidate → r ≠ value → r ≠ flag → reg t r = reg s r) :
    Frame s t := by
  intro r live
  apply regs r
  · exact fun eq => (by decide : candidate ∉ liveRegisters) (eq ▸ live)
  · exact fun eq => (by decide : value ∉ liveRegisters) (eq ▸ live)
  · exact fun eq => (by decide : flag ∉ liveRegisters) (eq ▸ live)

/-- Refine one actual parent-or-jump round. The terminating case has the
covered parent in the candidate register. The other case updates both
cursors to the next uncovered node. -/
private theorem round (input : Input L) {s : State L} {F : JumpForest}
    {base left right u bound node : Nat} {endpoints : Nat → Nat × Nat}
    (pc : s.pc = 3) (cols : Columns base left right F endpoints s.data)
    (fit : node < F.size) (ready : Ready base left right node u bound s)
    (atNode : (reg s cursor).val = node) (parentBase : (reg s tinBase).val = base)
    (jumpBase : (reg s offsetBase).val = base + 2) :
    let p := F.parentOf node
    let j := F.jumpOf node
    let hit := cover F endpoints u bound
    let next := if hit j then p else j
    ∃ t k, k ≤ 48 ∧ Steps program input k s t ∧ Frame s t ∧ t.data = s.data ∧
      (if hit p then t.pc = 19 ∧ (reg t candidate).val = p
       else t.pc = 3 ∧ (reg t candidate).val = next ∧ (reg t cursor).val = next) := by
  let prog : Program L := program
  let p := F.parentOf node
  let j := F.jumpOf node
  let hit := cover F endpoints u bound
  have layoutFits := cols.records.fit
  rw [s.data_size] at layoutFits
  change base + 3 * F.size ≤ workCap at layoutFits
  have pFit := cols.records.valid.parentOf_lt_size fit
  have jFit := cols.records.valid.jumpOf_lt_size fit
  obtain ⟨a, ka, kaBound, sa, ap, aFlag, aCandidate, am, aRegs⟩ :=
    readTest input pc (by decide) parentReadPlaced
      (show prog[3 + 4]? = some (.goto 36) by rfl') (by decide) (by decide)
      parentTestPlaced cols pFit ready (by decide) atNode parentBase (by omega)
      (cols.records.parent node fit)
  have aFrame := checkedFrame aRegs
  have az := (congrArg Fin.val (aFrame registers.zero (by decide))).trans ready.zero
  have fetchA : prog[a.pc]? = some (.branchLt registers.zero flag 19 9) := by rw [ap]; rfl'
  obtain ⟨b, ab, bp, bm, br⟩ :=
    branchCovered input fetchA (by decide) (by decide) az aFlag
  have bFrame : Frame s b := fun r h => (br r).trans (aFrame r h)
  have bMem := bm.trans am
  have bCandidate := (congrArg Fin.val (br candidate)).trans aCandidate
  by_cases coveredParent : hit p = true
  · have done : b.pc = 19 := bp.trans (ite_eq_left coveredParent)
    refine ⟨b, ka + 1, by omega, sa.append (.cons ab (.zero b)), bFrame, bMem, ?_⟩
    exact ite_eq_left coveredParent ▸ ⟨done, bCandidate⟩
  · have bp9 : b.pc = 9 := bp.trans (ite_eq_right coveredParent)
    have save : prog[b.pc]? = some (.add savedParent candidate registers.zero) := by rw [bp9]; rfl'
    have bz := (congrArg Fin.val (bFrame registers.zero (by decide))).trans ready.zero
    obtain ⟨c, bc, cp, cSave, cm, cr⟩ := copyAt input save
      (by rw [progSize, bp9]; decide) bz
    have cFrame := bFrame.trans (Frame.ofOnly (by decide : savedParent ∉ liveRegisters) cr)
    have cMem := cm.trans bMem
    have cVal := (congrArg Fin.val (cr candidate (by decide))).trans bCandidate
    have cReady := readyOfFrame ready cFrame cVal
    have cCursor : (reg c cursor).val = node :=
      (congrArg Fin.val ((cr cursor (by decide)).trans
        ((br cursor).trans (aRegs cursor (by decide) (by decide) (by decide))))).trans atNode
    have cJump := (congrArg Fin.val (cFrame offsetBase (by decide))).trans jumpBase
    obtain ⟨d, kd, kdBound, cd, dp, dFlag, dCandidate, dm, dRegs⟩ :=
      readTest input (cp.trans (congrArg (· + 1) bp9)) (by decide) jumpReadPlaced
        (show prog[10 + 4]? = some (.goto 52) by rfl') (by decide) (by decide)
        jumpTestPlaced (cMem.symm ▸ cols) jFit cReady (by decide) cCursor cJump
        (by omega) (by rw [cMem]; exact cols.records.jump node fit)
    have dFrame := cFrame.trans (checkedFrame dRegs)
    have dz := (congrArg Fin.val (dFrame registers.zero (by decide))).trans ready.zero
    have fetchJ : prog[d.pc]? = some (.branchLt registers.zero flag 16 17) := by rw [dp]; rfl'
    obtain ⟨e, de, ep, em, er⟩ :=
      branchCovered input fetchJ (by decide) (by decide) dz dFlag
    have eFrame : Frame s e := fun r h => (er r).trans (dFrame r h)
    have eMem := em.trans (dm.trans cMem)
    have pre : Steps prog input (ka + (((kd + 1) + 1) + 1)) s e :=
      sa.append (.cons ab (.cons bc (cd.append (.cons de (.zero e)))))
    let next := if hit j then p else j
    have choose : ∃ f added, added ≤ 1 ∧ Steps prog input added e f ∧
        f.pc = 17 ∧ (reg f candidate).val = next ∧ Frame s f ∧ f.data = s.data := by
      by_cases coveredJump : hit j = true
      · have ep16 : e.pc = 16 := ep.trans (ite_eq_left coveredJump)
        have fetched : prog[e.pc]? = some (.add candidate savedParent registers.zero) := by rw [ep16]; rfl'
        obtain ⟨f, ef, fp, fVal, fm, fr⟩ := copyAt input fetched
          (by rw [progSize, ep16]; decide)
          ((congrArg Fin.val (eFrame registers.zero (by decide))).trans ready.zero)
        have seen := (congrArg Fin.val ((er savedParent).trans
          (dRegs savedParent (by decide) (by decide) (by decide)))).trans (cSave.trans bCandidate)
        exact ⟨f, 1, Nat.le_refl _, .cons ef (.zero f), fp.trans (congrArg (· + 1) ep16),
          fVal.trans (seen.trans (ite_eq_left coveredJump).symm),
          eFrame.trans (Frame.ofOnly (by decide : candidate ∉ liveRegisters) fr), fm.trans eMem⟩
      · exact ⟨e, 0, Nat.zero_le _, .zero e, ep.trans (ite_eq_right coveredJump),
          (congrArg Fin.val (er candidate)).trans (dCandidate.trans (ite_eq_right coveredJump).symm),
          eFrame, eMem⟩
    obtain ⟨f, added, addedBound, ef, fp, fVal, fFrame, fm⟩ := choose
    have loadCursor : prog[f.pc]? = some (.add cursor candidate registers.zero) := by rw [fp]; rfl'
    obtain ⟨g, fg, gp, gCursor, gm, gr⟩ := copyAt input loadCursor
      (by rw [progSize, fp]; decide)
      ((congrArg Fin.val (fFrame registers.zero (by decide))).trans ready.zero)
    have back : prog[g.pc]? = some (.goto 3) := by rw [gp, fp]; rfl'
    let t : State L := {g with pc := 3}
    have gt : step prog input g = some (.next t) :=
      step_goto_at (input := input) back (by rw [progSize]; decide)
    have kBound : ka + (((kd + 1) + 1) + 1) + (added + 2) ≤ 48 := by omega
    refine ⟨t, _, kBound, pre.append (ef.append (.cons fg (.cons gt (.zero t)))),
      fFrame.trans (Frame.ofOnly (by decide : cursor ∉ liveRegisters) gr), gm.trans fm, ?_⟩
    exact ite_eq_right coveredParent ▸ ⟨rfl,
      (congrArg Fin.val (gr candidate (by decide))).trans fVal, gCursor.trans fVal⟩

private theorem simulateFalse (input : Input L) {F : JumpForest}
    {base left right u bound : Nat} {endpoints : Nat → Nat × Nat}
    (fuel : Nat) :
    ∀ {s : State L} {node : Nat}, s.pc = 3 →
      Columns base left right F endpoints s.data → node < F.size →
      Ready base left right node u bound s →
      (reg s cursor).val = node → (reg s tinBase).val = base → (reg s offsetBase).val = base + 2 →
      cover F endpoints u bound node = false → F.depthOf node ≤ fuel →
      let result := seekFalse F (cover F endpoints u bound) fuel node
      ∃ t k, k ≤ 48 * result.2 ∧ Steps program input k s t ∧ t.pc = 19 ∧
        (reg t candidate).val = result.1 ∧ t.data = s.data ∧ Frame s t := by
  induction fuel with
  | zero =>
    intro s node pc cols fit ready atNode par jump absent depth
    have h : F.depthOf node ≤ bound := by omega
    simp [cover, splitCover, h] at absent
  | succ fuel ih =>
    intro s node pc cols fit ready atNode par jump absent depth
    let hit := cover F endpoints u bound
    let p := F.parentOf node
    let j := F.jumpOf node
    let next := if hit j then p else j
    obtain ⟨t, k, boundK, st, frame, mem, effect⟩ :=
      round input pc cols fit ready atNode par jump
    change (if hit p then t.pc = 19 ∧ (reg t candidate).val = p
      else t.pc = 3 ∧ (reg t candidate).val = next ∧ (reg t cursor).val = next) at effect
    by_cases present : hit p = true
    · rw [ite_eq_left present] at effect
      have result : seekFalse F hit (fuel + 1) node = (p, 1) := by
        simp only [seekFalse, show hit (F.parentOf node) = true from present, ite_true]
        rfl
      change ∃ t k, k ≤ 48 * (seekFalse F hit (fuel + 1) node).2 ∧
        Steps program input k s t ∧ t.pc = 19 ∧
        (reg t candidate).val = (seekFalse F hit (fuel + 1) node).1 ∧ t.data = s.data ∧ Frame s t
      rw [result]
      exact ⟨t, k, by omega, st, effect.1, effect.2, mem, frame⟩
    · rw [ite_eq_right present] at effect
      have valid := cols.records.valid
      obtain ⟨_, inv⟩ := valid.exists_forestInvariant
      have pos : 0 < node := by
        apply Nat.pos_of_ne_zero
        intro eq
        rw [eq] at absent
        simp [cover, splitCover, inv.root_depth] at absent
      have pDepth := (inv.nodes node fit).pos_depth pos
      have jDepth := inv.depth_jump_lt pos fit
      have nextFit : next < F.size := by
        unfold next
        split
        · exact valid.parentOf_lt_size fit
        · exact valid.jumpOf_lt_size fit
      have nextDepth : F.depthOf next ≤ fuel := by
        unfold next
        split <;> dsimp [p, j] at * <;> omega
      have nextAbsent : hit next = false := by
        unfold next
        split <;> rename_i cond <;> first
        | cases h : hit p <;> simp_all
        | cases h : hit j <;> simp_all
      have nextReady := readyOfFrame ready frame effect.2.1
      have nextPar := (congrArg Fin.val (frame tinBase (by decide))).trans par
      have nextJump := (congrArg Fin.val (frame offsetBase (by decide))).trans jump
      obtain ⟨out, kTail, tailBound, tail, ret, val, same, tailFrame⟩ :=
        ih effect.1 (mem.symm ▸ cols) nextFit nextReady effect.2.2 nextPar nextJump nextAbsent nextDepth
      change kTail ≤ 48 * (seekFalse F hit fuel next).2 at tailBound
      have result : seekFalse F hit (fuel + 1) node =
          ((seekFalse F hit fuel next).1, (seekFalse F hit fuel next).2 + 1) := by
        simp only [seekFalse, ite_eq_right (show hit (F.parentOf node) ≠ true from present)]
        rfl
      change ∃ t k, k ≤ 48 * (seekFalse F hit (fuel + 1) node).2 ∧
        Steps program input k s t ∧ t.pc = 19 ∧
        (reg t candidate).val = (seekFalse F hit (fuel + 1) node).1 ∧ t.data = s.data ∧ Frame s t
      rw [result]
      exact ⟨out, k + kTail, by omega, st.append tail, ret, val, same.trans mem, frame.trans tailFrame⟩

/-- Actual instruction count for the packed climb, assuming the common
ancestor depth is already in its register. The graph and packed arrays
are read-only for the entire run. -/
theorem run_seek (input : Input L) (s : State L) {F : JumpForest}
    {base left right u bound node cut n logBound : Nat} {endpoints : Nat → Nat × Nat}
    (cols : Columns base left right F endpoints s.data)
    (fit : node < F.size) (ready : Ready base left right node u bound s)
    (parentBase : (reg s tinBase).val = base) (jumpBase : (reg s offsetBase).val = base + 2)
    (represents : Represents F (cover F endpoints u bound) node cut)
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t trace work, work ≤ 144 * logBound + 68 ∧
      run program input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t candidate).val = F.ancestorAtDepth node cut ∧ t.data = s.data ∧
      SuccessfulTrace program input (Phase.initial s) trace ⟨t, work⟩ ∧
      tracePeakWords input trace = inputCap + workCap + 15 ∧ Frame s t := by
  let prog : Program L := program
  let hit := cover F endpoints u bound
  let start := Phase.initial s
  have model := seek_spec cols.records.valid fit represents nodes power
  obtain ⟨a, sa, ap, aCursor, am, ar⟩ := copyAt input
    (show prog[start.pc]? = some (.add cursor candidate registers.zero) by rfl')
    (by rw [progSize]; exact (show 1 < 68 by decide)) ready.zero
  have aFrame := Frame.ofOnly (by decide : cursor ∉ liveRegisters) ar
  have aCandidate := (congrArg Fin.val (ar candidate (by decide))).trans ready.nodeVal
  have aReady := readyOfFrame ready aFrame aCandidate
  have call : prog[a.pc]? = some (.goto 20) := by rw [ap]; rfl'
  obtain ⟨b, kb, kbBound, ab, bp, bFlag, bm, br⟩ :=
    callTest input call (by decide) (by decide) rootTestPlaced (am.symm ▸ cols) fit aReady
  have bFrame : Frame s b := aFrame.trans
    (checkedFrame (fun r _ nv nf => br r nv nf))
  have fetch : prog[b.pc]? = some (.branchLt registers.zero flag 19 3) := by rw [bp]; rfl'
  obtain ⟨c, bc, cp, cm, cr⟩ := branchCovered input fetch (by decide) (by decide)
    ((congrArg Fin.val (bFrame registers.zero (by decide))).trans ready.zero) bFlag
  change c.pc = (if hit node then 19 else 3) at cp
  have cFrame : Frame s c := fun r h => (cr r).trans (bFrame r h)
  have cMem := cm.trans (bm.trans am)
  have cCandidate := (congrArg Fin.val ((cr candidate).trans
    (br candidate (by decide) (by decide)))).trans aCandidate
  have prelude : Steps prog input ((kb + 1) + 1) start c :=
    .cons sa (ab.append (.cons bc (.zero c)))
  have tail : ∃ t k, k ≤ 48 * (seek F hit node).2 ∧ Steps prog input k c t ∧
      t.pc = 19 ∧ (reg t candidate).val = (seek F hit node).1 ∧ t.data = s.data ∧ Frame s t := by
    cases initial : hit node with
    | true =>
      have stop : c.pc = 19 := cp.trans (ite_eq_left initial)
      exact ⟨c, 0, Nat.zero_le _, .zero c, stop,
        by simpa only [seek, initial, ite_true] using cCandidate, cMem, cFrame⟩
    | false =>
      have off : hit node ≠ true := fun h => by rw [initial] at h; cases h
      have cp3 : c.pc = 3 := cp.trans (ite_eq_right off)
      have cCursor := (congrArg Fin.val ((cr cursor).trans
        (br cursor (by decide) (by decide)))).trans (aCursor.trans ready.nodeVal)
      have cReady := readyOfFrame ready cFrame cCandidate
      obtain ⟨t, k, boundK, ct, tp, val, same, tailFrame⟩ :=
        simulateFalse input (F.depthOf node) cp3 (cMem.symm ▸ cols) fit cReady cCursor
          ((congrArg Fin.val (cFrame tinBase (by decide))).trans parentBase)
          ((congrArg Fin.val (cFrame offsetBase (by decide))).trans jumpBase) initial (Nat.le_refl _)
      have sought : seek F hit node = seekFalse F hit (F.depthOf node) node := by
        simp [seek, initial]
      exact ⟨t, k, by rw [sought]; exact boundK, ct, tp,
        by rw [sought]; exact val, same.trans cMem, cFrame.trans tailFrame⟩
  obtain ⟨t, k, tk, ct, tp, val, mem, frame⟩ := tail
  have stop : step prog input t = some (.halted t) := by
    apply step_halt_at
    rw [tp]
    rfl'
  have execution := (prelude.append ct).halts stop
  obtain ⟨trace, replay⟩ := run_has_successfulTrace execution
  have moves : (seek F hit node).2 ≤ 3 * logBound + 1 := model.2
  exact ⟨t, trace, _, by omega, execution, val.trans model.1, mem, replay, replay.peak_eq, frame⟩

/-- The parent-and-jump loop has a single return slot even though its
three coverage subroutines live later in the instruction array. -/
def phase : Phase L where
  code := program
  haltPC := 19
  haltFits := by rw [progSize]; decide
  haltAt := by rfl'
  uniqueHalt := by
    intro i fetch
    by_cases head : i < 20
    · have fetched : (body (bits := bits))[i]? = some .halt := by
        unfold program at fetch
        rw [List.getElem?_toArray, List.getElem?_append_left (show i < body.length from head)] at fetch
        exact fetch
      by_cases finish : i = 19
      · exact finish
      · have early : i < 19 := by omega
        have hTake : ((body (bits := bits)).take 19)[i]? = some .halt := by
          rw [List.getElem?_take_of_lt early]
          exact fetched
        have allEarly : ((body (bits := bits)).take 19).all (@nonHalt bits L) = true := rfl
        have impossible := List.all_eq_true.mp allEarly _ (List.mem_of_getElem? hTake)
        cases impossible
    · have fetched : (block 20 2 ++ (block 36 8 ++ block 52 15))[i - 20]? = some .halt := by
        unfold program at fetch
        rw [List.getElem?_toArray, List.getElem?_append_right (show body.length ≤ i from
          Nat.le_of_not_gt head)] at fetch
        exact fetch
      have allLater : (block 20 2 ++ (block 36 8 ++ block 52 15)).all (@nonHalt bits L) = true := by
        simp only [List.all_append, relocatedSubroutine_nonHalt, Bool.and_self]
      have impossible := List.all_eq_true.mp allLater _ (List.mem_of_getElem? fetched)
      cases impossible

/-- The same bound when the packed climb is installed in a larger
program and its halt instruction is replaced by the linked return. -/
theorem run_linked_seek (input : Input L) {caller : Program L} {entry ret : Nat}
    {s : State L} (pc : s.pc = entry) (retFits : ret < caller.size)
    (placed : Placed caller entry (relocatedSubroutine (program : Program L) entry ret))
    {F : JumpForest} {base left right u bound node cut n logBound : Nat}
    {endpoints : Nat → Nat × Nat} (cols : Columns base left right F endpoints s.data)
    (fit : node < F.size) (ready : Ready base left right node u bound s)
    (parentBase : (reg s tinBase).val = base) (jumpBase : (reg s offsetBase).val = base + 2)
    (represents : Represents F (cover F endpoints u bound) node cut)
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t work, work ≤ 144 * logBound + 68 ∧ Steps caller input work s t ∧ t.pc = ret ∧
      (reg t candidate).val = F.ancestorAtDepth node cut ∧ t.data = s.data ∧ Frame s t := by
  obtain ⟨t, _, work, time, exactRun, answer, mem, _, _, frame⟩ :=
    run_seek input s cols fit ready parentBase jumpBase represents nodes power
  have fetch (i : Nat) (op : Instr bits 15) (fromLocal : (program : Program L)[i]? = some op) :
      caller[entry + i]? = some (mapHaltToGoto entry ret op) := by
    apply placed i
    unfold relocatedSubroutine
    rw [List.getElem?_map, Array.getElem?_toList, fromLocal]
    rfl
  have link := linked_return_of_halt_map exactRun fetch retFits
  have begin : relocateStatePC entry (Phase.initial s) = s := by
    simp only [relocateStatePC, Phase.initial, Nat.add_zero]
    exact congrArg (fun pc => {s with pc := pc}) pc.symm
  rw [begin] at link
  exact ⟨{t with pc := ret}, work, time, link, rfl, answer, mem, frame⟩

end PaperB.RamForestProgram.CutoffClimb
