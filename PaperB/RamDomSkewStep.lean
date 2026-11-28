module

public import PaperB.RamSkewJumpAlign

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.DomSkewStep

open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram.DepthSeek
open PaperB.RamForestProgram.SkewJumpAlign (lcaPhase run_lca)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

private abbrev current : Fin 15 := registers.stackBase
private abbrev predecessor : Fin 15 := registers.remain

private def entryCode : Program L :=
  #[.add registers.tmp registers.stackBase registers.one,
    .add registers.tmp registers.tmp registers.one,
    .add registers.tmp registers.tmp registers.one,
    .loadData current registers.tmp,
    .add predecessor registers.value registers.zero, .halt]

private def exitCode : Program L :=
  #[.add registers.ptr current registers.zero,
    .add registers.stackBase tinBase tinBase,
    .add registers.stackBase registers.stackBase count, .halt]

private def entryPhase : Phase L := Phase.ofLast entryCode 5 rfl rfl rfl
private def exitPhase : Phase L := Phase.ofLast exitCode 3 rfl rfl rfl

/-- A dominator fold update with the old accumulator in scratch word 3
and the next predecessor already read from the incoming array. -/
structure Entry (Q : Nat) (F : JumpForest) (cur rhs : Nat) (s : State L) : Prop where
  room : 5 * Q + 3 < workCap
  records : Records (2 * Q) F s.data
  curFit : cur < F.size
  rhsFit : rhs < F.size
  saved : (s.data[5 * Q + 3]?).map Fin.val = some cur
  rhsVal : (reg s registers.value).val = rhs
  zeroVal : (reg s registers.zero).val = 0
  oneVal : (reg s registers.one).val = 1
  countVal : (reg s count).val = Q
  tinVal : (reg s tinBase).val = 2 * Q
  toutVal : (reg s toutBase).val = 2 * Q + 1
  offsetVal : (reg s offsetBase).val = 2 * Q + 2
  stackVal : (reg s registers.stackBase).val = 5 * Q

private theorem addAt (input : Input L) {code : Program L} {s : State L} {dst x y : Fin 15}
    (f : code[s.pc]? = some (.add dst x y)) (pc : s.pc + 1 < code.size)
    (fit : (reg s x).val + (reg s y).val < 2 ^ bits) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧
      (reg t dst).val = (reg s x).val + (reg s y).val ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) := by
  obtain ⟨t, st, next, v, keep, mem⟩ := step_add_at (input := input) f pc
  exact ⟨t, st, next, by rw [v, PaperB.WordOps.add_no_wrap _ _ fit], mem, keep⟩

private theorem entryRun (input : Input L) (s : State L) {Q cur rhs : Nat} {F : JumpForest}
    (init : Entry Q F cur rhs s) :
    ∃ t, run entryPhase.code input 6 (Phase.initial s) = some ⟨t, 6⟩ ∧
      SkewJumpAlign.Ready (2 * Q) F cur rhs t ∧ t.data = s.data := by
  let c : Program L := entryPhase.code
  let s₀ := Phase.initial s
  have fit : 5 * Q + 3 < 2 ^ bits := Nat.lt_of_lt_of_le init.room hw
  have f₀ : c[s₀.pc]? = some (.add registers.tmp registers.stackBase registers.one) := rfl
  obtain ⟨a, sa, ap, av, am, ar⟩ := addAt input f₀ (show 1 < 6 by decide) (by
    change (reg s registers.stackBase).val + (reg s registers.one).val < 2 ^ bits
    rw [init.stackVal, init.oneVal]
    omega)
  have aAddr : (reg a registers.tmp).val = 5 * Q + 1 := by
    rw [av]
    change (reg s registers.stackBase).val + (reg s registers.one).val = _
    rw [init.stackVal, init.oneVal]
  have aOne : (reg a registers.one).val = 1 :=
    (congrArg Fin.val (ar _ (by decide))).trans init.oneVal
  have f₁ : c[a.pc]? = some (.add registers.tmp registers.tmp registers.one) := by rw [ap]; rfl
  obtain ⟨b, ab, bp, bv, bm, br⟩ := addAt input f₁ (by rw [ap]; exact (show 2 < 6 by decide))
    (by rw [aAddr, aOne]; omega)
  have bAddr : (reg b registers.tmp).val = 5 * Q + 2 := by rw [bv, aAddr, aOne]
  have bOne : (reg b registers.one).val = 1 := (congrArg Fin.val (br _ (by decide))).trans aOne
  have f₂ : c[b.pc]? = some (.add registers.tmp registers.tmp registers.one) := by rw [bp, ap]; rfl
  obtain ⟨d, bd, dp, dv, dm, dr⟩ := addAt input f₂ (by rw [bp, ap]; exact (show 3 < 6 by decide))
    (by rw [bAddr, bOne]; omega)
  have dAddr : (reg d registers.tmp).val = 5 * Q + 3 := by rw [dv, bAddr, bOne]
  have dMem := dm.trans (bm.trans am)
  have cell : (d.data[(reg d registers.tmp).val]?).map Fin.val = some cur := by
    rw [dMem, dAddr]
    exact init.saved
  cases load : d.data[(reg d registers.tmp).val]? with
  | none => simp [load] at cell
  | some word =>
    have value : word.val = cur := by rw [load, Option.map_some] at cell; exact Option.some.inj cell
    have f₃ : c[d.pc]? = some (.loadData current registers.tmp) := by rw [dp, bp, ap]; rfl
    obtain ⟨e, de, ep, ev, er, em⟩ := step_loadData_at (input := input) f₃ load
      (by rw [dp, bp, ap]; exact (show 4 < 6 by decide))
    have eFrame (r : Fin 15) (nr : r ≠ current) (nt : r ≠ registers.tmp) : reg e r = reg s r :=
      (er r nr).trans ((dr r nt).trans ((br r nt).trans (ar r nt)))
    have eZero := (congrArg Fin.val (eFrame registers.zero (by decide) (by decide))).trans init.zeroVal
    have eRhs := (congrArg Fin.val (eFrame registers.value (by decide) (by decide))).trans init.rhsVal
    have f₄ : c[e.pc]? = some (.add predecessor registers.value registers.zero) := by
      rw [ep, dp, bp, ap]
      rfl
    obtain ⟨t, et, tp, tv, tm, tr⟩ := addAt input f₄
      (by rw [ep, dp, bp, ap]; exact (show 5 < 6 by decide))
      (by rw [eZero, Nat.add_zero]; exact (reg e registers.value).isLt)
    have stop : step c input t = some (.halted t) := by
      apply step_halt_at
      rw [tp, ep, dp, bp, ap]
      rfl
    have execution := (Steps.cons sa (.cons ab (.cons bd (.cons de (.cons et (.zero t)))))).halts stop
    have sameData := tm.trans (em.trans dMem)
    have keep (r : Fin 15) (np : r ≠ predecessor) (nc : r ≠ current) (nt : r ≠ registers.tmp) :
        reg t r = reg s r := (tr r np).trans (eFrame r nc nt)
    exact ⟨t, execution, ⟨sameData.symm ▸ init.records, init.curFit, init.rhsFit,
      (congrArg Fin.val (tr _ (by decide))).trans ((congrArg Fin.val ev).trans value),
      tv.trans (by rw [eRhs, eZero, Nat.add_zero]),
      (congrArg Fin.val (keep _ (by decide) (by decide) (by decide))).trans init.tinVal,
      (congrArg Fin.val (keep _ (by decide) (by decide) (by decide))).trans init.toutVal,
      (congrArg Fin.val (keep _ (by decide) (by decide) (by decide))).trans init.offsetVal,
      (congrArg Fin.val (keep _ (by decide) (by decide) (by decide))).trans init.zeroVal⟩, sameData⟩

private theorem exitRun (input : Input L) (s : State L) {Q result : Nat}
    (room : 5 * Q < 2 ^ bits) (zero : (reg s registers.zero).val = 0)
    (tin : (reg s tinBase).val = 2 * Q) (num : (reg s count).val = Q)
    (value : (reg s current).val = result) :
    ∃ t, run exitPhase.code input 4 (Phase.initial s) = some ⟨t, 4⟩ ∧
      (reg t registers.ptr).val = result ∧ (reg t registers.stackBase).val = 5 * Q ∧
      t.data = s.data := by
  let c : Program L := exitPhase.code
  let s₀ := Phase.initial s
  have f₀ : c[s₀.pc]? = some (.add registers.ptr current registers.zero) := rfl
  obtain ⟨a, sa, ap, av, am, ar⟩ := addAt input f₀ (show 1 < 4 by decide) (by
    change (reg s current).val + (reg s registers.zero).val < 2 ^ bits
    rw [zero, Nat.add_zero]
    exact (reg s current).isLt)
  have va : (reg a registers.ptr).val = result := av.trans (by
    change (reg s current).val + (reg s registers.zero).val = _
    rw [value, zero, Nat.add_zero])
  have aTin : (reg a tinBase).val = 2 * Q := (congrArg Fin.val (ar _ (by decide))).trans tin
  have f₁ : c[a.pc]? = some (.add registers.stackBase tinBase tinBase) := by rw [ap]; rfl
  obtain ⟨b, ab, bp, bv, bm, br⟩ := addAt input f₁ (by rw [ap]; exact (show 2 < 4 by decide))
    (by rw [aTin]; omega)
  have bStack : (reg b registers.stackBase).val = 4 * Q := by rw [bv, aTin]; omega
  have bCount : (reg b count).val = Q :=
    (congrArg Fin.val ((br _ (by decide)).trans (ar _ (by decide)))).trans num
  have f₂ : c[b.pc]? = some (.add registers.stackBase registers.stackBase count) := by rw [bp, ap]; rfl
  obtain ⟨t, bt, tp, tv, tm, tr⟩ := addAt input f₂ (by rw [bp, ap]; exact (show 3 < 4 by decide))
    (by rw [bStack, bCount]; omega)
  have stop : step c input t = some (.halted t) := by
    apply step_halt_at
    rw [tp, bp, ap]
    rfl
  exact ⟨t, (Steps.cons sa (.cons ab (.cons bt (.zero t)))).halts stop,
    (congrArg Fin.val ((tr _ (by decide)).trans (br _ (by decide)))).trans va,
    tv.trans (by rw [bStack, bCount]; omega), tm.trans (bm.trans am)⟩

def phase : Phase L := entryPhase.link (lcaPhase.link exitPhase)

theorem preservesCaller (input : Input L) {s t : State L} {work : Nat}
    (exec : run phase.code input work (Phase.initial s) = some ⟨t, work⟩)
    (r : Fin 15) (live : r ∈ ([5, 7, 9, 11, 12, 13, 14] : List (Fin 15))) :
    reg t r = reg s r := by
  apply run_register_frame exec
  unfold phase
  refine link_register_frame ?_ (link_register_frame
    (SkewJumpAlign.lca_frame r live) ?_)
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at live
    rcases live with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl'

/-- An actual RAM call for one incoming predecessor. The previous
accumulator is read from the dominator arena. The LCA is returned in
register 0 and all dominator base registers are ready for the caller. -/
theorem run_update (input : Input L) (s : State L) {Q cur rhs n logBound : Nat}
    {F : JumpForest} (init : Entry Q F cur rhs s)
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t trace work result, work ≤ 192 * logBound + 71 ∧
      run phase.code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t registers.ptr).val = result ∧ (reg t registers.stackBase).val = 5 * Q ∧
      (∀ r : Fin 15, r ∈ ([5, 7, 9, 11, 12, 13, 14] : List (Fin 15)) → reg t r = reg s r) ∧
      result < F.size ∧
      (∀ a, IsAncestor F a result ↔ IsAncestor F a cur ∧ IsAncestor F a rhs) ∧
      t.data = s.data ∧ SuccessfulTrace phase.code input (Phase.initial s) trace ⟨t, work⟩ ∧
      tracePeakWords input trace = inputCap + workCap + 15 := by
  obtain ⟨a, sa, ready, am⟩ := entryRun input s init
  obtain ⟨b, _, k, kBound, ab, bVal, bm, _, _⟩ := run_lca input a ready nodes power
  have aCount : reg a count = reg s count :=
    run_register_frame sa count (by rfl')
  have bCount := (congrArg Fin.val ((SkewJumpAlign.lca_register_frame input ab count (by decide)).trans
    aCount)).trans init.countVal
  have bZero := (congrArg Fin.val (SkewJumpAlign.lca_register_frame input ab 7 (by decide))).trans ready.zero
  have bTin := (congrArg Fin.val (SkewJumpAlign.lca_register_frame input ab 11 (by decide))).trans ready.parentBase
  have room := Nat.lt_of_lt_of_le init.room hw
  obtain ⟨c, bc, cVal, cStack, cm⟩ := exitRun input b (by omega) bZero bTin bCount bVal
  obtain ⟨d, _, dRegs, dm, ad, _, _⟩ :=
    run_linked_pair lcaPhase exitPhase.code (Nat.zero_lt_succ 3) ab bc
  have suffix : 0 < (lcaPhase.link exitPhase : Phase L).code.size :=
    Nat.zero_lt_of_lt (lcaPhase.link exitPhase : Phase L).haltFits
  obtain ⟨t, trace, tRegs, tm, exec, checked, peak⟩ :=
    run_linked_pair entryPhase (lcaPhase.link exitPhase).code suffix sa ad
  have sameReg (r : Fin 15) : reg t r = reg c r := by
    unfold reg readReg
    simp only [tRegs, dRegs]
  have h := JumpForestCommonAncestor.query_exact init.records.valid init.curFit init.rhsFit
  exact ⟨t, trace, 6 + (k + 4), _, by omega, exec,
    (congrArg Fin.val (sameReg _)).trans cVal, (congrArg Fin.val (sameReg _)).trans cStack,
    fun r live => preservesCaller input exec r live, h.1, fun a => (h.2.2.2 a).symm,
    tm.trans (dm.trans (cm.trans (bm.trans am))), checked, peak⟩

/-- Replace one caller instruction by a call into the appended update.
The local halt becomes the jump back to the caller. -/
def install (caller : Program L) (site returnPC : Nat) (siteFits : site < caller.size) :
    Program L :=
  caller.set site (.goto caller.size) siteFits ++
    ((phase : Phase L).code.map (relocateInstr caller.size)).set (phase : Phase L).haltPC
      (.goto returnPC) (by simpa only [Array.size_map] using (phase : Phase L).haltFits)

theorem fetch_before_call (caller : Program L) {site returnPC j : Nat}
    (siteFits : site < caller.size) (before : j < caller.size) (other : j ≠ site) :
    (install caller site returnPC siteFits)[j]? = caller[j]? := by
  unfold install
  rw [Array.getElem?_append_left (by simpa only [Array.size_set] using before),
    Array.getElem?_set_ne siteFits (Ne.symm other)]

/-- Installing an update away from the caller's halt preserves the
single halt required by the outer phase linker. -/
def installPhase (caller : Phase L) (site returnPC : Nat)
    (siteFits : site < caller.code.size) (notHalt : caller.haltPC ≠ site) : Phase L where
  code := install caller.code site returnPC siteFits
  haltPC := caller.haltPC
  haltFits := by
    simp only [install, Array.size_append, Array.size_set]
    exact Nat.lt_of_lt_of_le caller.haltFits (Nat.le_add_right _ _)
  haltAt := (fetch_before_call caller.code siteFits caller.haltFits notHalt).trans caller.haltAt
  uniqueHalt := by
    intro i h
    by_cases before : i < caller.code.size
    · by_cases patched : i = site
      · rw [patched] at h
        unfold install at h
        rw [Array.getElem?_append_left (by simpa only [Array.size_set] using siteFits),
          Array.getElem?_set_self siteFits] at h
        cases h
      · exact caller.uniqueHalt i ((fetch_before_call caller.code siteFits before patched).symm.trans h)
    · unfold install at h
      rw [Array.getElem?_append_right (by rw [Array.size_set]; omega), Array.size_set] at h
      by_cases returned : i - caller.code.size = (phase : Phase L).haltPC
      · rw [returned, Array.getElem?_set_self] at h
        cases h
      · rw [Array.getElem?_set_ne (by simpa only [Array.size_map] using (phase : Phase L).haltFits)
          (Ne.symm returned), Array.getElem?_map] at h
        cases fetched : (phase : Phase L).code[i - caller.code.size]? with
        | none => rw [fetched, Option.map_none] at h; cases h
        | some op =>
          rw [fetched, Option.map_some] at h
          have oldHalt : op = Instr.halt := by cases op <;> cases h <;> rfl
          subst op
          exact (returned ((phase : Phase L).uniqueHalt _ fetched)).elim

theorem installed_update (caller : Program L) {site returnPC : Nat}
    (siteFits : site < caller.size) (returns : returnPC < caller.size)
    (input : Input L) {s : State L} (pc : s.pc = site) {Q cur rhs n logBound : Nat}
    {F : JumpForest} (init : Entry Q F cur rhs s)
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t work result, work ≤ 192 * logBound + 72 ∧
      Steps (install caller site returnPC siteFits) input work s t ∧ t.pc = returnPC ∧
      (reg t registers.ptr).val = result ∧ (reg t registers.stackBase).val = 5 * Q ∧
      (∀ r : Fin 15, r ∈ ([5, 7, 9, 11, 12, 13, 14] : List (Fin 15)) → reg t r = reg s r) ∧
      result < F.size ∧
      (∀ a, IsAncestor F a result ↔ IsAncestor F a cur ∧ IsAncestor F a rhs) ∧
      t.data = s.data := by
  let linked := install caller site returnPC siteFits
  have size : linked.size = caller.size + (phase : Phase L).code.size := by
    simp only [linked, install, Array.size_append, Array.size_set, Array.size_map]
  have enter : linked[s.pc]? = some (.goto caller.size) := by
    rw [pc]
    unfold linked install
    rw [Array.getElem?_append_left (by simpa only [Array.size_set] using siteFits)]
    exact Array.getElem?_set_self siteFits
  have begin := step_goto_at (input := input) enter (by
    rw [size]
    have := (phase : Phase L).haltFits
    omega)
  obtain ⟨out, _, k, result, bound, run, ptr, stack, frame, fit, sem, mem, _, _⟩ :=
    run_update input s init nodes power
  have body : Steps linked input k (relocateStatePC caller.size (Phase.initial s))
      {out with pc := returnPC} := by
    apply linked_return_of_run_multi (ret := fun _ => returnPC) run
    · intro i op fetched nh
      have other : i ≠ (phase : Phase L).haltPC := by
        intro equal
        rw [equal, (phase : Phase L).haltAt] at fetched
        exact nh (Option.some.inj fetched).symm
      unfold linked install
      rw [Array.getElem?_append_right (by rw [Array.size_set]; omega), Array.size_set,
        show caller.size + i - caller.size = i by omega,
        Array.getElem?_set_ne (by simpa only [Array.size_map] using (phase : Phase L).haltFits)
          (Ne.symm other), Array.getElem?_map, fetched, Option.map_some]
    · intro i hf
      rw [(phase : Phase L).uniqueHalt i hf]
      constructor
      · unfold linked install
        rw [Array.getElem?_append_right (by rw [Array.size_set]; omega), Array.size_set,
          show caller.size + (phase : Phase L).haltPC - caller.size = (phase : Phase L).haltPC by omega]
        exact Array.getElem?_set_self (by simpa only [Array.size_map] using (phase : Phase L).haltFits)
      · rw [size]
        omega
  have start : relocateStatePC caller.size (Phase.initial s) = {s with pc := caller.size} := by
    simp only [relocateStatePC, Phase.initial, Nat.add_zero]
  rw [start] at body
  exact ⟨_, k + 1, result, by omega, Steps.cons begin body, rfl, ptr, stack, frame, fit, sem, mem⟩

end PaperB.RamForestProgram.DomSkewStep
