module

public import PaperB.RamForestCutoffClimb
public import PaperB.RamSkewJumpAlign

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.PredecessorCut

open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram.DepthSeek
open PaperB.RamForestProgram.CutoffTest (candidate vertex commonDepth flag firstBase
  secondBase firstVertex Columns Ready)
open PaperB.RamForestProgram.Sweep (step_mov_at step_imm_at slBackFst slBackSnd
  relocatedSubroutine mapHaltToGoto linked_return_of_halt_map)
open PaperB.Machine (Word)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

abbrev output : Fin 15 := registers.ptr
abbrev savedCursor : Fin 15 := firstBase
abbrev savedVertex : Fin 15 := firstVertex

/-- Values the row places in the shared register bank and scratch arena
before running a single predecessor update. -/
structure Entry (base left right c z u : Nat) (F : JumpForest)
    (endpoints : Nat → Nat × Nat) (s : State L) : Prop where
  columns : Columns base left right F endpoints s.data
  lca : SkewJumpAlign.Ready base F c z s
  savedC : (reg s savedCursor).val = c
  savedU : (reg s savedVertex).val = u
  vertexFits : u + 1 < 2 ^ bits
  one : (reg s registers.one).val = 1
  slotLeft : (s.data[slBackFst]?).map Fin.val = some left
  slotRight : (s.data[slBackSnd]?).map Fin.val = some right

private abbrev depthOfCommon : List (Instr bits 15) :=
  recordField commonDepth toutBase candidate

private def prepareTail (width : 10 ≤ 2 ^ bits) : List (Instr bits 15) :=
  [.mov candidate savedCursor, .mov vertex savedVertex,
    .add firstVertex savedVertex registers.one,
    .imm flag ⟨slBackFst, Nat.lt_of_lt_of_le (show 8 < 10 by decide) width⟩, .loadData firstBase flag,
    .imm flag ⟨slBackSnd, Nat.lt_of_lt_of_le (show 9 < 10 by decide) width⟩, .loadData secondBase flag, .halt]

private def prepareCode (width : 10 ≤ 2 ^ bits) : Program L :=
  (depthOfCommon ++ prepareTail width).toArray

private def preparePhase (width : 10 ≤ 2 ^ bits) : Phase L :=
  Phase.ofLast (prepareCode width) 11 rfl rfl rfl

private def readPhase : Phase L :=
  Phase.ofLast (recordField output toutBase candidate ++ [Instr.halt]).toArray 4 rfl rfl rfl

/-- These live registers have the same meaning before LCA and after the
complete update. The predecessor vertex is additionally restored in r2. -/
abbrev liveRegisters : List (Fin 15) := [5, 7, 11, 12, 13]

/-- Read a scratch word with an immediate address and preserve the data arena. -/
theorem loadSlot (input : Input L) {code : Program L} {s : State L}
    {dst : Fin 15} {slot : Word bits} {v : Nat}
    (fetch : code[s.pc]? = some (.imm flag slot))
    (load : code[s.pc + 1]? = some (.loadData dst flag))
    (pcRoom : s.pc + 2 < code.size)
    (cell : (s.data[slot.val]?).map Fin.val = some v) :
    ∃ t, Steps code input 2 s t ∧ t.pc = s.pc + 2 ∧ (reg t dst).val = v ∧
      t.data = s.data ∧ (∀ r : Fin 15, r ≠ dst → r ≠ flag → reg t r = reg s r) := by
  obtain ⟨a, sa, ap, av, ar, am⟩ := step_imm_at (input := input) fetch (by omega)
  have af : code[a.pc]? = some (.loadData dst flag) := ap.symm ▸ load
  obtain ⟨w, before, wordVal⟩ := Sweep.word_mem_eq_of_map_val cell
  have found : a.data[(reg a flag).val]? = some w := by rw [am, av]; exact before
  obtain ⟨t, at', tp, tv, tr, tm⟩ := step_loadData_at (input := input) af found (by rw [ap]; exact pcRoom)
  exact ⟨t, .cons sa (.cons at' (.zero t)), tp.trans (congrArg (· + 1) ap),
    (congrArg Fin.val tv).trans wordVal, tm.trans am,
    fun r hd hf => (tr r hd).trans (ar r hf)⟩

private theorem prepareRun (input : Input L) (s : State L) (width : 10 ≤ 2 ^ bits)
    {base left right c u ancestor : Nat} {F : JumpForest}
    (records : Records base F s.data) (fit : ancestor < F.size)
    (ancestorVal : (reg s candidate).val = ancestor)
    (savedC : (reg s savedCursor).val = c) (savedU : (reg s savedVertex).val = u)
    (vertexFits : u + 1 < 2 ^ bits) (depthBase : (reg s toutBase).val = base + 1)
    (zero : (reg s registers.zero).val = 0) (one : (reg s registers.one).val = 1)
    (slotLeft : (s.data[slBackFst]?).map Fin.val = some left)
    (slotRight : (s.data[slBackSnd]?).map Fin.val = some right) :
    ∃ t, run (preparePhase width).code input 12 (Phase.initial s) = some ⟨t, 12⟩ ∧
      Ready base left right c u (F.depthOf ancestor) t ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ∈ liveRegisters → reg t r = reg s r) := by
  let prog : Program L := prepareCode width
  let start := Phase.initial s
  have maxAddr := records.fit
  rw [s.data_size] at maxAddr
  change base + 3 * F.size ≤ workCap at maxAddr
  have placed : Placed prog 0 (depthOfCommon (bits := bits)) :=
    @placed_link bits L [] depthOfCommon (prepareTail width)
  have depthFits : (reg start toutBase).val + 3 * (reg start candidate).val < workCap := by
    change (reg s toutBase).val + 3 * (reg s candidate).val < workCap
    rw [depthBase, ancestorVal]
    omega
  obtain ⟨a, sa, ap, am, read, ar⟩ := recordField_steps input placed rfl
    (show 4 < 12 by decide) (by decide) (by decide) depthFits
  have aDepth : (reg a commonDepth).val = F.depthOf ancestor := by
    change s.data[(reg s toutBase).val + 3 * (reg s candidate).val]? = some (reg a commonDepth) at read
    rw [depthBase, ancestorVal] at read
    have h := records.depth ancestor fit
    rw [read, Option.map_some] at h
    exact Option.some.inj h
  have aC := (congrArg Fin.val (ar savedCursor (by decide))).trans savedC
  have f₄ : prog[a.pc]? = some (.mov candidate savedCursor) := by rw [ap]; rfl
  obtain ⟨b, ab, bp, bv, br, bm⟩ := step_mov_at (input := input) f₄
    (by rw [ap]; exact (show 5 < 12 by decide))
  have bC := (congrArg Fin.val bv).trans aC
  have bU := (congrArg Fin.val ((br savedVertex (by decide)).trans (ar savedVertex (by decide)))).trans savedU
  have f₅ : prog[b.pc]? = some (.mov vertex savedVertex) := by rw [bp, ap]; rfl
  obtain ⟨d, bd, dp, dv, dr, dm⟩ := step_mov_at (input := input) f₅
    (by rw [bp, ap]; exact (show 6 < 12 by decide))
  have dU := (congrArg Fin.val dv).trans bU
  have dSaved := (congrArg Fin.val (dr savedVertex (by decide))).trans bU
  have dOne := (congrArg Fin.val ((dr registers.one (by decide)).trans
    ((br registers.one (by decide)).trans (ar registers.one (by decide))))).trans one
  have f₆ : prog[d.pc]? = some (.add firstVertex savedVertex registers.one) := by
    rw [dp, bp, ap]
    rfl
  obtain ⟨e, de, ep, ev, er, em⟩ := step_add_at (input := input) f₆
    (by rw [dp, bp, ap]; exact (show 7 < 12 by decide))
  have eShift : (reg e firstVertex).val = u + 1 := by
    rw [ev, PaperB.WordOps.add_no_wrap _ _ (by rw [dSaved, dOne]; exact vertexFits), dSaved, dOne]
  have f₇ : prog[e.pc]? = some (.imm flag ⟨slBackFst, Nat.lt_of_lt_of_le (show 8 < 10 by decide) width⟩) := by
    rw [ep, dp, bp, ap]
    rfl
  have f₈ : prog[e.pc + 1]? = some (.loadData firstBase flag) := by rw [ep, dp, bp, ap]; rfl
  have eData := em.trans (dm.trans (bm.trans am))
  obtain ⟨f, ef, fp, fv, fm, fr⟩ := loadSlot input f₇ f₈
    (by rw [ep, dp, bp, ap]; exact (show 9 < 12 by decide)) (eData.symm ▸ slotLeft)
  have f₉ : prog[f.pc]? = some (.imm flag ⟨slBackSnd, Nat.lt_of_lt_of_le (show 9 < 10 by decide) width⟩) := by
    rw [fp, ep, dp, bp, ap]
    rfl
  have f₁₀ : prog[f.pc + 1]? = some (.loadData secondBase flag) := by rw [fp, ep, dp, bp, ap]; rfl
  obtain ⟨t, ft, tp, tv, tm, tr⟩ := loadSlot input f₉ f₁₀
    (by rw [fp, ep, dp, bp, ap]; exact (show 11 < 12 by decide))
    ((fm.trans eData).symm ▸ slotRight)
  have halt : step prog input t = some (.halted t) := by
    apply step_halt_at
    rw [tp, fp, ep, dp, bp, ap]
    rfl
  have prelude : Steps prog input 7 start e := sa.append (.cons ab (.cons bd (.cons de (.zero e))))
  have exec : run prog input 12 start = some ⟨t, 12⟩ :=
    (prelude.append (ef.append ft)).halts halt
  have toE (r : Fin 15) (l : r ≠ firstBase) (rr : r ≠ secondBase) (work : r ≠ flag) :
      reg t r = reg e r := (tr r rr work).trans (fr r l work)
  have untouched (r : Fin 15) (l : r ≠ firstBase) (rr : r ≠ secondBase) (work : r ≠ flag)
      (shift : r ≠ firstVertex) (vr : r ≠ vertex) (cr : r ≠ candidate) (dr' : r ≠ commonDepth) :
      reg t r = reg s r := (toE r l rr work).trans
        ((er r shift).trans ((dr r vr).trans ((br r cr).trans (ar r dr'))))
  have frame (r : Fin 15) (live : r ∈ liveRegisters) : reg t r = reg s r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at live
    rcases live with rfl | rfl | rfl | rfl | rfl <;>
      exact untouched _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, exec, ⟨?_, ?_, ?_, ?_, ?_, ?_, tv, ?_, ?_⟩, tm.trans (fm.trans eData), frame⟩
  · exact (congrArg Fin.val ((toE candidate (by decide) (by decide) (by decide)).trans
      ((er candidate (show candidate ≠ firstVertex by decide)).trans (dr candidate (by decide))))).trans bC
  · exact (congrArg Fin.val ((toE vertex (by decide) (by decide) (by decide)).trans
      (er vertex (show vertex ≠ firstVertex by decide)))).trans dU
  · exact (congrArg Fin.val (toE firstVertex (by decide) (by decide) (by decide))).trans eShift
  · exact (congrArg Fin.val ((toE commonDepth (by decide) (by decide) (by decide)).trans
      ((er commonDepth (show commonDepth ≠ firstVertex by decide)).trans ((dr commonDepth (by decide)).trans
        (br commonDepth (by decide)))))).trans aDepth
  · exact (congrArg Fin.val (frame toutBase (by decide))).trans depthBase
  · exact (congrArg Fin.val (tr firstBase (by decide) (by decide))).trans fv
  · exact (congrArg Fin.val (frame registers.zero (by decide))).trans zero
  · exact (congrArg Fin.val (frame registers.one (by decide))).trans one

private theorem readRun (input : Input L) (s : State L) {F : JumpForest} {base node : Nat}
    (records : Records base F s.data) (fit : node < F.size) (val : (reg s candidate).val = node)
    (depthBase : (reg s toutBase).val = base + 1) :
    ∃ t, run readPhase.code input 5 (Phase.initial s) = some ⟨t, 5⟩ ∧
      (reg t output).val = F.depthOf node ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ output → reg t r = reg s r) := by
  let prog : Program L := readPhase.code
  let start := Phase.initial s
  have maxAddr := records.fit
  rw [s.data_size] at maxAddr
  change base + 3 * F.size ≤ workCap at maxAddr
  have placed : Placed prog 0 (recordField output toutBase candidate) :=
    @placed_link bits L [] _ [.halt]
  obtain ⟨t, st, pc, mem, read, frame⟩ := recordField_steps input (s := start) placed rfl
    (show 4 < 5 by decide) (by decide) (by decide) (by
      change (reg s toutBase).val + 3 * (reg s candidate).val < workCap
      rw [depthBase, val]
      omega)
  have halt : step prog input t = some (.halted t) := by apply step_halt_at; rw [pc]; rfl
  change s.data[(reg s toutBase).val + 3 * (reg s candidate).val]? = some (reg t output) at read
  rw [depthBase, val] at read
  have h := records.depth node fit
  rw [read, Option.map_some] at h
  exact ⟨t, st.halts halt, Option.some.inj h, mem, frame⟩

/-- One complete predecessor cutoff. This links the packed LCA, the
cutoff climb, and the read of the returned node's depth. -/
def phase (width : 10 ≤ 2 ^ bits) : Phase L :=
  SkewJumpAlign.lcaPhase.link ((preparePhase width).link (CutoffClimb.phase.link readPhase))

private theorem sameReg {s t : State L} (h : t.regs = s.regs) (r : Fin 15) :
    reg t r = reg s r := by
  unfold reg readReg
  simp only [h]

theorem run_predecessorCut (input : Input L) (s : State L) (width : 10 ≤ 2 ^ bits)
    {F : JumpForest} {base left right c z u cut n logBound : Nat}
    {endpoints : Nat → Nat × Nat} (entry : Entry base left right c z u F endpoints s)
    (fits : cut ≤ F.depthOf c)
    (prefixCoverage : ∀ a, IsAncestor F a c →
      ((IsAncestor F a z ∨ (endpoints a).1 = u + 1 ∨ (endpoints a).2 = u) ↔ F.depthOf a ≤ cut))
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t trace work, work ≤ 336 * logBound + 146 ∧
      run (phase width).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t output).val = cut ∧ (reg t vertex).val = u ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ∈ liveRegisters → reg t r = reg s r) ∧
      SuccessfulTrace (phase width).code input (Phase.initial s) trace ⟨t, work⟩ ∧
      tracePeakWords input trace = inputCap + workCap + 15 := by
  let ancestor := (JumpForestCommonAncestor.query F c z).1
  let bound := F.depthOf ancestor
  have valid := entry.columns.records.valid
  have ancestorFits := (JumpForestCommonAncestor.query_exact valid entry.lca.leftFit entry.lca.rightFit).1
  obtain ⟨a, _, kLca, timeLca, runLca, aResult, am, _, _⟩ :=
    SkewJumpAlign.run_lca input s entry.lca nodes power
  have keepLca := SkewJumpAlign.lca_register_frame input runLca
  have aC := (congrArg Fin.val (keepLca savedCursor (by decide))).trans entry.savedC
  have aU := (congrArg Fin.val (keepLca savedVertex (by decide))).trans entry.savedU
  obtain ⟨b, runB, bReady, bm, bKeep⟩ :=
    prepareRun input a width (am.symm ▸ entry.columns.records) ancestorFits aResult aC aU
      entry.vertexFits ((congrArg Fin.val (keepLca toutBase (by decide))).trans entry.lca.depthBase)
      ((congrArg Fin.val (keepLca registers.zero (by decide))).trans entry.lca.zero)
      ((congrArg Fin.val (keepLca registers.one (by decide))).trans entry.one)
      (am.symm ▸ entry.slotLeft) (am.symm ▸ entry.slotRight)
  have bMem := bm.trans am
  have abKeep (r : Fin 15) (live : r ∈ liveRegisters) : reg b r = reg s r := by
    have subset : ∀ r ∈ liveRegisters, r ∈ ([5, 7, 9, 11, 12, 13, 14] : List (Fin 15)) := by decide
    exact (bKeep r live).trans (keepLca r (subset r live))
  have represents : OnlineForestCutoff.Represents F (CutoffClimb.cover F endpoints u bound) c cut :=
    CutoffClimb.cover_of_common valid entry.lca.leftFit entry.lca.rightFit endpoints prefixCoverage
  obtain ⟨d, _, kSeek, timeSeek, runSeek, dNode, dm, _, _, dFrame⟩ :=
    CutoffClimb.run_seek input b (bMem.symm ▸ entry.columns) entry.lca.leftFit bReady
      ((congrArg Fin.val (abKeep tinBase (by decide))).trans entry.lca.parentBase)
      ((congrArg Fin.val (abKeep offsetBase (by decide))).trans entry.lca.jumpBase) represents nodes power
  have dMem := dm.trans bMem
  obtain ⟨nodeFits, _, nodeDepth⟩ := valid.ancestorAtDepth_spec entry.lca.leftFit fits
  obtain ⟨last, runEnd, answer, endMem, endFrame⟩ :=
    readRun input d (dMem.symm ▸ entry.columns.records) nodeFits dNode
      ((congrArg Fin.val (dFrame toutBase (by decide))).trans bReady.depthBaseVal)
  let lastTwo : Phase L := CutoffClimb.phase.link readPhase
  let lastThree : Phase L := (preparePhase width).link lastTwo
  obtain ⟨two, _, twoRegs, twoMem, runTwo, _, _⟩ :=
    run_linked_pair CutoffClimb.phase readPhase.code (show 0 < 5 by decide) runSeek runEnd
  obtain ⟨three, _, threeRegs, threeMem, runThree, _, _⟩ :=
    run_linked_pair (preparePhase width) lastTwo.code
      (Nat.zero_lt_of_lt lastTwo.haltFits) runB runTwo
  obtain ⟨t, trace, tRegs, tMem, exec, replay, peak⟩ :=
    run_linked_pair SkewJumpAlign.lcaPhase lastThree.code
      (Nat.zero_lt_of_lt lastThree.haltFits) runLca runThree
  have finalRegs (r : Fin 15) : reg t r = reg last r :=
    sameReg (tRegs.trans (threeRegs.trans twoRegs)) r
  have finalMem : t.data = s.data := tMem.trans (threeMem.trans (twoMem.trans (endMem.trans dMem)))
  have predecessor : (reg t vertex).val = u :=
    (congrArg Fin.val ((finalRegs vertex).trans ((endFrame vertex (by decide)).trans
      (dFrame vertex (by decide))))).trans bReady.vertexVal
  have frame (r : Fin 15) (live : r ∈ liveRegisters) : reg t r = reg s r := by
    have subset : ∀ r ∈ liveRegisters, r ∈ CutoffClimb.liveRegisters ∧ r ≠ output := by decide
    exact (finalRegs r).trans (((endFrame r (subset r live).2).trans
      (dFrame r (subset r live).1)).trans (abKeep r live))
  exact ⟨t, trace, kLca + (12 + (kSeek + 5)), by omega, exec,
    (congrArg Fin.val (finalRegs output)).trans (answer.trans nodeDepth), predecessor,
    finalMem, frame, replay, peak⟩

/-- The predecessor kernel is executable as part of the outer row loop.
The outer loop supplies the input registers and the continuation address. -/
theorem run_linked_predecessorCut (input : Input L) {caller : Program L} {start ret : Nat}
    (width : 10 ≤ 2 ^ bits) {s : State L} (pc : s.pc = start) (retFits : ret < caller.size)
    (placed : Placed caller start (relocatedSubroutine (phase (hi := hi) (hw := hw) width).code start ret))
    {F : JumpForest} {base left right c z u cut n logBound : Nat}
    {endpoints : Nat → Nat × Nat} (entry : Entry base left right c z u F endpoints s)
    (fits : cut ≤ F.depthOf c)
    (prefixCoverage : ∀ a, IsAncestor F a c →
      ((IsAncestor F a z ∨ (endpoints a).1 = u + 1 ∨ (endpoints a).2 = u) ↔ F.depthOf a ≤ cut))
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t work, work ≤ 336 * logBound + 146 ∧ Steps caller input work s t ∧ t.pc = ret ∧
      (reg t output).val = cut ∧ (reg t vertex).val = u ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ∈ liveRegisters → reg t r = reg s r) := by
  obtain ⟨t, _, work, time, exec, answer, pred, mem, frame, _, _⟩ :=
    run_predecessorCut input s width entry fits prefixCoverage nodes power
  let localCode := (phase (hi := hi) (hw := hw) width).code
  have fetch (i : Nat) (op : Instr bits 15) (fromLocal : localCode[i]? = some op) :
      caller[start + i]? = some (mapHaltToGoto start ret op) := by
    apply placed i
    unfold relocatedSubroutine
    rw [List.getElem?_map, Array.getElem?_toList, fromLocal]
    rfl
  have link := linked_return_of_halt_map exec fetch retFits
  have begin : relocateStatePC start (Phase.initial s) = s := by
    simp only [relocateStatePC, Phase.initial, Nat.add_zero]
    exact congrArg (fun pc => {s with pc := pc}) pc.symm
  rw [begin] at link
  exact ⟨{t with pc := ret}, work, time, link, rfl, answer, pred, mem, frame⟩

end PaperB.RamForestProgram.PredecessorCut
