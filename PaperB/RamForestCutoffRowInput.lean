module

public import PaperB.RamForestPredecessorCut

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.CutoffRowInput

open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram.RawBuild
open PaperB.LabelledQuotient
open PaperB.ForestDictionary (Rows)
open PaperB.ForestHead (Vertex)
open PaperB.RetainedProperLoss (encodeBackPair)
open PaperB.RamForestProgram.DepthSeek
open PaperB.RamForestProgram.CutoffTest (candidate vertex commonDepth flag value Columns)
open PaperB.RamForestProgram.PredecessorCut (Entry savedCursor savedVertex loadSlot)
open PaperB.RamForestProgram.Sweep (slPredBuf slLabels slMNode slJumpBase slBackFst slBackSnd
  step_mov_at step_add15_at SweepInv word_mem_eq_of_map_val relocatedSubroutine
  relocatedSubroutine_nonHalt placed_append_left placed_append_right)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

abbrev rowIndex : Fin 15 := value

/-- A scratch read that works in the already allocated sweep arena. -/
def slot (width : 30 ≤ 2 ^ bits) (dst : Fin 15) (i : Nat) (fit : i < 30) :
    List (Instr bits 15) :=
  [.imm flag ⟨i, Nat.lt_of_lt_of_le fit width⟩, .loadData dst flag]

/-- Read the next listed predecessor and its label, then prepare the
registers of the shared LCA from the existing scratch banks. -/
def code (width : 30 ≤ 2 ^ bits) : List (Instr bits 15) :=
  slot width commonDepth slPredBuf (by decide) ++ indexedDataRead savedVertex commonDepth rowIndex ++
  slot width commonDepth slLabels (by decide) ++ indexedDataRead vertex commonDepth savedVertex ++
  slot width savedCursor slMNode (by decide) ++ [.mov candidate savedCursor] ++
  slot width tinBase slJumpBase (by decide) ++
  [.add toutBase tinBase registers.one, .add offsetBase toutBase registers.one]

theorem code_length (width : 30 ≤ 2 ^ bits) : (code width).length = 15 := rfl

theorem code_nonHalt (width : 30 ≤ 2 ^ bits) :
    (code width).all (@nonHalt bits L) = true := rfl

/-- The reads made by one iteration. Addresses and endpoint records are
the same as those used by the verified midpoint sweep. -/
structure Cells (j predBase labelBase base left right c z u : Nat) (F : JumpForest)
    (endpoints : Nat → Nat × Nat) (s : State L) : Prop where
  columns : Columns base left right F endpoints s.data
  candidateFits : c < F.size
  labelFits : z < F.size
  vertexFits : u + 1 < 2 ^ bits
  predBank : (s.data[slPredBuf]?).map Fin.val = some predBase
  labelBank : (s.data[slLabels]?).map Fin.val = some labelBase
  candidateCell : (s.data[slMNode]?).map Fin.val = some c
  jumpBank : (s.data[slJumpBase]?).map Fin.val = some base
  leftBank : (s.data[slBackFst]?).map Fin.val = some left
  rightBank : (s.data[slBackSnd]?).map Fin.val = some right
  predecessorCell : (s.data[predBase + j]?).map Fin.val = some u
  labelCell : (s.data[labelBase + u]?).map Fin.val = some z

private theorem addrFits {s : State L} {a v : Nat}
    (cell : (s.data[a]?).map Fin.val = some v) : a < workCap := by
  by_cases h : a < workCap
  · exact h
  · have out : s.data.size ≤ a := by
      rw [s.data_size]
      exact Nat.le_of_not_gt h
    rw [Array.getElem?_eq_none out] at cell
    cases cell

theorem readSlot (input : Input L) {prog : Program L} {s : State L}
    (width : 30 ≤ 2 ^ bits) {pc i n : Nat} {dst : Fin 15} (fit : i < 30)
    (p : Placed prog pc (slot width dst i fit)) (atPC : s.pc = pc)
    (room : pc + 2 < prog.size) (cell : (s.data[i]?).map Fin.val = some n) :
    ∃ t, Steps prog input 2 s t ∧ t.pc = pc + 2 ∧ (reg t dst).val = n ∧
      t.data = s.data ∧ (∀ r, r ≠ dst → r ≠ flag → reg t r = reg s r) := by
  have f₀ : prog[s.pc]? = some (.imm flag ⟨i, Nat.lt_of_lt_of_le fit width⟩) := by
    rw [atPC, ← Nat.add_zero pc]
    exact p 0 _ rfl
  have f₁ : prog[s.pc + 1]? = some (.loadData dst flag) := by
    rw [atPC]
    exact p 1 _ rfl
  obtain ⟨t, exec, tp, tv, tm, frame⟩ :=
    loadSlot input f₀ f₁ (by rwa [atPC]) cell
  exact ⟨t, exec, tp.trans (congrArg (· + 2) atPC), tv, tm, frame⟩

private theorem readIndex (input : Input L) {prog : Program L} {s : State L}
    {pc n : Nat} {dst base idx : Fin 15}
    (p : Placed prog pc (indexedDataRead dst base idx)) (atPC : s.pc = pc)
    (room : pc + 2 < prog.size)
    (cell : (s.data[(reg s base).val + (reg s idx).val]?).map Fin.val = some n) :
    ∃ t, Steps prog input 2 s t ∧ t.pc = pc + 2 ∧ (reg t dst).val = n ∧
      t.data = s.data ∧ (∀ r, r ≠ dst → reg t r = reg s r) := by
  obtain ⟨t, exec, tp, load, frame, tm⟩ :=
    indexedDataRead_steps (input := input) p atPC room (addrFits cell)
  rw [← load, Option.map_some] at cell
  exact ⟨t, exec, tp, Option.some.inj cell, tm, frame⟩

/-- Exactly 15 instructions from the row cursor to the verified cutoff
kernel entry. No predecessor or label array is copied. -/
theorem steps (input : Input L) {prog : Program L} {s : State L}
    (width : 30 ≤ 2 ^ bits) {pc j predBase labelBase base left right c z u : Nat}
    {F : JumpForest} {endpoints : Nat → Nat × Nat}
    (placed : Placed prog pc (code width)) (atPC : s.pc = pc)
    (room : pc + 15 < prog.size)
    (cells : Cells j predBase labelBase base left right c z u F endpoints s)
    (jVal : (reg s rowIndex).val = j)
    (zero : (reg s registers.zero).val = 0)
    (one : (reg s registers.one).val = 1) :
    ∃ t, Steps prog input 15 s t ∧ t.pc = pc + 15 ∧ t.data = s.data ∧
      Entry base left right c z u F endpoints t := by
  have fetch (i : Nat) (op : Instr bits 15) (h : (code width)[i]? = some op) :=
    placed i op h
  have atSlot (i off : Nat) (r : Fin 15) (fit : i < 30)
      (f₀ : (code width)[off]? = (slot width r i fit)[0]?)
      (f₁ : (code width)[off + 1]? = (slot width r i fit)[1]?) :
      Placed prog (pc + off) (slot width r i fit) := by
    intro p op hp
    rcases p with _ | _ | p
    · exact fetch off op (f₀.trans hp)
    · rw [Nat.add_assoc]
      exact fetch (off + 1) op (f₁.trans hp)
    · simp [slot] at hp
  have atIndex (off : Nat) (d b i : Fin 15)
      (f₀ : (code width)[off]? = (indexedDataRead d b i)[0]?)
      (f₁ : (code width)[off + 1]? = (indexedDataRead d b i)[1]?) :
      Placed prog (pc + off) (indexedDataRead d b i) := by
    intro p op hp
    rcases p with _ | _ | p
    · exact fetch off op (f₀.trans hp)
    · rw [Nat.add_assoc]
      exact fetch (off + 1) op (f₁.trans hp)
    · simp [indexedDataRead] at hp
  obtain ⟨a, sa, ap, av, am, ar⟩ := readSlot input width (by decide)
    (atSlot slPredBuf 0 commonDepth (by decide) rfl rfl)
    (by simpa only [Nat.add_zero] using atPC) (by omega) cells.predBank
  have ja := (congrArg Fin.val (ar rowIndex (by decide) (by decide))).trans jVal
  obtain ⟨b, ab, bp, bv, bm, br⟩ := readIndex input (atIndex 2 savedVertex commonDepth rowIndex rfl rfl)
    (by simpa only [Nat.add_zero] using ap) (by omega) (by rw [av, ja, am]; exact cells.predecessorCell)
  obtain ⟨d, bd, dp, dv, dm, dr⟩ := readSlot input width (by decide)
    (atSlot slLabels 4 commonDepth (by decide) rfl rfl) (by omega) (by omega)
    (show (b.data[slLabels]?).map Fin.val = some labelBase by rw [bm, am]; exact cells.labelBank)
  have du := (congrArg Fin.val (dr savedVertex (by decide) (by decide))).trans bv
  obtain ⟨e, de, ep, ev, em, er⟩ := readIndex input (atIndex 6 vertex commonDepth savedVertex rfl rfl)
    (by omega) (by omega)
    (show (d.data[(reg d commonDepth).val + (reg d savedVertex).val]?).map Fin.val = some z by
      rw [dv, du, dm, bm, am]; exact cells.labelCell)
  obtain ⟨f, ef, fp, fv, fm, fr⟩ := readSlot input width (by decide)
    (atSlot slMNode 8 savedCursor (by decide) rfl rfl) (by omega) (by omega)
    (show (e.data[slMNode]?).map Fin.val = some c by rw [em, dm, bm, am]; exact cells.candidateCell)
  have fpc : f.pc = pc + 10 := by omega
  obtain ⟨g, fg, gp, gv, gr, gm⟩ :=
    step_mov_at (input := input) (fpc.symm ▸ fetch 10 (.mov candidate savedCursor) rfl) (by omega)
  obtain ⟨h, gh, hp, hv, hm, hr⟩ := readSlot input width (by decide)
    (atSlot slJumpBase 11 tinBase (by decide) rfl rfl) (by omega) (by omega)
    (show (g.data[slJumpBase]?).map Fin.val = some base by
      rw [gm, fm, em, dm, bm, am]; exact cells.jumpBank)
  have fits : base + 2 < 2 ^ bits := by
    have bank := cells.columns.records.fit
    rw [s.data_size] at bank
    change base + 3 * F.size ≤ workCap at bank
    have := cells.candidateFits
    omega
  have prefixFrame (r : Fin 15) (notTin : r ≠ tinBase) (notFlag : r ≠ flag)
      (notC : r ≠ candidate) (notSave : r ≠ savedCursor) (notV : r ≠ vertex)
      (notD : r ≠ commonDepth) (notU : r ≠ savedVertex) : reg h r = reg s r :=
    (hr r notTin notFlag).trans ((gr r notC).trans ((fr r notSave notFlag).trans
      ((er r notV).trans ((dr r notD notFlag).trans ((br r notU).trans (ar r notD notFlag))))))
  have hOne := (congrArg Fin.val (prefixFrame registers.one (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))).trans one
  have hpc : h.pc = pc + 13 := by omega
  obtain ⟨i, hi', ip, iv, ir, im⟩ := step_add15_at (input := input)
    (hpc.symm ▸ fetch 13 (.add toutBase tinBase registers.one) rfl) (by omega)
  have iDepth : (reg i toutBase).val = base + 1 := by
    rw [iv, PaperB.WordOps.add_no_wrap _ _ (by rw [hv, hOne]; omega), hv, hOne]
  have iOne := (congrArg Fin.val (ir registers.one (by decide))).trans hOne
  have ipc : i.pc = pc + 14 := by omega
  obtain ⟨t, it, tp, tv, tr, tm⟩ := step_add15_at (input := input)
    (ipc.symm ▸ fetch 14 (.add offsetBase toutBase registers.one) rfl) (by omega)
  have tJump : (reg t offsetBase).val = base + 2 := by
    rw [tv, PaperB.WordOps.add_no_wrap _ _ (by rw [iDepth, iOne]; exact fits), iDepth, iOne]
  have same (r : Fin 15) (a : r ≠ offsetBase) (b : r ≠ toutBase) (c' : r ≠ tinBase)
      (d' : r ≠ flag) : reg t r = reg g r := (tr r a).trans ((ir r b).trans (hr r c' d'))
  have mem := tm.trans (im.trans (hm.trans (gm.trans (fm.trans (em.trans (dm.trans (bm.trans am)))))))
  have leftVal := (congrArg Fin.val (same candidate (by decide) (by decide) (by decide) (by decide))).trans
    ((congrArg Fin.val gv).trans fv)
  have rightVal := (congrArg Fin.val ((same vertex (by decide) (by decide) (by decide) (by decide)).trans
    ((gr vertex (by decide)).trans (fr vertex (by decide) (by decide))))).trans ev
  have savedC := (congrArg Fin.val ((same savedCursor (by decide) (by decide) (by decide) (by decide)).trans
    (gr savedCursor (by decide)))).trans fv
  have savedU := (congrArg Fin.val ((same savedVertex (by decide) (by decide) (by decide) (by decide)).trans
    ((gr savedVertex (by decide)).trans ((fr savedVertex (by decide) (by decide)).trans
      (er savedVertex (by decide)))))).trans du
  have parent := (congrArg Fin.val ((tr tinBase (by decide)).trans (ir tinBase (by decide)))).trans hv
  have depth := (congrArg Fin.val (tr toutBase (by decide))).trans iDepth
  have zero' := (congrArg Fin.val ((tr registers.zero (by decide)).trans
    ((ir registers.zero (by decide)).trans (prefixFrame registers.zero (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))))).trans zero
  have one' := (congrArg Fin.val (tr registers.one (by decide))).trans iOne
  have part := sa.append (ab.append (bd.append (de.append ef)))
  have last := Steps.cons hi' (Steps.cons it (.zero t))
  have run := part.append (Steps.cons fg (gh.append last))
  exact ⟨t, run, by omega, mem, ⟨mem.symm ▸ cells.columns,
    ⟨mem.symm ▸ cells.columns.records, cells.candidateFits, cells.labelFits,
      leftVal, rightVal, parent, depth, tJump, zero'⟩,
    savedC, savedU, cells.vertexFits, one', mem.symm ▸ cells.leftBank, mem.symm ▸ cells.rightBank⟩⟩

/-- Specialize the row input to the banks of the running quotient sweep. -/
theorem Cells.ofSweepInv {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {rows dictRows : Rows H} {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
    {F : JumpForest} {sRef : _root_.EX24.State H} {idx : Nat} {s : State L}
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large) F sRef idx s)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    {j : Nat} {m u : Vertex H}
    (mCell : (s.data[slMNode]?).map Fin.val = some (sRef.labelAt m.val))
    (uCell : (s.data[predBufBase H.vertexCount H.arcCount + j]?).map Fin.val = some u.val) :
    Cells j (predBufBase H.vertexCount H.arcCount) (labelsBase H.vertexCount H.arcCount)
      (jumpBase H.vertexCount H.arcCount) (backFstBase H.vertexCount H.arcCount)
      (backSndBase H.vertexCount H.arcCount) (sRef.labelAt m.val) (sRef.labelAt u.val) u.val F
      (fun a => encodeBackPair (sRef.tables.back[a]?.join)) s := by
  obtain ⟨nWord, _, nVal⟩ := word_mem_eq_of_map_val inv.slNVal
  have uFits : u.val + 1 < 2 ^ bits := by
    have := u.isLt
    have := nWord.isLt
    omega
  exact ⟨Columns.ofSweepInv inv capacity, inv.grounded.size_eq ▸ inv.labelsLt m,
    inv.grounded.size_eq ▸ inv.labelsLt u, uFits, inv.slPredBufVal, inv.slLabelsVal,
    mCell, inv.slJumpVal, inv.slBackFstVal, inv.slBackSndVal, uCell, inv.labelsMem u⟩

def cutoffCode (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits)
    (width : 30 ≤ 2 ^ bits) (pc ret : Nat) : List (Instr bits 15) :=
  code width ++ relocatedSubroutine
    (PredecessorCut.phase (hi := hi) (hw := hw) (Nat.le_trans (by decide : 10 ≤ 30) width)).code
    (pc + 15) ret

theorem cutoffCode_nonHalt (width : 30 ≤ 2 ^ bits) (pc ret : Nat) :
    (cutoffCode hi hw width pc ret).all (@nonHalt bits L) = true := by
  rw [cutoffCode, List.all_append, code_nonHalt, relocatedSubroutine_nonHalt]
  rfl

/-- Read the row entry and run the linked cutoff as one charged instruction
block. It returns the cutoff depth and leaves every data word in place. -/
theorem run_cutoff (input : Input L) {prog : Program L} {s : State L}
    (width : 30 ≤ 2 ^ bits) {pc ret j predBase labelBase base left right c z u : Nat}
    {F : JumpForest} {endpoints : Nat → Nat × Nat}
    (placed : Placed prog pc (cutoffCode hi hw width pc ret))
    (atPC : s.pc = pc) (room : pc + 15 < prog.size) (retFits : ret < prog.size)
    (cells : Cells j predBase labelBase base left right c z u F endpoints s)
    (jVal : (reg s rowIndex).val = j)
    (zero : (reg s registers.zero).val = 0)
    (one : (reg s registers.one).val = 1)
    {cut n logBound : Nat} (cutFits : cut ≤ F.depthOf c)
    (prefixCoverage : ∀ a, IsAncestor F a c →
      ((IsAncestor F a z ∨ (endpoints a).1 = u + 1 ∨ (endpoints a).2 = u) ↔ F.depthOf a ≤ cut))
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ logBound) :
    ∃ t work, work ≤ 336 * logBound + 161 ∧ Steps prog input work s t ∧ t.pc = ret ∧
      (reg t PredecessorCut.output).val = cut ∧
      (reg t vertex).val = u ∧ t.data = s.data ∧
      (reg t registers.zero).val = 0 ∧ (reg t registers.one).val = 1 := by
  obtain ⟨a, prelude, ap, am, entry⟩ :=
    steps input width (placed_append_left placed) atPC room cells jVal zero one
  have placedCut := placed_append_right placed
  rw [code_length] at placedCut
  obtain ⟨t, work, hk, run, tp, answer, raw, tm, frame⟩ :=
    PredecessorCut.run_linked_predecessorCut input (Nat.le_trans (by decide : 10 ≤ 30) width)
      ap retFits placedCut entry cutFits prefixCoverage nodes power
  exact ⟨t, 15 + work, by omega, prelude.append run, tp, answer, raw, tm.trans am,
    (congrArg Fin.val (frame registers.zero (by decide))).trans entry.lca.zero,
    (congrArg Fin.val (frame registers.one (by decide))).trans entry.one⟩

end PaperB.RamForestProgram.CutoffRowInput
