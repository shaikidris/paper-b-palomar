module

public import PaperB.RamDepthSeekFrame
public import PaperB.RamForestSweepBase
public import PaperB.OnlineForestCutoff

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.CutoffTest

open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram.DepthSeek
open PaperB.RamForestProgram.Sweep (step_branchLt_true step_branchLt_false
  relocatedSubroutine mapHaltToGoto linked_return_of_halt_map SweepInv)
open PaperB.RamForestProgram.RawBuild
open PaperB.LabelledQuotient
open PaperB.ForestDictionary (Rows)
open PaperB.ForestHead (Vertex)
open PaperB.RetainedProperLoss (encodeBackPair)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

abbrev candidate : Fin 15 := 1
abbrev vertex : Fin 15 := 2
abbrev commonDepth : Fin 15 := 3
abbrev value : Fin 15 := 4
abbrev flag : Fin 15 := 6
abbrev firstBase : Fin 15 := 9
abbrev secondBase : Fin 15 := 10
abbrev firstVertex : Fin 15 := 14

private abbrev depthRead : List (Instr bits 15) := recordField value toutBase candidate
private abbrev lowBranch : List (Instr bits 15) :=
  [.add flag registers.zero registers.zero, .branchLt commonDepth value 6 14]
private abbrev firstRead : List (Instr bits 15) := indexedDataRead value firstBase candidate
private abbrev firstBranch : List (Instr bits 15) :=
  [.branchLt value firstVertex 10 9, .branchLt firstVertex value 10 14]
private abbrev secondRead : List (Instr bits 15) := indexedDataRead value secondBase candidate
private abbrev secondBranch : List (Instr bits 15) :=
  [.branchLt value vertex 15 13, .branchLt vertex value 15 14,
    .add flag registers.one registers.zero, .halt]

/-- The first endpoint column uses the existing successor encoding.
The second uses the unshifted vertex. Only nodes strictly below the
common ancestor need their endpoints read. -/
def code : Program L :=
  (depthRead ++ lowBranch ++ firstRead ++ firstBranch ++ secondRead ++ secondBranch).toArray

def phase : Phase L := Phase.ofLast code 15 rfl rfl rfl

structure Columns (base left right : Nat) (F : JumpForest)
    (endpoints : Nat → Nat × Nat) (data : Array (PaperB.Machine.Word bits)) : Prop where
  records : Records base F data
  leftFit : left + F.size ≤ data.size
  rightFit : right + F.size ≤ data.size
  first : ∀ a < F.size, (data[left + a]?).map Fin.val = some (endpoints a).1
  second : ∀ a < F.size, (data[right + a]?).map Fin.val = some (endpoints a).2

structure Ready (base left right node u bound : Nat) (s : State L) : Prop where
  nodeVal : (reg s candidate).val = node
  vertexVal : (reg s vertex).val = u
  firstVertexVal : (reg s firstVertex).val = u + 1
  depthVal : (reg s commonDepth).val = bound
  depthBaseVal : (reg s toutBase).val = base + 1
  firstBaseVal : (reg s firstBase).val = left
  secondBaseVal : (reg s secondBase).val = right
  zero : (reg s registers.zero).val = 0
  one : (reg s registers.one).val = 1

/-- Constant-cost equality test by comparing in both directions.
Both exits retain every register. -/
private theorem endpointBranch (input : Input L) {code : Program L} {s : State L}
    {x y : Fin 15} {check hit miss : Nat}
    (first : code[s.pc]? = some (.branchLt x y miss check))
    (second : code[check]? = some (.branchLt y x miss hit))
    (checkFits : check < code.size) (hitFits : hit < code.size) (missFits : miss < code.size) :
    ∃ t k, k ≤ 2 ∧ Steps code input k s t ∧
      t.pc = (if (reg s x).val = (reg s y).val then hit else miss) ∧
      (∀ r : Fin 15, reg t r = reg s r) ∧ t.data = s.data := by
  by_cases lt : (reg s x).val < (reg s y).val
  · obtain ⟨t, st, pc, frame, mem⟩ := step_branchLt_true (input := input) first lt missFits
    exact ⟨t, 1, by decide, .cons st (.zero t),
      pc.trans (ite_eq_right (Nat.ne_of_lt lt)).symm, frame, mem⟩
  · obtain ⟨a, sa, pc, ar, am⟩ :=
      step_branchLt_false (input := input) first (Nat.le_of_not_gt lt) checkFits
    have next : code[a.pc]? = some (.branchLt y x miss hit) := pc.symm ▸ second
    by_cases gt : (reg s y).val < (reg s x).val
    · have cmp : (reg a y).val < (reg a x).val := by rw [ar, ar]; exact gt
      obtain ⟨t, at', tp, tr, tm⟩ := step_branchLt_true (input := input) next cmp missFits
      exact ⟨t, 2, Nat.le_refl _, .cons sa (.cons at' (.zero t)),
        tp.trans (ite_eq_right (Ne.symm (Nat.ne_of_lt gt))).symm,
        fun r => (tr r).trans (ar r), tm.trans am⟩
    · have cmp : (reg a x).val ≤ (reg a y).val := by rw [ar, ar]; exact Nat.le_of_not_gt gt
      have eq : (reg s x).val = (reg s y).val := by omega
      obtain ⟨t, at', tp, tr, tm⟩ := step_branchLt_false (input := input) next cmp hitFits
      exact ⟨t, 2, Nat.le_refl _, .cons sa (.cons at' (.zero t)),
        tp.trans (ite_eq_left eq).symm, fun r => (tr r).trans (ar r), tm.trans am⟩

private theorem readEndpoint (input : Input L) {code : Program L} {s : State L}
    {pc seen : Nat} {bank : Fin 15}
    (placed : Placed code pc (indexedDataRead value bank candidate))
    (atPC : s.pc = pc) (next : pc + 2 < code.size)
    (fit : (reg s bank).val + (reg s candidate).val < workCap)
    (cell : (s.data[(reg s bank).val + (reg s candidate).val]?).map Fin.val = some seen) :
    ∃ t, Steps code input 2 s t ∧ t.pc = pc + 2 ∧ (reg t value).val = seen ∧
      (∀ r : Fin 15, r ≠ value → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, st, tp, loaded, regs, mem⟩ := indexedDataRead_steps (input := input) placed atPC next fit
  rw [← loaded, Option.map_some] at cell
  exact ⟨t, st, tp, Option.some.inj cell, regs, mem⟩

private theorem placedByFetch {prog : Program L} {pc : Nat} {block : List (Instr bits 15)}
    (atIndex : ∀ i, i < block.length → prog[pc + i]? = block[i]?) :
    Placed prog pc block := by
  intro i op fetched
  have fits : i < block.length := by
    by_cases h : i < block.length
    · exact h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at fetched
      cases fetched
  exact (atIndex i fits).trans fetched

private theorem setFlag (input : Input L) {code : Program L} {s : State L}
    {src : Fin 15} (fetch : code[s.pc]? = some (.add flag src registers.zero))
    (next : s.pc + 1 < code.size) (zero : (reg s registers.zero).val = 0) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧
      (reg t flag).val = (reg s src).val ∧
      (∀ r : Fin 15, r ≠ flag → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, st, tp, v, frame, mem⟩ := step_add_at (input := input) fetch next
  have fit : (reg s src).val + (reg s registers.zero).val < 2 ^ bits := by
    rw [zero, Nat.add_zero]
    exact (reg s src).isLt
  exact ⟨t, st, tp, by rw [v, PaperB.WordOps.add_no_wrap _ _ fit, zero, Nat.add_zero], frame, mem⟩

private theorem finish (input : Input L) {s : State L} (ok : Bool)
    (pc : s.pc = (if ok then 14 else 15)) (off : (reg s flag).val = 0)
    (zero : (reg s registers.zero).val = 0) (one : (reg s registers.one).val = 1) :
    ∃ t k, k ≤ 2 ∧ run code input k s = some ⟨t, k⟩ ∧
      (reg t flag).val = ok.toNat ∧ t.data = s.data := by
  let prog : Program L := code
  cases ok with
  | false =>
    have stop : step prog input s = some (.halted s) := by
      apply step_halt_at
      rw [pc]
      rfl
    exact ⟨s, 1, by decide, (Steps.zero s).halts stop, off, rfl⟩
  | true =>
    have fetch : prog[s.pc]? = some (.add flag registers.one registers.zero) := by
      rw [pc]
      rfl
    obtain ⟨t, st, tp, val, _, mem⟩ := setFlag input fetch
      (by rw [pc]; exact (show 15 < 16 by decide)) zero
    have stop : step prog input t = some (.halted t) := by
      apply step_halt_at
      rw [tp, pc]
      rfl
    exact ⟨t, 2, Nat.le_refl _, (Steps.cons st (.zero t)).halts stop, val.trans one, mem⟩

/-- A read-only coverage test on the packed jump and endpoint columns.
The asserted bound counts each depth read, endpoint read and branch. -/
theorem run_test (input : Input L) (s : State L) {F : JumpForest}
    {base left right node u bound : Nat} {endpoints : Nat → Nat × Nat}
    (columns : Columns base left right F endpoints s.data) (nodeFits : node < F.size)
    (ready : Ready base left right node u bound s) :
    ∃ t trace k, k ≤ 16 ∧ run code input k (Phase.initial s) = some ⟨t, k⟩ ∧
      (reg t flag).val = (OnlineForestCutoff.splitCover F bound
        (fun a => decide ((endpoints a).1 = u + 1 ∨ (endpoints a).2 = u)) node).toNat ∧
      t.data = s.data ∧ SuccessfulTrace code input (Phase.initial s) trace ⟨t, k⟩ ∧
      tracePeakWords input trace = inputCap + workCap + 15 := by
  let prog : Program L := code
  let start := Phase.initial s
  have depthRoom := columns.records.fit
  have leftRoom := columns.leftFit
  have rightRoom := columns.rightFit
  rw [s.data_size] at depthRoom leftRoom rightRoom
  change base + 3 * F.size ≤ workCap at depthRoom
  change left + F.size ≤ workCap at leftRoom
  change right + F.size ≤ workCap at rightRoom
  have atDepth : Placed prog 0 (depthRead (bits := bits)) := by
    apply placedByFetch
    intro i fits
    change i < 4 at fits
    have each : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases each with rfl | rfl | rfl | rfl <;> rfl
  have fits : (reg start toutBase).val + 3 * (reg start candidate).val < workCap := by
    change (reg s toutBase).val + 3 * (reg s candidate).val < workCap
    rw [ready.depthBaseVal, ready.nodeVal]
    omega
  obtain ⟨a, sa, ap, am, read, ar⟩ := recordField_steps input atDepth rfl
    (show 4 < 16 by decide) (by decide) (by decide) fits
  have aDepth : (reg a value).val = F.depthOf node := by
    change s.data[(reg s toutBase).val + 3 * (reg s candidate).val]? = some (reg a value) at read
    rw [ready.depthBaseVal, ready.nodeVal] at read
    have h := columns.records.depth node nodeFits
    rw [read, Option.map_some] at h
    exact Option.some.inj h
  have set : prog[a.pc]? = some (.add flag registers.zero registers.zero) := by rw [ap]; rfl
  obtain ⟨b, ab, bp, bFlag, br, bm⟩ := setFlag input set (by rw [ap]; exact (show 5 < 16 by decide))
    ((congrArg Fin.val (ar _ (by decide))).trans ready.zero)
  have bKeep (r : Fin 15) (nv : r ≠ value) (nf : r ≠ flag) :
      reg b r = reg s r := (br r nf).trans (ar r nv)
  have bDepth := (congrArg Fin.val (br value (by decide))).trans aDepth
  have bBound := (congrArg Fin.val (bKeep commonDepth (by decide) (by decide))).trans ready.depthVal
  have bZero := (congrArg Fin.val (bKeep registers.zero (by decide) (by decide))).trans ready.zero
  have bOne := (congrArg Fin.val (bKeep registers.one (by decide) (by decide))).trans ready.one
  have bOff := bFlag.trans ((congrArg Fin.val (ar _ (by decide))).trans ready.zero)
  have branch : prog[b.pc]? = some (.branchLt commonDepth value 6 14) := by rw [bp, ap]; rfl
  have setup : Steps prog input 5 start b := sa.append (.cons ab (.zero b))
  let covered := OnlineForestCutoff.splitCover F bound
    (fun a => decide ((endpoints a).1 = u + 1 ∨ (endpoints a).2 = u)) node
  have main : ∃ c k, k ≤ 9 ∧ Steps prog input k b c ∧
      c.pc = (if covered then 14 else 15) ∧ (reg c flag).val = 0 ∧
      (reg c registers.zero).val = 0 ∧ (reg c registers.one).val = 1 ∧ c.data = s.data := by
    by_cases below : bound < F.depthOf node
    · obtain ⟨d, bd, dp, dr, dm⟩ := step_branchLt_true (input := input) branch
        (by rw [bBound, bDepth]; exact below) (show 6 < 16 by decide)
      have dKeep (r : Fin 15) (nv : r ≠ value) (nf : r ≠ flag) :
          reg d r = reg s r := (dr r).trans (bKeep r nv nf)
      have dMem := dm.trans (bm.trans am)
      have atFirst : Placed prog 6 (firstRead (bits := bits)) := by
        apply placedByFetch
        intro i fits
        change i < 2 at fits
        have each : i = 0 ∨ i = 1 := by omega
        rcases each with rfl | rfl <;> rfl
      have firstAddr : (reg d firstBase).val + (reg d candidate).val = left + node := by
        rw [dKeep firstBase (by decide) (by decide), dKeep candidate (by decide) (by decide),
          ready.firstBaseVal, ready.nodeVal]
      obtain ⟨e, de, ep, eVal, er, em⟩ := readEndpoint input atFirst dp
        (show 8 < 16 by decide) (by rw [firstAddr]; omega)
        (seen := (endpoints node).1) (by rw [firstAddr, dMem]; exact columns.first node nodeFits)
      have eShift := (congrArg Fin.val ((er firstVertex (by decide)).trans
        (dKeep firstVertex (by decide) (by decide)))).trans ready.firstVertexVal
      obtain ⟨f, k₁, k₁Bound, ef, fp, fr, fm⟩ := endpointBranch input
        (show prog[e.pc]? = some (.branchLt value firstVertex 10 9) by rw [ep]; rfl)
        (show prog[9]? = some (.branchLt firstVertex value 10 14) by rfl)
        (show 9 < 16 by decide) (show 14 < 16 by decide) (show 10 < 16 by decide)
      have prelude : Steps prog input (3 + k₁) b f := (Steps.cons bd de).append ef
      have fFrame (r : Fin 15) (nv : r ≠ value) : reg f r = reg b r :=
        (fr r).trans ((er r nv).trans (dr r))
      have fMem := fm.trans (em.trans dMem)
      rw [eVal, eShift] at fp
      have coverEq : covered = decide ((endpoints node).1 = u + 1 ∨ (endpoints node).2 = u) := by
        simp [covered, OnlineForestCutoff.splitCover, Nat.not_le_of_lt below]
      by_cases first : (endpoints node).1 = u + 1
      · have pass : covered = true := by simp [coverEq, first]
        exact ⟨f, 3 + k₁, by omega, prelude, by rw [fp, pass, ite_eq_left first]; rfl,
          (congrArg Fin.val (fFrame flag (by decide))).trans bOff,
          (congrArg Fin.val (fFrame registers.zero (by decide))).trans bZero,
          (congrArg Fin.val (fFrame registers.one (by decide))).trans bOne, fMem⟩
      · have fpc : f.pc = 10 := fp.trans (ite_eq_right first)
        have atSecond : Placed prog 10 (secondRead (bits := bits)) := by
          apply placedByFetch
          intro i fits
          change i < 2 at fits
          have each : i = 0 ∨ i = 1 := by omega
          rcases each with rfl | rfl <;> rfl
        have secondAddr : (reg f secondBase).val + (reg f candidate).val = right + node := by
          rw [fFrame secondBase (by decide), fFrame candidate (by decide),
            bKeep secondBase (by decide) (by decide), bKeep candidate (by decide) (by decide),
            ready.secondBaseVal, ready.nodeVal]
        obtain ⟨g, fg, gp, gVal, gr, gm⟩ := readEndpoint input atSecond fpc
          (show 12 < 16 by decide) (by rw [secondAddr]; omega)
          (seen := (endpoints node).2) (by rw [secondAddr, fMem]; exact columns.second node nodeFits)
        have gU := (congrArg Fin.val ((gr vertex (by decide)).trans
          ((fFrame vertex (by decide)).trans (bKeep vertex (by decide) (by decide))))).trans ready.vertexVal
        obtain ⟨h, k₂, k₂Bound, gh, hp, hr, hm⟩ := endpointBranch input
          (show prog[g.pc]? = some (.branchLt value vertex 15 13) by rw [gp]; rfl)
          (show prog[13]? = some (.branchLt vertex value 15 14) by rfl)
          (show 13 < 16 by decide) (show 14 < 16 by decide) (show 15 < 16 by decide)
        have hFrame (r : Fin 15) (nv : r ≠ value) : reg h r = reg b r :=
          (hr r).trans ((gr r nv).trans (fFrame r nv))
        rw [gVal, gU] at hp
        have coverSecond : covered = decide ((endpoints node).2 = u) := by simp [coverEq, first]
        have hpc : h.pc = (if covered then 14 else 15) := by
          rw [hp, coverSecond]
          simp
        exact ⟨h, (3 + k₁) + (2 + k₂), by omega, prelude.append (fg.append gh),
          hpc, (congrArg Fin.val (hFrame flag (by decide))).trans bOff,
          (congrArg Fin.val (hFrame registers.zero (by decide))).trans bZero,
          (congrArg Fin.val (hFrame registers.one (by decide))).trans bOne, hm.trans (gm.trans fMem)⟩
    · obtain ⟨d, bd, dp, dr, dm⟩ := step_branchLt_false (input := input) branch
        (by rw [bDepth, bBound]; exact Nat.le_of_not_gt below) (show 14 < 16 by decide)
      have coverTrue : covered = true := by
        simp [covered, OnlineForestCutoff.splitCover, Nat.le_of_not_gt below]
      exact ⟨d, 1, by decide, .cons bd (.zero d), by rw [coverTrue]; exact dp,
        (congrArg Fin.val (dr _)).trans bOff, (congrArg Fin.val (dr _)).trans bZero,
        (congrArg Fin.val (dr _)).trans bOne, dm.trans (bm.trans am)⟩
  obtain ⟨c, k, work, bc, cp, cz, cZero, cOne, cm⟩ := main
  obtain ⟨t, done, doneBound, epilogue, answer, tm⟩ := finish input covered cp cz cZero cOne
  obtain ⟨r, hr⟩ := run_has_steps_then_halt epilogue
  obtain ⟨last, trace, halt, doneEq⟩ := hr
  have prep := setup.append bc
  have exec := (prep.append trace).halts halt
  have exactWork : (5 + k + r) + 1 = 5 + k + done := by
    change done = r + 1 at doneEq
    omega
  rw [exactWork] at exec
  obtain ⟨replay, hReplay⟩ := run_has_successfulTrace exec
  exact ⟨t, replay, 5 + k + done, by omega, exec, answer, tm.trans cm, hReplay, hReplay.peak_eq⟩

/-- The two work registers are the only registers a coverage test writes. -/
theorem test_frame (input : Input L) {s t : State L} {work : Nat}
    (exec : run code input work (Phase.initial s) = some ⟨t, work⟩)
    (r : Fin 15) (nv : r ≠ value) (nf : r ≠ flag) : reg t r = reg s r := by
  apply run_register_frame exec
  have writes : (code : Program L).toList.map (@registerDestination bits L) =
      [some value, some value, some value, some value, some flag, none,
        some value, some value, none, none, some value, some value, none, none,
        some flag, none] := by
    rfl'
  have checked : (((code : Program L).toList.map (@registerDestination bits L)).all
      fun d => d != some r) = true := by
    rw [writes]
    simp [List.all, Ne.symm nv, Ne.symm nf]
  rw [List.all_map] at checked
  exact checked

/-- The test reads the existing sweep arena directly. Its endpoint columns
need no copy, re-encoding or additional allocation. -/
theorem Columns.ofSweepInv {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {rows dictRows : Rows H} {order : Array (Vertex H)} {size_order : order.size = H.vertexCount}
    {rank : Vertex H → Nat} {large : 3 ≤ H.vertexCount}
    {F : JumpForest} {sRef : _root_.EX24.State H} {idx : Nat} {s : State L}
    (inv : SweepInv (hi := hi) (hw := hw) H (rows := rows) (dictRows := dictRows)
      (order := order) (size_order := size_order) (rank := rank) (large := large) F sRef idx s)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap) :
    Columns (jumpBase H.vertexCount H.arcCount) (backFstBase H.vertexCount H.arcCount)
      (backSndBase H.vertexCount H.arcCount) F
      (fun a => encodeBackPair (sRef.tables.back[a]?.join)) s.data := by
  have size : F.size ≤ H.vertexCount + 1 := by
    rw [inv.grounded.size_eq]
    have := inv.idxLe
    have := inv.sRefNextLe
    omega
  have bnd := sourceBase_plus_prefix_le H.vertexCount H.arcCount 0 (by omega)
  have bank : backSndBase H.vertexCount H.arcCount + H.vertexCount + 1 ≤
      sourceBase H.vertexCount H.arcCount := by
    simp only [sourceBase, parentsBase, labelsBase]
    omega
  have firstBank : backFstBase H.vertexCount H.arcCount ≤ backSndBase H.vertexCount H.arcCount := by
    simp only [backSndBase]
    omega
  have limit : backSndBase H.vertexCount H.arcCount + F.size ≤ workCap := by omega
  exact ⟨inv.records, by rw [s.data_size]; change _ ≤ workCap; omega,
    by rw [s.data_size]; exact limit,
    fun a fits => (inv.backMem a (by omega)).1,
    fun a fits => (inv.backMem a (by omega)).2⟩

theorem encodedEndpoint_iff {H : LabelledQuotient} (q : CutPair H) (u : Vertex H) :
    ((encodeBackPair (some q)).1 = u.val + 1 ∨ (encodeBackPair (some q)).2 = u.val) ↔ q.Mem u := by
  change (q.fst.val + 1 = u.val + 1 ∨ q.snd.val = u.val) ↔ _
  constructor
  · rintro (first | second)
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext second.symm)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Link the read-only test into the sweep with its real return PC.
This contract preserves the cursor, the cutoff and all array bases. -/
theorem run_linked_test (input : Input L) {caller : Program L} {entry ret : Nat}
    {s : State L} (pc : s.pc = entry) (retFits : ret < caller.size)
    (placed : Placed caller entry (relocatedSubroutine (code : Program L) entry ret))
    {F : JumpForest} {base left right node u bound : Nat} {endpoints : Nat → Nat × Nat}
    (columns : Columns base left right F endpoints s.data) (nodeFits : node < F.size)
    (ready : Ready base left right node u bound s) :
    ∃ t k, k ≤ 16 ∧ Steps caller input k s t ∧ t.pc = ret ∧
      (reg t flag).val = (OnlineForestCutoff.splitCover F bound
        (fun a => decide ((endpoints a).1 = u + 1 ∨ (endpoints a).2 = u)) node).toNat ∧
      t.data = s.data ∧ (∀ r : Fin 15, r ≠ value → r ≠ flag → reg t r = reg s r) := by
  obtain ⟨t, _, k, boundK, exec, answer, mem, _, _⟩ := run_test input s columns nodeFits ready
  have placement (i : Nat) (op : Instr bits 15) (fetch : (code : Program L)[i]? = some op) :
      caller[entry + i]? = some (mapHaltToGoto entry ret op) := by
    apply placed i
    unfold relocatedSubroutine
    rw [List.getElem?_map, Array.getElem?_toList, fetch]
    rfl
  have link := linked_return_of_halt_map exec placement retFits
  have begin : relocateStatePC entry (Phase.initial s) = s := by
    simp only [relocateStatePC, Phase.initial, Nat.add_zero]
    exact congrArg (fun pc => {s with pc := pc}) pc.symm
  rw [begin] at link
  have frame := test_frame input exec
  exact ⟨{t with pc := ret}, k, boundK, link, rfl, answer, mem, frame⟩

end PaperB.RamForestProgram.CutoffTest
