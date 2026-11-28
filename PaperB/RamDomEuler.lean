module

public import PaperB.RamEulerScatterLoop
public import PaperB.RamDomAndStaticTree

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamEulerScatter

open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_imm_at step_loadInput_at step_storeData_at)
open WordOps (add_no_wrap)
open Machine (Word)

variable {bits inputCap workCap Q : Nat}

/-- Reuse the space after the eleven retained dominator-tree columns.
The first-position header is at 12Q; the visit bank starts at 14Q. -/
def domEulerBanks (pos : 1 ≤ Q) (arena : 17 * Q ≤ workCap)
    (word : 17 * Q < 2 ^ bits) : Banks bits workCap Q where
  eulerBase := 14 * Q
  firstBase := 12 * Q + 1
  parentBase := 0
  depthBase := Q
  entryBase := 4 * Q
  stopBase := 5 * Q
  firstPos := by omega
  eulerFit := by omega
  firstFit := by omega
  parentFit := by omega
  depthFit := by omega
  entryFit := by omega
  stopFit := by omega
  countWordFit := by omega
  separate := Or.inr (by omega)
  parentSeparate := ⟨Or.inl (by omega), Or.inl (by omega)⟩
  depthSeparate := ⟨Or.inl (by omega), Or.inl (by omega)⟩
  entrySeparate := ⟨Or.inl (by omega), Or.inl (by omega)⟩
  stopSeparate := ⟨Or.inl (by omega), Or.inl (by omega)⟩

variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

def domEulerSetupCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 11 0, .loadInput 12 11, .add 13 12 12, .add 13 13 13, .add 14 13 12,
    .add 0 13 14, .add 0 0 14, .add 1 13 13, .add 1 1 13, .storeData 1 12,
    .imm 7 ⟨1, wide⟩, .add 1 1 7, .halt]

def domEulerSetup (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (domEulerSetupCode wide) 12 rfl rfl rfl

private theorem setupAdd (wide : 1 < 2 ^ bits) (input : Input M)
    {j x y : Nat} {a b d : Fin 15} {s : State M}
    (pc : s.pc = j) (fetch : (domEulerSetupCode (hi := hi) (hw := hw) wide)[j]? = some (.add d a b))
    (next : j + 1 < 13) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (fit : x + y < 2 ^ bits) :
    ∃ t, Steps (domEulerSetupCode wide) input 1 s t ∧ t.pc = j + 1 ∧
      (reg t d).val = x + y ∧
      (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, instruction, loc, value, keep, data⟩ := step_add_at (input := input)
    (code := domEulerSetupCode wide) (s := s) (dst := d) (lhs := a) (rhs := b)
    (pc.symm ▸ fetch) (pc.symm ▸ next)
  have fit' : (reg s a).val + (reg s b).val < 2 ^ bits := by rwa [left, right]
  refine ⟨t, .cons instruction (.zero t), pc ▸ loc, ?_, keep, data⟩
  rw [value, add_no_wrap _ _ fit', left, right]

/-- Prepare the scatter inputs directly from a dense constructor's input
header. The sole data write puts the count in its temporary header slot. -/
theorem run_domEulerSetup (pos : 1 ≤ Q) (arena : 17 * Q ≤ workCap)
    (word : 17 * Q < 2 ^ bits) (wide : 1 < 2 ^ bits) (input : Input M)
    (count : input.words[0]?.map Fin.val = some Q) (s : State M) :
    let B := domEulerBanks pos arena word
    ∃ t, run (domEulerSetup (hi := hi) (hw := hw) wide).code input 13
      (Phase.initial s) = some ⟨t, 13⟩ ∧ BanksAt B t ∧
      (t.data[B.firstBase - 1]?).map Fin.val = some Q ∧
      (∀ j, j ≠ B.firstBase - 1 → t.data[j]? = s.data[j]?) := by
  intro B
  let code := domEulerSetupCode (hi := hi) (hw := hw) wide
  let s0 := Phase.initial s
  have size : code.size = 13 := rfl
  have startPC : s0.pc = 0 := rfl
  have inputFit : 0 < input.words.size :=
    (Array.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp count).choose_spec.1).1
  let w := input.words[0]'inputFit
  have wAt : input.words[0]? = some w := Array.getElem?_eq_some_getElem input.words 0 inputFit
  have wVal : w.val = Q := by rw [wAt] at count; exact Option.some.inj count
  obtain ⟨a, z, apc, zero, _, da⟩ := step_imm_at (input := input)
    (code := code) (s := s0) (d := 11) (w := 0) rfl (by rw [size]; exact (by decide : 1 < 13))
  obtain ⟨b, read, bpc, countB, fb, db⟩ := step_loadInput_at (input := input)
    (code := code) (s := a) (d := 12) (addr := 11)
    (by rw [apc]; rfl) (by rw [apc, size]; exact (by decide : 2 < 13))
    (by rw [zero]; exact wAt)
  have qB : (reg b 12).val = Q := by rw [countB, wVal]
  have noWrap (x : Nat) (bound : x ≤ 17 * Q) : x < 2 ^ bits :=
    Nat.lt_of_le_of_lt bound word
  obtain ⟨c, twice, cpc, twoQ, fc, dc⟩ := setupAdd wide input
    (j := 2) (s := b) (d := 13) (a := 12) (b := 12) (by rw [bpc, apc, startPC]) rfl (by decide) qB qB (noWrap _ (by omega))
  obtain ⟨d, four, dpc, fourQ, fd, dd⟩ := setupAdd wide input
    (j := 3) (s := c) (d := 13) (a := 13) (b := 13) cpc rfl (by decide) twoQ twoQ (noWrap _ (by omega))
  have qD : (reg d 12).val = Q := by rw [fd 12 (by decide), fc 12 (by decide), qB]
  obtain ⟨e, five, epc, fiveQ, fe, de⟩ := setupAdd wide input
    (j := 4) (s := d) (d := 14) (a := 13) (b := 12) dpc rfl (by decide) fourQ qD (noWrap _ (by omega))
  have fourE : (reg e 13).val = (Q + Q) + (Q + Q) := by rw [fe 13 (by decide), fourQ]
  obtain ⟨f, nine, fpc, nineQ, ff, df⟩ := setupAdd wide input
    (j := 5) (s := e) (d := 0) (a := 13) (b := 14) epc rfl (by decide) fourE fiveQ (noWrap _ (by omega))
  have fiveF : (reg f 14).val = (Q + Q + (Q + Q)) + Q := by rw [ff 14 (by decide), fiveQ]
  obtain ⟨g, fourteen, gpc, fourteenQ, fg, dg⟩ := setupAdd wide input
    (j := 6) (s := f) (d := 0) (a := 0) (b := 14) fpc rfl (by decide) nineQ fiveF (noWrap _ (by omega))
  have fourG : (reg g 13).val = Q + Q + (Q + Q) := by
    rw [fg 13 (by decide), ff 13 (by decide), fourE]
  obtain ⟨h, eight, hpc, eightQ, fh, dh⟩ := setupAdd wide input
    (j := 7) (s := g) (d := 1) (a := 13) (b := 13) gpc rfl (by decide) fourG fourG (noWrap _ (by omega))
  have fourH : (reg h 13).val = Q + Q + (Q + Q) := by rw [fh 13 (by decide), fourG]
  obtain ⟨i, twelve, ipc, twelveQ, fi, di⟩ := setupAdd wide input
    (j := 8) (s := h) (d := 1) (a := 1) (b := 13) hpc rfl (by decide) eightQ fourH (noWrap _ (by omega))
  have header : (reg i 1).val = 12 * Q := by omega
  have inMem : (reg i 1).val < workCap := by rw [header]; omega
  have dataI : i.data = s.data := di.trans (dh.trans (dg.trans
    (df.trans (de.trans (dd.trans (dc.trans (db.trans da)))))))
  obtain ⟨j, stamp, jpc, dj, fj⟩ := step_storeData_at (input := input) (code := code)
    (s := i) (addr := 1) (src := 12) (by rw [ipc]; rfl) (by rw [ipc, size]; decide) inMem
  obtain ⟨k, unit, kpc, one, fk, dk⟩ := step_imm_at (input := input) (code := code)
    (s := j) (d := 7) (w := ⟨1, wide⟩) (by rw [jpc, ipc]; rfl) (by rw [jpc, ipc, size]; decide)
  have addrK : (reg k 1).val = 12 * Q := by rw [fk 1 (by decide), fj 1, header]
  have oneK : (reg k 7).val = 1 := by rw [one]
  have kLoc : k.pc = 11 := kpc.trans (congrArg (· + 1) (jpc.trans (congrArg (· + 1) ipc)))
  obtain ⟨t, advance, tpc, first, ft, dt⟩ := setupAdd wide input
    (j := 11) (s := k) (d := 1) (a := 1) (b := 7) kLoc rfl (by decide) addrK oneK (noWrap _ (by omega))
  have stop : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  have core : Steps code input 9 s0 i :=
    ((Steps.cons z (Steps.cons read (Steps.zero b))).append twice |>.append four |>.append five |>.append nine
      |>.append fourteen |>.append eight |>.append twelve)
  have steps : Steps code input 12 s0 t := core.append (.cons stamp (.cons unit advance))
  have regsI (r : Fin 15) (no1 : r ≠ 1) (no7 : r ≠ 7) : reg t r = reg i r := by
    rw [ft r no1, fk r no7, fj r]
  -- The immutable source bases are read from arithmetic results, rather
  -- than assumed in the caller's initial register file.
  have r0 : (reg t 0).val = 14 * Q := by
    rw [regsI 0 (by decide) (by decide), fi 0 (by decide), fh 0 (by decide)]
    omega
  have r11 : (reg t 11).val = 0 := by
    rw [regsI 11 (by decide) (by decide), fi 11 (by decide), fh 11 (by decide), fg 11 (by decide),
      ff 11 (by decide), fe 11 (by decide), fd 11 (by decide), fc 11 (by decide), fb 11 (by decide), zero]
    rfl
  have r12I : (reg i 12).val = Q := by
    rw [fi 12 (by decide), fh 12 (by decide), fg 12 (by decide), ff 12 (by decide), fe 12 (by decide), qD]
  have r13 : (reg t 13).val = 4 * Q := by
    rw [regsI 13 (by decide) (by decide), fi 13 (by decide), fourH]
    omega
  have r14 : (reg t 14).val = 5 * Q := by
    rw [regsI 14 (by decide) (by decide), fi 14 (by decide), fh 14 (by decide), fg 14 (by decide), fiveF]
    omega
  have headerEq : B.firstBase - 1 = (reg i 1).val := by
    change 12 * Q + 1 - 1 = (reg i 1).val
    omega
  have dataT := dt.trans (dk.trans dj)
  refine ⟨t, steps.halts stop, ⟨r0, first, r11, ?_, r13, r14⟩, ?_, ?_⟩
  · rw [regsI 12 (by decide) (by decide), r12I]
    rfl
  · rw [headerEq, dataT, Array.getElem?_set_self (by rw [i.data_size]; exact inMem)]
    exact congrArg some r12I
  · intro addr other
    rw [dataT, Array.getElem?_set_ne (by rw [i.data_size]; exact inMem)
      (by rw [headerEq] at other; exact other.symm), dataI]

open RamDomBuild (DenseIncomingSpec denseDigraph)
open RamDomAndStaticTree (PhasesExec domSkewAndStaticTreePhase linkNonEmpty run_linkNonEmpty
  run_domSkewAndStaticTree staticInput staticInputOK)

def domThenEulerPhase (ten : 10 ≤ 2 ^ bits) : Phase M :=
  let wide : 1 < 2 ^ bits := by omega
  linkNonEmpty (domSkewAndStaticTreePhase hi hw ten)
    [domEulerSetup wide, scatterPhase wide]

/-- From the dense adjacency input, compute the dominator tree and its
Euler data on one trace. The scratch setup and scatter preserve all
eleven packed tree banks, as consumed by the other oracle builders. -/
theorem run_domThenEuler {mReach : Nat} {inStart inSrc : Nat → Nat}
    {input : Input M} (spec : DenseIncomingSpec input Q mReach inStart inSrc)
    (arena : 17 * Q ≤ workCap) (word : 17 * Q < 2 ^ bits) (start : State M) :
    let ten : 10 ≤ 2 ^ bits := by have := spec.qPos; omega
    ∃ t states work, ∃ (parent : Fin Q → Fin Q) (depth : Fin Q → Nat), ∃ domState domWork,
      let root : Fin Q := ⟨0, spec.qPos⟩
      run (domSkewAndStaticTreePhase hi hw ten).code input domWork (Phase.initial start) =
        some ⟨domState, domWork⟩ ∧
      work = domWork + 25 * Q + 19 ∧
      work ≤ 1016 * (Q + mReach) * OracleContract.L Q + 25 * Q + 19 ∧
      run (domThenEulerPhase (hi := hi) (hw := hw) ten).code input work (Phase.initial start) =
        some ⟨t, work⟩ ∧
      SuccessfulTrace (domThenEulerPhase (hi := hi) (hw := hw) ten).code input
        (Phase.initial start) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      Digraph.ParentSpec (denseDigraph Q inStart inSrc) root parent ∧
      ValidDepthTree root parent depth ∧
      (∀ addr, addr < 11 * Q → t.data[addr]? = domState.data[addr]?) ∧
      (∀ v : Fin Q, (t.data[12 * Q + 1 + v.val]?).map Fin.val =
        some (enterOffset root parent depth v)) ∧
      (∀ (i : Nat) (fit : i < (eulerVisits root parent depth).length),
        (t.data[14 * Q + i]?).map Fin.val = some ((eulerVisits root parent depth)[i]'fit).val) := by
  intro ten
  let wide : 1 < 2 ^ bits := by omega
  let B := domEulerBanks spec.qPos arena word
  have runTree := run_domSkewAndStaticTree spec arena word start
  obtain ⟨d, _, domWork, parent, depth, bound, runDom, _, _, parentSpec, tree, _, _,
    parents, depths, _, _, entries, stops, _⟩ := runTree
  obtain ⟨p, prep, bases, count, frameSetup⟩ :=
    run_domEulerSetup spec.qPos arena word wide input spec.word0 d
  have header : B.firstBase - 1 = 12 * Q := by
    change 12 * Q + 1 - 1 = 12 * Q
    omega
  have unchanged (addr : Nat) (old : addr < 11 * Q) : p.data[addr]? = d.data[addr]? :=
    frameSetup _ (by rw [header]; omega)
  let x := staticInput spec.qPos parent depth
  have packed : PackedTree B x.root x.parent.read x.depth.read p.data := by
    apply PackedTree.of_packed_layout B x (staticInputOK spec.qPos tree) p.data count
    · intro v
      change (p.data[0 + v.val]?).map Fin.val = _
      rw [Nat.zero_add, unchanged _ (by have := v.isLt; omega)]
      simpa only [x, staticInput, PackedStaticLayout.read_tabulate] using parents v
    · intro v
      change (p.data[Q + v.val]?).map Fin.val = _
      rw [unchanged _ (by have := v.isLt; omega)]
      simpa only [x, staticInput, PackedStaticLayout.read_tabulate] using depths v
    · intro v
      change (p.data[4 * Q + v.val]?).map Fin.val = _
      rw [unchanged _ (by have := v.isLt; omega)]
      exact entries v
    · intro v
      change (p.data[5 * Q + v.val]?).map Fin.val = _
      rw [unchanged _ (by have := v.isLt; omega)]
      exact stops v
  have rootEq : x.root = ⟨0, spec.qPos⟩ := rfl
  have parentEq : x.parent.read = parent := funext (PackedStaticLayout.read_tabulate parent)
  have depthEq : x.depth.read = depth := funext (PackedStaticLayout.read_tabulate depth)
  have src : PackedTree B ⟨0, spec.qPos⟩ parent depth (Phase.initial p).data := by
    rw [Phase.initial_data, ← parentEq, ← depthEq, ← rootEq]
    exact packed
  have banks : BanksAt B (Phase.initial p) :=
    ⟨bases.euler, bases.first, bases.parent, bases.depth, bases.entry, bases.stop⟩
  obtain ⟨e, _, scatter, _, _, first, visits, frameScatter⟩ :=
    run_euler_scatter tree wide input src banks rfl
  let dPhase := domSkewAndStaticTreePhase hi hw ten
  have localRuns : PhasesExec input [dPhase, domEulerSetup wide, scatterPhase wide]
      start e (domWork + (13 + (25 * Q + 6))) :=
    PhasesExec.cons runDom (PhasesExec.cons prep (PhasesExec.single _ scatter))
  obtain ⟨t, states, _, same, runAll, traceAll, peak⟩ :=
    run_linkNonEmpty [domEulerSetup wide, scatterPhase wide] dPhase localRuns
  refine ⟨t, states, domWork + (13 + (25 * Q + 6)), parent, depth, d, domWork,
    runDom, by omega, by omega, runAll, traceAll, peak, parentSpec, tree, ?_, ?_, ?_⟩
  · intro addr old
    have outside : B.outside addr := by
      exact ⟨Or.inl (by change addr < 14 * Q; omega), Or.inl (by change addr < 12 * Q + 1; omega)⟩
    rw [same, frameScatter addr outside, Phase.initial_data, unchanged addr old]
  · intro v
    rw [same]
    exact first v
  · intro i fit
    rw [same]
    exact visits i fit

end PaperB.StaticLookup.RamEulerScatter
