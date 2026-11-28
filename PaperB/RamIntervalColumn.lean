module

public import PaperB.RamStridedColumn
public import PaperB.RamLevelTableBuild

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamIntervalColumn

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open RamStridedColumn (Banks Cursor Controls)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def code : Program M :=
  #[.loadData 6 2, .branchLt 6 5 7 2, .sub 6 6 5, .branchLt 6 5 4 9,
    .add 6 2 7, .loadData 6 6, .goto 12, .goto 8, .goto 9, .mov 6 8,
    .goto 11, .goto 12, .halt]

private def select : Phase M :=
  Phase.ofLast (code (hi := hi) (hw := hw)) 12 rfl rfl rfl

private theorem nextGoto (input : Input M) {s : State M} {target : Nat}
    (fetch : (code (hi := hi) (hw := hw))[s.pc]? = some (.goto target))
    (room : target < 13) :
    step code input s = some (.next {s with pc := target}) :=
  step_goto_at fetch room

private theorem fallback (input : Input M) (s : State M) {neutral : Nat}
    (pc : s.pc = 9) (base : (reg s 8).val = neutral) :
    ∃ t, Steps code input 3 s t ∧ t.pc = 12 ∧ (reg t 6).val = neutral ∧
      (∀ r : Fin 15, r ≠ 6 → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨a, adv, here, moved, keep, data⟩ := step_mov_at (input := input) (code := code) (s := s)
    (d := 6) (src := 8) (by rw [pc]; rfl) (by rw [pc]; change 10 < 13; decide)
  have h : a.pc = 10 := here.trans (congrArg (·+1) pc)
  let b : State M := {a with pc := 11}
  let t : State M := {b with pc := 12}
  have stepB : step code input a = some (.next b) := nextGoto input (by rw [h]; rfl) (by decide)
  have stepT : step code input b = some (.next t) := nextGoto input rfl (by decide)
  exact ⟨t, .cons adv (.cons stepB (.cons stepT (.zero t))), rfl,
    by change (reg a 6).val = _; rw [moved, base], keep, data⟩

/-- A row tagged as a span contributes the selected endpoint. Every
other tag contributes the neutral value, even if its payload is nonzero. -/
theorem run_select (input : Input M) (s : State M) {src field neutral kind payload : Nat}
    (row : (reg s 2).val = src) (one : (reg s 5).val = 1)
    (off : (reg s 7).val = field) (empty : (reg s 8).val = neutral)
    (room : src+field < workCap)
    (tagAt : atCell s.data src kind) (valAt : atCell s.data (src+field) payload) :
    ∃ t, run (select (hi := hi) (hw := hw)).code input 8 (Phase.initial s) = some ⟨t, 8⟩ ∧
      (reg t 6).val = (if kind = 1 then payload else neutral) ∧
      (∀ r : Fin 15, r ≠ 6 → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨a, load, pa, tag, ka, ma⟩ := step_loadData_reg (input := input) (code := code)
    (s := Phase.initial s) (dst := 6) (addrReg := 2) rfl (by change 1 < 13; decide)
    (by change (reg s 2).val < workCap; omega) (by change atCell s.data (reg s 2).val kind; rw [row]; exact tagAt)
  have pa : a.pc = 1 := pa
  have oneA : (reg a 5).val = 1 := (congrArg Fin.val (ka 5 (by decide))).trans one
  have atBranch : (code (hi := hi) (hw := hw))[a.pc]? = some (.branchLt 6 5 7 2) := by
    rw [pa]; rfl
  have finalize (t : State M) (p : t.pc = 12) (steps : Steps code input 7 (Phase.initial s) t) :
      run (select (hi := hi) (hw := hw)).code input 8 (Phase.initial s) = some ⟨t, 8⟩ :=
    steps.halts (step_halt_at (by rw [p]; rfl))
  by_cases zero : kind < 1
  · obtain ⟨b, branch, pb, kb, mb⟩ := step_branchLt_true (input := input) atBranch
      (by rw [tag, oneA]; exact zero) (by change 7 < 13; decide)
    let c : State M := {b with pc := 8}
    let d : State M := {c with pc := 9}
    have stepC : step code input b = some (.next c) := nextGoto input (by rw [pb]; rfl) (by decide)
    have stepD : step code input c = some (.next d) := nextGoto input rfl (by decide)
    have neutralD : (reg d 8).val = neutral := by
      change (reg b 8).val = neutral
      rw [kb, ka 8 (by decide)]; exact empty
    obtain ⟨t, path, pt, out, kt, mt⟩ := fallback input d rfl neutralD
    have pre : Steps code input 4 (Phase.initial s) d :=
      .cons load (.cons branch (.cons stepC (.cons stepD (.zero d))))
    refine ⟨t, finalize t pt (pre.append path), by rw [out, ite_eq_right (by omega)], ?_, ?_⟩
    · intro r nr
      rw [kt r nr]; change reg b r = reg s r
      rw [kb, ka r nr]; rfl
    · rw [mt]; change b.data = s.data
      rw [mb, ma]; rfl
  · obtain ⟨b, branch, pb, kb, mb⟩ := step_branchLt_false (input := input) atBranch
      (by rw [tag, oneA]; omega) (by change 2 < 13; decide)
    obtain ⟨c, dec, pc, diff, kc, mc⟩ := step_sub15_at (input := input) (code := code)
      (s := b) (d := 6) (lhs := 6) (rhs := 5) (by rw [pb]; rfl) (by rw [pb]; change 3 < 13; decide)
    have pc : c.pc = 3 := pc.trans (congrArg (·+1) pb)
    have oneB : (reg b 5).val = 1 := by rw [kb, oneA]
    have oneC : (reg c 5).val = 1 := by rw [kc 5 (by decide), oneB]
    have less : (reg c 6).val = kind-1 := by
      rw [diff, sub_val_exact (by rw [oneB, kb, tag]; omega), oneB, kb, tag]
    have test : (code (hi := hi) (hw := hw))[c.pc]? = some (.branchLt 6 5 4 9) := by
      rw [pc]; rfl
    have pre : Steps code input 3 (Phase.initial s) c := .cons load (.cons branch (.cons dec (.zero c)))
    by_cases live : kind = 1
    · obtain ⟨d, take, pd, kd, md⟩ := step_branchLt_true (input := input) test
        (by rw [less, oneC, live]; decide) (by change 4 < 13; decide)
      have addr (r : Fin 15) (keep : r ≠ 6) : reg d r = reg s r := by
        rw [kd, kc r keep, kb, ka r keep]; rfl
      obtain ⟨e, add, pe, sum, ke, me⟩ := step_add15_at (input := input) (code := code)
        (s := d) (d := 6) (lhs := 2) (rhs := 7) (by rw [pd]; rfl) (by rw [pd]; change 5 < 13; decide)
      have pe : e.pc = 5 := pe.trans (congrArg (·+1) pd)
      have ptr : (reg e 6).val = src+field := by
        rw [sum, addr 2 (by decide), addr 7 (by decide), WordOps.add_no_wrap _ _ (by rw [row, off]; omega), row, off]
      obtain ⟨f, read, pf, got, kf, mf⟩ := step_loadData_reg (input := input) (code := code)
        (s := e) (dst := 6) (addrReg := 6) (by rw [pe]; rfl) (by rw [pe]; change 6 < 13; decide)
        (by rw [ptr]; exact room) (by rw [ptr, me, md, mc, mb, ma]; exact valAt)
      have pf : f.pc = 6 := pf.trans (congrArg (·+1) pe)
      let t : State M := {f with pc := 12}
      have jump : step code input f = some (.next t) := nextGoto input (by rw [pf]; rfl) (by decide)
      have tail : Steps code input 4 c t := .cons take (.cons add (.cons read (.cons jump (.zero t))))
      refine ⟨t, finalize t rfl (pre.append tail), by change (reg f 6).val = _; rw [got, ite_eq_left live], ?_, ?_⟩
      · intro r nr
        change reg f r = reg s r
        rw [kf r nr, ke r nr, addr r nr]
      · change f.data = s.data
        rw [mf, me, md, mc, mb, ma]; rfl
    · obtain ⟨d, miss, pd, kd, md⟩ := step_branchLt_false (input := input) test
        (by rw [less, oneC]; omega) (by change 9 < 13; decide)
      have neutralD : (reg d 8).val = neutral := by
        rw [kd, kc 8 (by decide), kb, ka 8 (by decide)]; exact empty
      obtain ⟨t, path, pt, out, kt, mt⟩ := fallback input d pd neutralD
      have tail : Steps code input 4 c t := .cons miss path
      refine ⟨t, finalize t pt (pre.append tail), by rw [out, ite_eq_right live], ?_, ?_⟩
      · intro r nr
        rw [kt r nr, kd, kc r nr, kb, ka r nr]; rfl
      · rw [mt, md, mc, mb, ma]; rfl

private def writeOps (bits : Nat) : List (Op bits) :=
  [.store 3 6, .add 2 2 4, .add 3 3 5, .add 0 0 5]

private def write : Phase M := RamLayoutStraight.phase (writeOps bits)

private theorem run_write (input : Input M) (B : Banks workCap)
    (s : State M) (i : Fin B.count) (cur : Cursor B i.val s)
    (word : B.dest+B.count < 2 ^ bits) (value : Nat) (selected : (reg s 6).val = value) :
    ∃ t, run (write (hi := hi) (hw := hw)).code input 5 (Phase.initial s) = some ⟨t, 5⟩ ∧
      Cursor B (i.val+1) t ∧ atCell t.data (B.dest+i.val) value ∧
      (∀ a, a ≠ B.dest+i.val → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, 7 ≤ r.val → (reg t r).val = (reg s r).val) := by
  let I : Image := ⟨fun j => (reg s j).val, fun a => (s.data[a]?).map Fin.val⟩
  have k0 : I.reg 0 = i.val := cur.1
  have k1 : I.reg 1 = B.count := cur.2.1
  have k2 : I.reg 2 = B.source+B.stride*i.val := cur.2.2.1
  have k3 : I.reg 3 = B.dest+i.val := cur.2.2.2.1
  have k4 : I.reg 4 = B.stride := cur.2.2.2.2.1
  have k5 : I.reg 5 = 1 := cur.2.2.2.2.2
  have k6 : I.reg 6 = value := selected
  have below : B.source + B.stride*(i.val+1) ≤ B.dest :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := i.isLt; omega)) _) B.separated
  have stepBelow : B.source+B.stride*i.val+B.stride ≤ B.dest := by
    rwa [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at below
  have safe : Fits workCap (writeOps bits) I := by
    have room := B.fits
    simp [writeOps, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell, k0, k2, k3, k4, k5]
    have := i.isLt
    omega
  obtain ⟨t, _, ran, _, _, rep⟩ :=
    RamLayoutStraight.run_phase input s (writeOps bits) (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [rep.1]; simp [eval, writeOps, Op.eval, Image.setReg, Image.setCell, k0, k5]
  · rw [rep.1]; exact k1
  · rw [rep.1]
    simp [eval, writeOps, Op.eval, Image.setReg, Image.setCell, k2, k4, Nat.mul_add, Nat.add_assoc]
  · rw [rep.1]
    simp [eval, writeOps, Op.eval, Image.setReg, Image.setCell, k3, k5, Nat.add_assoc]
  · rw [rep.1]; exact k4
  · rw [rep.1]; exact k5
  · unfold atCell
    rw [rep.2]
    simp [eval, writeOps, Op.eval, Image.setReg, Image.setCell, k3, k6]
  · intro a other
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    rw [rep.2]
    change (eval (writeOps bits) I).cell a = I.cell a
    simp [eval, writeOps, Op.eval, Image.setReg, Image.setCell, k3, other]
  · intro r high
    rw [rep.1 r]
    apply RamLayoutStraight.eval_reg_eq
    have elsewhere (j : Fin 15) (low : j.val < 7) : r ≠ j :=
      fun eq => by rw [eq] at high; omega
    simp [writeOps, Op.destination, elsewhere 0 (by decide), elsewhere 2 (by decide),
      elsewhere 3 (by decide)]

def Source (B : Banks workCap) (field neutral : Nat) (value : Fin B.count → Nat)
    (data : Array (Word bits)) : Prop :=
  ∀ i, ∃ kind payload,
    atCell data (B.source+B.stride*i.val) kind ∧ atCell data (B.source+B.stride*i.val+field) payload ∧
    value i = (if kind = 1 then payload else neutral)

private def worker : Phase M :=
  pipelinePhase [select, write]

def scan : Phase M := RamStridedColumn.loop (worker (hi := hi) (hw := hw))

theorem run_scan (input : Input M) (B : Banks workCap)
    (s : State M) (cur : Cursor B 0 s) {field neutral : Nat}
    (word : B.dest+B.count < 2^bits) (fieldFit : field < B.stride)
    (fieldAt : (reg s 7).val = field) (neutralAt : (reg s 8).val = neutral)
    (values : Fin B.count → Nat) (src : Source B field neutral values s.data) :
    ∃ t states, run (scan (hi := hi) (hw := hw)).code input (15*B.count+2) (Phase.initial s) =
        some ⟨t, 15*B.count+2⟩ ∧
      SuccessfulTrace (scan (hi := hi) (hw := hw)).code input (Phase.initial s) states ⟨t, 15*B.count+2⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ j : Fin B.count, atCell t.data (B.dest+j.val) (values j)) ∧
      (∀ a, a < B.dest ∨ B.dest+B.count ≤ a → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, 7 ≤ r.val → (reg t r).val = (reg s r).val) := by
  let controls := fun r : Fin 15 => (reg s r).val
  have below (i : Fin B.count) : B.source+B.stride*i.val+field < B.dest := by
    have bound := Nat.add_le_add_left (Nat.mul_le_mul_left B.stride (show i.val+1 ≤ B.count by omega)) B.source
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at bound
    have separated := B.separated
    omega
  have stable (x y : Array (Word bits)) (frame : ∀ a < B.dest, x[a]? = y[a]?)
      (source : Source B field neutral values x) : Source B field neutral values y := by
    intro i
    obtain ⟨kind, payload, tag, val, exactValue⟩ := source i
    refine ⟨kind, payload, ?_, ?_, exactValue⟩
    · unfold atCell; rw [← frame _ (by have := below i; omega)]; exact tag
    · unfold atCell; rw [← frame _ (below i)]; exact val
  apply RamStridedColumn.run_project input B worker 14 values controls
    (Source B field neutral values) stable ?_ s cur (fun _ _ => rfl) src
  intro a i ready ctrl source
  obtain ⟨kind, payload, tag, val, exactValue⟩ := source i
  have room : B.source+B.stride*i.val+field < workCap := by
    have := below i
    have := B.fits
    omega
  obtain ⟨b, rb, out, keepB, memB⟩ :=
    run_select input a ready.2.2.1 ready.2.2.2.2.2
      ((ctrl 7 (by change 7 ≤ 7; decide)).trans fieldAt) ((ctrl 8 (by change 7 ≤ 8; decide)).trans neutralAt) room tag val
  have next : Cursor B i.val b :=
    ⟨by rw [keepB 0 (by decide)]; exact ready.1,
      by rw [keepB 1 (by decide)]; exact ready.2.1,
      by rw [keepB 2 (by decide)]; exact ready.2.2.1,
      by rw [keepB 3 (by decide)]; exact ready.2.2.2.1,
      by rw [keepB 4 (by decide)]; exact ready.2.2.2.2.1,
      by rw [keepB 5 (by decide)]; exact ready.2.2.2.2.2⟩
  obtain ⟨c, rc, advanced, wrote, frameC, keepC⟩ :=
    run_write input B b i next word (values i) (out.trans exactValue.symm)
  have phases : PhasesRun input [select, write] a (Phase.initial c) (8+(5+1)) :=
    .cons rb (.cons rc .nil)
  obtain ⟨t, _, regs, mem, ran, _, _⟩ := run_pipeline phases
  have same (r : Fin 15) : reg t r = reg c r := by
    change t.regs[r.val]'_ = (Phase.initial c).regs[r.val]'_
    simp only [regs]
    rfl
  simp only [← pipelinePhase_code] at ran
  refine ⟨t, ran, ?_, ?_, ?_, ?_⟩
  · unfold Cursor
    simp only [same]
    exact advanced
  · rw [mem, Phase.initial_data]
    exact wrote
  · intro j outside
    rw [mem, Phase.initial_data, frameC j outside, memB]
  · intro r high
    have neq : r ≠ (6 : Fin 15) := fun eq => by rw [eq] at high; contradiction
    rw [same r, keepC r high, keepB r neq]

end PaperB.StaticLookup.RamIntervalColumn
