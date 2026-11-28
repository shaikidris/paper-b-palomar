module

public import PaperB.RamForestCutoffRowInput

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestProgram.CutoffRowControl

open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram.CutoffTest (commonDepth flag)
open PaperB.RamForestProgram.CutoffRowInput (slot readSlot rowIndex)
open PaperB.RamForestProgram.PredecessorCut (output)
open PaperB.RamForestProgram.Sweep (slPredJ slLoBS slRowLo slRowHi slHiBS sub_val_exact
  step_imm_at step_add15_at step_sub15_at step_storeData_val step_branchLt_true step_branchLt_false)
open PaperB.Machine (Word)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L" => layout bits inputCap workCap hi hw

/-- The row sweep changes only its cursor and its running cutoff. -/
def Frame (before after : State L) : Prop :=
  ∀ a, a ≠ slPredJ → a ≠ slLoBS → after.data[a]? = before.data[a]?

theorem Frame.trans {a b c : State L} (ab : Frame a b) (bc : Frame b c) : Frame a c :=
  fun i hj hm => (bc i hj hm).trans (ab i hj hm)

theorem frame_of_data {a b : State L} (h : b.data = a.data) : Frame a b :=
  fun i _ _ => congrArg (·[i]?) h

private def cursorWord (width : 30 ≤ 2 ^ bits) : Word bits :=
  ⟨slPredJ, Nat.lt_of_lt_of_le (show slPredJ < 30 by decide) width⟩

private def minimumWord (width : 30 ≤ 2 ^ bits) : Word bits :=
  ⟨slLoBS, Nat.lt_of_lt_of_le (show slLoBS < 30 by decide) width⟩

/-- Continue only when the row cursor is strictly before its upper bound. -/
def header (width : 30 ≤ 2 ^ bits) (pc after : Nat) : List (Instr bits 15) :=
  slot width rowIndex slPredJ (by decide) ++ slot width commonDepth slRowHi (by decide) ++
  [.branchLt rowIndex commonDepth (pc + 5) after]

theorem header_length (width : 30 ≤ 2 ^ bits) (pc after : Nat) :
    (header width pc after).length = 5 := rfl

theorem header_nonHalt (width : 30 ≤ 2 ^ bits) (pc after : Nat) :
    (header width pc after).all (@nonHalt bits L) = true := rfl

theorem run_header (input : Input L) {prog : Program L} {s : State L}
    (width : 30 ≤ 2 ^ bits) {pc after j stop : Nat}
    (p : Placed prog pc (header width pc after)) (atPC : s.pc = pc)
    (room : pc + 5 < prog.size) (afterFits : after < prog.size)
    (cursorCell : (s.data[slPredJ]?).map Fin.val = some j)
    (endCell : (s.data[slRowHi]?).map Fin.val = some stop)
    (zero : (reg s registers.zero).val = 0) (one : (reg s registers.one).val = 1) :
    ∃ t, Steps prog input 5 s t ∧ t.pc = (if j < stop then pc + 5 else after) ∧
      (reg t rowIndex).val = j ∧ t.data = s.data ∧
      (reg t registers.zero).val = 0 ∧ (reg t registers.one).val = 1 := by
  have pFirst : Placed prog pc (slot width rowIndex slPredJ (by decide)) :=
    Sweep.placed_append_left (Sweep.placed_append_left p)
  have pSecond : Placed prog (pc + 2) (slot width commonDepth slRowHi (by decide)) :=
    Sweep.placed_append_right (Sweep.placed_append_left p)
  obtain ⟨a, sa, ap, av, am, ar⟩ := readSlot input width (by decide) pFirst atPC (by omega) cursorCell
  obtain ⟨b, ab, bp, bv, bm, br⟩ := readSlot input width (by decide) pSecond ap (by omega)
    (by rw [am]; exact endCell)
  have cursor := (congrArg Fin.val (br rowIndex (by decide) (by decide))).trans av
  have f : prog[b.pc]? = some (.branchLt rowIndex commonDepth (pc + 5) after) := by
    rw [show b.pc = pc + 4 by omega]
    exact p 4 _ rfl
  have branch : ∃ t, step prog input b = some (.next t) ∧
      t.pc = (if j < stop then pc + 5 else after) ∧
      (∀ r, reg t r = reg b r) ∧ t.data = b.data := by
    by_cases test : j < stop
    · rw [ite_eq_left test]
      exact step_branchLt_true (input := input) f (by rwa [cursor, bv]) room
    · rw [ite_eq_right test]
      exact step_branchLt_false (input := input) f (by rw [cursor, bv]; omega) afterFits
  obtain ⟨t, bt, tp, tr, tm⟩ := branch
  refine ⟨t, sa.append (ab.append (.cons bt (.zero t))), tp,
    (congrArg Fin.val (tr rowIndex)).trans cursor, tm.trans (bm.trans am), ?_, ?_⟩
  · exact (congrArg Fin.val ((tr registers.zero).trans
      ((br registers.zero (by decide) (by decide)).trans
        (ar registers.zero (by decide) (by decide))))).trans zero
  · exact (congrArg Fin.val ((tr registers.one).trans
      ((br registers.one (by decide) (by decide)).trans
        (ar registers.one (by decide) (by decide))))).trans one

/-- Lower the running minimum if needed, then advance the cursor by one. -/
def advance (width : 30 ≤ 2 ^ bits) (pc loop : Nat) : List (Instr bits 15) :=
  slot width commonDepth slLoBS (by decide) ++
  [.branchLt output commonDepth (pc + 3) (pc + 4), .storeData flag output] ++
  slot width rowIndex slPredJ (by decide) ++
  [.add rowIndex rowIndex registers.one, .storeData flag rowIndex, .goto loop]

theorem advance_length (width : 30 ≤ 2 ^ bits) (pc loop : Nat) :
    (advance width pc loop).length = 9 := rfl

theorem advance_nonHalt (width : 30 ≤ 2 ^ bits) (pc loop : Nat) :
    (advance width pc loop).all (@nonHalt bits L) = true := rfl

private theorem run_minimum (input : Input L) {prog : Program L} {s : State L}
    (width : 30 ≤ 2 ^ bits) {pc loop cut acc : Nat}
    (p : Placed prog pc (advance width pc loop)) (atPC : s.pc = pc)
    (room : pc + 8 < prog.size) (scratch : slLoBS < workCap)
    (minCell : (s.data[slLoBS]?).map Fin.val = some acc)
    (cutVal : (reg s output).val = cut) :
    ∃ t k, k ≤ 4 ∧ Steps prog input k s t ∧ t.pc = pc + 4 ∧
      (t.data[slLoBS]?).map Fin.val = some (min acc cut) ∧
      (∀ a, a ≠ slLoBS → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, r ≠ flag → r ≠ commonDepth → reg t r = reg s r) := by
  have f (i : Nat) (op : Instr bits 15) (h : (advance width pc loop)[i]? = some op) :=
    p i op h
  have f0 : prog[s.pc]? = some (.imm flag (minimumWord width)) := by rw [atPC, ← Nat.add_zero pc]; exact f 0 _ rfl
  obtain ⟨a, sa, ap, av, ar, am⟩ := step_imm_at (input := input) f0 (by omega)
  have f1 : prog[a.pc]? = some (.loadData commonDepth flag) := by
    rw [show a.pc = pc + 1 by omega]
    exact f 1 _ rfl
  have flagA : (reg a flag).val = slLoBS := congrArg Fin.val av
  obtain ⟨b, ab, bp, bv, br, bm⟩ := Sweep.step_loadData_reg (input := input) f1 (by omega)
    (by rw [flagA]; exact scratch) (by rw [am, flagA]; exact minCell)
  have regB (r : Fin 15) (hf : r ≠ flag) (hd : r ≠ commonDepth) : reg b r = reg s r :=
    (br r hd).trans (ar r hf)
  have cutB := (congrArg Fin.val (regB output (by decide) (by decide))).trans cutVal
  have branch : prog[b.pc]? = some (.branchLt output commonDepth (pc + 3) (pc + 4)) := by
    rw [show b.pc = pc + 2 by omega]
    exact f 2 _ rfl
  by_cases lt : cut < acc
  · obtain ⟨c, bc, cp, cr, cm⟩ := step_branchLt_true (input := input) branch (by rwa [cutB, bv]) (by omega)
    have addr : (reg c flag).val = slLoBS :=
      (congrArg Fin.val ((cr flag).trans (br flag (by decide)))).trans flagA
    have f3 : prog[c.pc]? = some (.storeData flag output) := by rw [cp]; exact f 3 _ rfl
    obtain ⟨t, ct, tp, tv, tm, tr⟩ := step_storeData_val (input := input) f3 (by omega)
      (by rw [addr]; exact scratch)
    rw [addr, congrArg Fin.val (cr output), cutB] at tv
    refine ⟨t, 4, by decide, .cons sa (.cons ab (.cons bc (.cons ct (.zero t)))), by omega, ?_,

      fun i ne => (tm i (by rwa [addr])).trans (congrArg (·[i]?) (cm.trans (bm.trans am))),
      fun r hf hd => (tr r).trans ((cr r).trans (regB r hf hd))⟩
    rw [Nat.min_eq_right (Nat.le_of_lt lt)]
    exact tv
  · obtain ⟨t, bt, tp, tr, tm⟩ := step_branchLt_false (input := input) branch
      (by rw [cutB, bv]; omega) (by omega)
    have mem := tm.trans (bm.trans am)
    exact ⟨t, 3, by decide, .cons sa (.cons ab (.cons bt (.zero t))), tp,
      by rw [mem, Nat.min_eq_left (Nat.le_of_not_gt lt)]; exact minCell,
      fun i _ => congrArg (·[i]?) mem, fun r hf hd => (tr r).trans (regB r hf hd)⟩

/-- Return to the row header with the updated cursor and cutoff. Both
branches use the caller's arena and preserve every other data word. -/
theorem run_advance (input : Input L) {prog : Program L} {s : State L}
    (width : 30 ≤ 2 ^ bits) {pc loop cut acc j : Nat}
    (p : Placed prog pc (advance width pc loop)) (atPC : s.pc = pc)
    (room : pc + 8 < prog.size) (loopFits : loop < prog.size)
    (scratch : slPredJ < workCap) (indexFits : j + 1 < 2 ^ bits)
    (minCell : (s.data[slLoBS]?).map Fin.val = some acc)
    (cursorCell : (s.data[slPredJ]?).map Fin.val = some j)
    (cutVal : (reg s output).val = cut)
    (zero : (reg s registers.zero).val = 0) (one : (reg s registers.one).val = 1) :
    ∃ t k, k ≤ 9 ∧ Steps prog input k s t ∧ t.pc = loop ∧
      (t.data[slPredJ]?).map Fin.val = some (j + 1) ∧
      (t.data[slLoBS]?).map Fin.val = some (min acc cut) ∧
      (reg t registers.zero).val = 0 ∧ (reg t registers.one).val = 1 ∧ Frame s t := by
  have minFits : slLoBS < workCap :=
    Nat.lt_trans (show slLoBS < slPredJ by decide) scratch
  obtain ⟨a, k, ka, sa, ap, av, am, ar⟩ :=
    run_minimum input width p atPC room minFits minCell cutVal
  have f (i : Nat) (op : Instr bits 15) (h : (advance width pc loop)[i]? = some op) :=
    p i op h
  have f4 : prog[a.pc]? = some (.imm flag (cursorWord width)) := by rw [ap]; exact f 4 _ rfl
  obtain ⟨b, ab, bp, bv, br, bm⟩ := step_imm_at (input := input) f4 (by omega)
  have addrB : (reg b flag).val = slPredJ := congrArg Fin.val bv
  have f5 : prog[b.pc]? = some (.loadData rowIndex flag) := by
    rw [show b.pc = pc + 5 by omega]
    exact f 5 _ rfl
  obtain ⟨c, bc, cp, cv, cr, cm⟩ := Sweep.step_loadData_reg (input := input) f5 (by omega)
    (by rw [addrB]; exact scratch)
    (by rw [addrB, bm, am slPredJ (by decide)]; exact cursorCell)
  have frameC (r : Fin 15) (hj : r ≠ rowIndex) (hf : r ≠ flag) (hd : r ≠ commonDepth) :
      reg c r = reg s r := (cr r hj).trans ((br r hf).trans (ar r hf hd))
  have oneC := (congrArg Fin.val (frameC registers.one (by decide) (by decide) (by decide))).trans one
  have f6 : prog[c.pc]? = some (.add rowIndex rowIndex registers.one) := by
    rw [show c.pc = pc + 6 by omega]
    exact f 6 _ rfl
  obtain ⟨d, cd, dp, dv, dr, dm⟩ := step_add15_at (input := input) f6 (by omega)
  have cursorD : (reg d rowIndex).val = j + 1 := by
    rw [dv, PaperB.WordOps.add_no_wrap _ _ (by rwa [cv, oneC]), cv, oneC]
  have addrD : (reg d flag).val = slPredJ :=
    (congrArg Fin.val ((dr flag (by decide)).trans (cr flag (by decide)))).trans addrB
  have f7 : prog[d.pc]? = some (.storeData flag rowIndex) := by
    rw [show d.pc = pc + 7 by omega]
    exact f 7 _ rfl
  obtain ⟨e, de, ep, ev, em, er⟩ := step_storeData_val (input := input) f7 (by omega)
    (by rw [addrD]; exact scratch)
  have f8 : prog[e.pc]? = some (.goto loop) := by
    rw [show e.pc = pc + 8 by omega]
    exact f 8 _ rfl
  let t := {e with pc := loop}
  have et : step prog input e = some (.next t) := step_goto_at (input := input) f8 loopFits
  have exec := sa.append (.cons ab (.cons bc (.cons cd (.cons de (.cons et (.zero t))))))
  rw [addrD, cursorD] at ev
  have baseMem := dm.trans (cm.trans bm)
  refine ⟨t, k + 5, by omega, exec, rfl, ev, ?_, ?_, ?_, ?_⟩
  · change (e.data[slLoBS]?).map Fin.val = _
    rw [em slLoBS (by rw [addrD]; decide), baseMem]
    exact av
  · exact (congrArg Fin.val ((er registers.zero).trans ((dr registers.zero (by decide)).trans
      (frameC registers.zero (by decide) (by decide) (by decide))))).trans zero
  · exact (congrArg Fin.val ((er registers.one).trans ((dr registers.one (by decide)).trans
      (frameC registers.one (by decide) (by decide) (by decide))))).trans one
  · intro w hj hm
    change e.data[w]? = s.data[w]?
    rw [em w (by rwa [addrD]), baseMem]
    exact am w hm

/-- Seed the cursor from the old scan's row start. That scan also
records the candidate depth plus one in its upper-bound word. -/
def initCode (width : 30 ≤ 2 ^ bits) : List (Instr bits 15) :=
  slot width rowIndex slRowLo (by decide) ++
  ([.imm flag (cursorWord width), .storeData flag rowIndex] ++
    (slot width commonDepth slHiBS (by decide) ++
     [.sub commonDepth commonDepth registers.one, .imm flag (minimumWord width),
      .storeData flag commonDepth]))

theorem initialize_length (width : 30 ≤ 2 ^ bits) : (initCode width).length = 9 := rfl

theorem initialize_nonHalt (width : 30 ≤ 2 ^ bits) :
    (initCode width).all (@nonHalt bits L) = true := rfl

theorem run_initialize (input : Input L) {prog : Program L} {s : State L}
    (width : 30 ≤ 2 ^ bits) {pc first depth : Nat}
    (p : Placed prog pc (initCode width)) (atPC : s.pc = pc)
    (room : pc + 9 < prog.size) (scratch : slPredJ < workCap)
    (lo : (s.data[slRowLo]?).map Fin.val = some first)
    (depthCell : (s.data[slHiBS]?).map Fin.val = some (depth + 1))
    (zero : (reg s registers.zero).val = 0) (one : (reg s registers.one).val = 1) :
    ∃ t, Steps prog input 9 s t ∧ t.pc = pc + 9 ∧
      (t.data[slPredJ]?).map Fin.val = some first ∧
      (t.data[slLoBS]?).map Fin.val = some depth ∧
      (reg t registers.zero).val = 0 ∧ (reg t registers.one).val = 1 ∧ Frame s t := by
  have pr := Sweep.placed_append_right p
  have pDepth : Placed prog (pc + 4) (slot width commonDepth slHiBS (by decide)) :=
    Sweep.placed_append_left (Sweep.placed_append_right pr)
  have fetch (i : Nat) (op : Instr bits 15) (h : (initCode width)[i]? = some op) :=
    p i op h
  obtain ⟨a, sa, ap, av, am, ar⟩ := readSlot input width (by decide)
    (Sweep.placed_append_left p) atPC (by omega) lo
  have f2 : prog[a.pc]? = some (.imm flag (cursorWord width)) := by rw [ap]; exact fetch 2 _ rfl
  obtain ⟨b, ab, bp, bv, br, bm⟩ := step_imm_at (input := input) f2 (by omega)
  have bAddr : (reg b flag).val = slPredJ := congrArg Fin.val bv
  have f3 : prog[b.pc]? = some (.storeData flag rowIndex) := by
    rw [show b.pc = pc + 3 by omega]
    exact fetch 3 _ rfl
  obtain ⟨c, bc, cp, cv, cm, cr⟩ := step_storeData_val (input := input) f3 (by omega)
    (by rw [bAddr]; exact scratch)
  have cCursor : (c.data[slPredJ]?).map Fin.val = some first := by
    rw [bAddr, br rowIndex (by decide), av] at cv
    exact cv
  have frameC : Frame s c := fun w hw' _ =>
    (cm w (by rwa [bAddr])).trans (congrArg (·[w]?) (bm.trans am))
  obtain ⟨d, cd, dp, dv, dm, dr⟩ := readSlot input width (s := c) (n := depth + 1) (by decide) pDepth (by omega) (by omega)
    (by rw [frameC _ (by decide) (by decide)]; exact depthCell)
  have dKeep (r : Fin 15) (hj : r ≠ rowIndex) (hf : r ≠ flag) (hd : r ≠ commonDepth) :
      reg d r = reg s r :=
    (dr r hd hf).trans ((cr r).trans ((br r hf).trans (ar r hj hf)))
  have dOne := (congrArg Fin.val (dKeep registers.one (by decide) (by decide) (by decide))).trans one
  have f6 : prog[d.pc]? = some (.sub commonDepth commonDepth registers.one) := by
    rw [show d.pc = pc + 6 by omega]
    exact fetch 6 _ rfl
  obtain ⟨e, de, ep, ev, er, em⟩ := step_sub15_at (input := input) f6 (by omega)
  have oneLe : (reg d registers.one).val ≤ (reg d commonDepth).val := by
    rw [dOne, dv]
    omega
  have eDepth : (reg e commonDepth).val = depth := by
    rw [ev, sub_val_exact oneLe, dv, dOne]
    omega
  have f7 : prog[e.pc]? = some (.imm flag (minimumWord width)) := by
    rw [show e.pc = pc + 7 by omega]
    exact fetch 7 _ rfl
  obtain ⟨f, ef, fp, fv, fr, fm⟩ := step_imm_at (input := input) f7 (by omega)
  have fAddr : (reg f flag).val = slLoBS := congrArg Fin.val fv
  have f8 : prog[f.pc]? = some (.storeData flag commonDepth) := by
    rw [show f.pc = pc + 8 by omega]
    exact fetch 8 _ rfl
  obtain ⟨t, ft, tp, tv, tm, tr⟩ := step_storeData_val (input := input) f8 (by omega)
    (by rw [fAddr]; exact Nat.lt_trans (show slLoBS < slPredJ by decide) scratch)
  have run := sa.append (Steps.cons ab (Steps.cons bc
    (cd.append (Steps.cons de (Steps.cons ef (Steps.cons ft (.zero t)))))))
  have dataF := fm.trans (em.trans dm)
  have zeroT := (congrArg Fin.val ((tr registers.zero).trans ((fr registers.zero (by decide)).trans
    ((er registers.zero (by decide)).trans (dKeep registers.zero (by decide) (by decide) (by decide)))))).trans zero
  have oneT := (congrArg Fin.val ((tr registers.one).trans ((fr registers.one (by decide)).trans
    (er registers.one (by decide))))).trans dOne
  rw [fAddr, fr commonDepth (by decide), eDepth] at tv
  exact ⟨t, run, by omega, by rw [tm slPredJ (by rw [fAddr]; decide), dataF]; exact cCursor,
    tv, zeroT, oneT, fun w hj hm =>
      (tm w (by rwa [fAddr])).trans ((congrArg (·[w]?) dataF).trans (frameC w hj hm))⟩

end PaperB.RamForestProgram.CutoffRowControl
