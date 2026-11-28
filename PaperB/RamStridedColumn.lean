module

public import PaperB.RamLayoutStraight
public import PaperB.RamForestPhaseLink
public import PaperB.RamLadderOffer

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamStridedColumn

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

structure Banks (cap : Nat) where
  count : Nat
  source : Nat
  stride : Nat
  dest : Nat
  separated : source + stride*count ≤ dest
  positive : 0 < stride
  fits : dest + count ≤ cap

def Source (B : Banks workCap) (value : Fin B.count → Nat) (data : Array (Word bits)) : Prop :=
  ∀ i, atCell data (B.source + B.stride*i.val) (value i)

def Cursor (B : Banks workCap) (i : Nat) (s : State M) : Prop :=
  (reg s 0).val = i ∧ (reg s 1).val = B.count ∧
  (reg s 2).val = B.source+B.stride*i ∧ (reg s 3).val = B.dest+i ∧
  (reg s 4).val = B.stride ∧ (reg s 5).val = 1

private def ops (bits : Nat) : List (Op bits) :=
  [.read 6 2, .store 3 6, .add 2 2 4, .add 3 3 5, .add 0 0 5]

private def worker : Phase M := RamLayoutStraight.phase (ops bits)

private def stopPC (row : Phase M) : Nat := 1+row.code.size

private def loopCode (row : Phase M) : Program M :=
  #[.branchLt 0 1 1 (stopPC row)] ++ row.code.map (mapHaltToGoto 1 0) ++ #[.halt]

private theorem loopSize (row : Phase M) : (loopCode row).size = stopPC row+1 := by
  simp [loopCode, stopPC, Nat.add_assoc]

private theorem fetchGuard (row : Phase M) :
    (loopCode row)[0]? = some (.branchLt 0 1 1 (stopPC row)) := by
  unfold loopCode
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by decide : 0 < 1)]
  rfl

private theorem fetchStop (row : Phase M) : (loopCode row)[stopPC row]? = some .halt := by
  unfold loopCode
  rw [Array.getElem?_append_right (by simp [stopPC]), Array.size_append, Array.size_map]
  change (#[Instr.halt] : Array (Instr bits 15))[stopPC row-(1+row.code.size)]? = _
  rw [stopPC, Nat.sub_self]
  rfl

private theorem placed (row : Phase M) (j : Nat) (op : Instr bits 15)
    (h : row.code[j]? = some op) :
    (loopCode row)[1+j]? = some (mapHaltToGoto 1 0 op) := by
  have fit := (Array.getElem?_eq_some_iff.mp h).1
  unfold loopCode
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by change 1 ≤ 1+j; omega)]
  rw [show (#[Instr.branchLt 0 1 1 (stopPC row)] : Array (Instr bits 15)).size = 1 from rfl,
    Nat.add_sub_cancel_left, Array.getElem?_map, h]
  rfl

/-- Repeat a verified row decoder with one guard per row and a final halt. -/
def loop (row : Phase M) : Phase M :=
  Phase.ofLast (loopCode row) (stopPC row) (loopSize row) (fetchStop row) (by
    let front : Program M := #[.branchLt 0 1 1 (stopPC row)] ++ row.code.map (mapHaltToGoto 1 0)
    have take : front.toList.length = stopPC row := by simp [front, stopPC, Nat.add_comm]
    change ((front ++ #[Instr.halt]).toList.take (stopPC row)).all _ = true
    rw [Array.toList_append, ← take, List.take_left]
    unfold front
    rw [Array.toList_append, List.all_append]
    change (true && _) = true
    rw [Bool.true_and]
    apply List.all_eq_true.mpr
    intro op mem
    rw [Array.toList_map] at mem
    obtain ⟨raw, _, rfl⟩ := List.mem_map.mp mem
    exact nonHalt_mapHaltToGoto 1 0 raw)

def scan : Phase M := loop (worker (hi := hi) (hw := hw))

private theorem run_worker (input : Input M) (B : Banks workCap)
    {s : State M} {i : Nat} (hit : i < B.count) (cur : Cursor B i s)
    (word : B.dest+B.count < 2 ^ bits) (values : Fin B.count → Nat)
    (src : Source B values s.data) :
    ∃ t, run (worker (hi := hi) (hw := hw)).code input 6 (Phase.initial s) = some ⟨t, 6⟩ ∧
      Cursor B (i+1) t ∧ atCell t.data (B.dest+i) (values ⟨i, hit⟩) ∧
      (∀ a, a ≠ B.dest+i → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, 7 ≤ r.val → (reg t r).val = (reg s r).val) := by
  let I : Image := ⟨fun j => (reg s j).val, fun a => (s.data[a]?).map Fin.val⟩
  have k0 : I.reg 0 = i := cur.1
  have k1 : I.reg 1 = B.count := cur.2.1
  have k2 : I.reg 2 = B.source+B.stride*i := cur.2.2.1
  have k3 : I.reg 3 = B.dest+i := cur.2.2.2.1
  have k4 : I.reg 4 = B.stride := cur.2.2.2.2.1
  have k5 : I.reg 5 = 1 := cur.2.2.2.2.2
  have get : I.cell (B.source+B.stride*i) = some (values ⟨i, hit⟩) := src ⟨i, hit⟩
  have below : B.source + B.stride*(i+1) ≤ B.dest :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : i+1 ≤ B.count)) _) B.separated
  have stepBelow : B.source+B.stride*i+B.stride ≤ B.dest := by
    rwa [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at below
  have safe : Fits workCap (ops bits) I := by
    have room := B.fits
    simp [ops, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell, k0, k2, k3, k4, k5, get]
    omega
  obtain ⟨t, _, ran, _, _, rep⟩ :=
    RamLayoutStraight.run_phase input s (ops bits) (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [rep.1]; simp [eval, ops, Op.eval, Image.setReg, Image.setCell, k0, k5]
  · rw [rep.1]; exact k1
  · rw [rep.1]
    simp [eval, ops, Op.eval, Image.setReg, Image.setCell, k2, k4, Nat.mul_add, Nat.add_assoc]
  · rw [rep.1]
    simp [eval, ops, Op.eval, Image.setReg, Image.setCell, k3, k5, Nat.add_assoc]
  · rw [rep.1]; exact k4
  · rw [rep.1]; exact k5
  · unfold atCell
    rw [rep.2]
    simp [eval, ops, Op.eval, Image.setReg, Image.setCell, k2, k3, get]
  · intro a other
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    rw [rep.2]
    change (eval (ops bits) I).cell a = I.cell a
    simp [eval, ops, Op.eval, Image.setReg, Image.setCell, k3, other]
  · intro r high
    rw [rep.1 r]
    apply RamLayoutStraight.eval_reg_eq
    have elsewhere : r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 6 := by
      constructor
      · intro eq; subst r; contradiction
      constructor
      · intro eq; subst r; contradiction
      constructor
      · intro eq; subst r; contradiction
      · intro eq; subst r; contradiction
    simp [ops, Op.destination, elsewhere.1, elsewhere.2.1, elsewhere.2.2.1, elsewhere.2.2.2]

def Controls (s : State M) (values : Fin 15 → Nat) : Prop :=
  ∀ r, 7 ≤ r.val → (reg s r).val = values r

private theorem run_loop (input : Input M) (B : Banks workCap) (row : Phase M) (cost : Nat)
    (values : Fin B.count → Nat) (control : Fin 15 → Nat)
    (source : Array (Word bits) → Prop)
    (stable : ∀ x y, (∀ a < B.dest, x[a]? = y[a]?) → source x → source y)
    (workerRun : ∀ (s : State M) (i : Fin B.count), Cursor B i.val s →
      Controls s control → source s.data → ∃ t,
        run row.code input cost (Phase.initial s) = some ⟨t, cost⟩ ∧ Cursor B (i.val+1) t ∧
        atCell t.data (B.dest+i.val) (values i) ∧
        (∀ a, a ≠ B.dest+i.val → t.data[a]? = s.data[a]?) ∧
        (∀ r : Fin 15, 7 ≤ r.val → (reg t r).val = (reg s r).val))
    (left : Nat) {i : Nat} {s : State M} (counted : i+left = B.count)
    (pc : s.pc = 0) (cur : Cursor B i s) (ctrl : Controls s control) (src : source s.data)
    (done : ∀ j : Fin B.count, j.val < i → atCell s.data (B.dest+j.val) (values j)) :
    ∃ t, run (loopCode row) input ((cost+1)*left+2) s = some ⟨t, (cost+1)*left+2⟩ ∧
      (∀ j : Fin B.count, atCell t.data (B.dest+j.val) (values j)) ∧
      (∀ a, a < B.dest+i ∨ B.dest+B.count ≤ a → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, 7 ≤ r.val → (reg t r).val = (reg s r).val) := by
  induction left generalizing i s with
  | zero =>
    obtain ⟨t, guard, atHalt, keep, mem⟩ :=
      step_branchLt_false (input := input) (code := loopCode row) (s := s)
        (x := 0) (y := 1) (yesPC := 1) (noPC := stopPC row)
        (by rw [pc]; exact fetchGuard row) (by rw [cur.1, cur.2.1]; omega) (by rw [loopSize]; omega)
    have halt := step_halt_at (code := loopCode row) (input := input) (s := t) (by rw [atHalt]; exact fetchStop row)
    exact ⟨t, (Steps.cons guard (.zero _)).halts halt,
      fun j => by rw [mem]; exact done j (by have := j.isLt; omega),
      fun _ _ => by rw [mem], fun r _ => congrArg Fin.val (keep r)⟩
  | succ left ih =>
    have inside : i < B.count := by omega
    obtain ⟨aState, guard, after, same, mem⟩ :=
      step_branchLt_true (input := input) (code := loopCode row) (s := s)
        (x := 0) (y := 1) (yesPC := 1) (noPC := stopPC row)
        (by rw [pc]; exact fetchGuard row) (by rw [cur.1, cur.2.1]; exact inside) (by rw [loopSize]; unfold stopPC; omega)
    have ready : Cursor B i aState := by
      unfold Cursor
      simp only [same]
      exact cur
    obtain ⟨b, rb, curB, rowB, frameB, keepB⟩ :=
      workerRun aState ⟨i, inside⟩ ready
        (fun r hr => by rw [same r]; exact ctrl r hr) (by rw [mem]; exact src)
    change ∀ a, a ≠ B.dest+i → b.data[a]? = aState.data[a]? at frameB
    let b0 : State M := {b with pc := 0}
    have body : Steps (loopCode row) input cost (relocateStatePC 1 (Phase.initial aState)) b0 :=
      linked_return_of_halt_map rb (placed row) (by rw [loopSize]; omega)
    have start : relocateStatePC 1 (Phase.initial aState) = aState := by
      change {aState with pc := 1} = aState
      rw [← after]
    rw [start] at body
    have sourceUnchanged : source b0.data := by
      apply stable s.data b0.data ?_ src
      intro addr inside
      rw [show b0.data = b.data from rfl, frameB _ (by omega), mem]
    have controlKept : Controls b0 control := by
      intro r high
      change (reg b r).val = control r
      rw [keepB r high, same r]
      exact ctrl r high
    have previous (j : Fin B.count) (past : j.val < i+1) :
        atCell b0.data (B.dest+j.val) (values j) := by
      by_cases eq : j.val = i
      · have atRow : j = ⟨i, inside⟩ := Fin.ext eq
        subst j
        exact rowB
      · unfold atCell
        rw [show b0.data = b.data from rfl, frameB _ (by omega), mem]
        exact done j (by omega)
    obtain ⟨t, ran, filled, frame, keepC⟩ :=
      ih (i := i+1) (s := b0) (by omega) rfl curB controlKept sourceUnchanged previous
    have exec := ((Steps.cons guard (.zero _)).append body).thenRun ran
    refine ⟨t, ?_, filled, ?_, ?_⟩
    · rw [show (cost+1)*(left+1)+2 = (1+cost)+((cost+1)*left+2) by rw [Nat.mul_succ]; omega]
      exact exec
    · intro a outside
      rw [frame a (by omega), show b0.data = b.data from rfl, frameB a (by omega), mem]
    · intro r high
      rw [keepC r high]
      change (reg b r).val = (reg s r).val
      rw [keepB r high, same r]

theorem run_project (input : Input M) (B : Banks workCap) (row : Phase M) (cost : Nat)
    (values : Fin B.count → Nat) (control : Fin 15 → Nat)
    (source : Array (Word bits) → Prop)
    (stable : ∀ x y, (∀ a < B.dest, x[a]? = y[a]?) → source x → source y)
    (workerRun : ∀ (s : State M) (i : Fin B.count), Cursor B i.val s →
      Controls s control → source s.data → ∃ t,
        run row.code input cost (Phase.initial s) = some ⟨t, cost⟩ ∧ Cursor B (i.val+1) t ∧
        atCell t.data (B.dest+i.val) (values i) ∧
        (∀ a, a ≠ B.dest+i.val → t.data[a]? = s.data[a]?) ∧
        (∀ r : Fin 15, 7 ≤ r.val → (reg t r).val = (reg s r).val))
    (s : State M) (cur : Cursor B 0 s) (ctrl : Controls s control) (src : source s.data) :
    ∃ t states, run (loop row).code input ((cost+1)*B.count+2) (Phase.initial s) =
        some ⟨t, (cost+1)*B.count+2⟩ ∧
      SuccessfulTrace (loop row).code input (Phase.initial s) states ⟨t, (cost+1)*B.count+2⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ j : Fin B.count, atCell t.data (B.dest+j.val) (values j)) ∧
      (∀ a, a < B.dest ∨ B.dest+B.count ≤ a → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, 7 ≤ r.val → (reg t r).val = (reg s r).val) := by
  obtain ⟨t, ran, words, frame, keep⟩ :=
    run_loop input B row cost values control source stable workerRun B.count (i := 0)
      (s := Phase.initial s) (by omega) rfl cur ctrl src
      (fun j impossible => False.elim (Nat.not_lt_zero j.val impossible))
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  refine ⟨t, states, ran, trace, trace.peak_eq, words, ?_, keep⟩
  intro a outside
  exact frame a (by omega)

/-- Project one field of every fixed-width record to a dense column.
The output follows the source rows, so each load still sees the
original field. -/
theorem run_scan (input : Input M) (B : Banks workCap)
    (word : B.dest+B.count < 2 ^ bits) (values : Fin B.count → Nat)
    (s : State M) (cur : Cursor B 0 s) (src : Source B values s.data) :
    ∃ t states, run (scan (hi := hi) (hw := hw)).code input (7*B.count+2) (Phase.initial s) =
        some ⟨t, 7*B.count+2⟩ ∧
      SuccessfulTrace (scan (hi := hi) (hw := hw)).code input (Phase.initial s) states ⟨t, 7*B.count+2⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ j : Fin B.count, atCell t.data (B.dest+j.val) (values j)) ∧
      (∀ a, a < B.dest ∨ B.dest+B.count ≤ a → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, 7 ≤ r.val → (reg t r).val = (reg s r).val) := by
  have stable (x y : Array (Word bits)) (before : ∀ a < B.dest, x[a]? = y[a]?)
      (srcX : Source B values x) : Source B values y := by
    intro i
    have bound := Nat.add_le_add_left (Nat.mul_le_mul_left B.stride (show i.val+1 ≤ B.count by omega)) B.source
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at bound
    unfold atCell
    rw [← before _ (by have := B.positive; have := B.separated; omega)]
    exact srcX i
  exact run_project input B worker 6 values (fun r => (reg s r).val) (Source B values) stable
    (fun t i ready _ cells => run_worker input B i.isLt ready word values cells)
    s cur (fun _ _ => rfl) src

end PaperB.StaticLookup.RamStridedColumn
