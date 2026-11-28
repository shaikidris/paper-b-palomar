module

public import PaperB.RamOccurrenceReadNative

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace PaperB.StaticLookup.Occurrence.RamPairTape

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamDropControl (Board)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (memory_eq regEq)
open RamLayoutStraight (Op Image Fits eval eval_reg_eq)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- Eleven words next to the reusable twelve-word board. -/
structure Tape (B : Board bits workCap) where
  fits : B.base.val+23 ≤ workCap

variable {B : Board bits workCap}

def Tape.start (_ : Tape B) : Nat := B.base.val+12

def Tape.Outside (_ : Tape B) (i : Nat) : Prop :=
  i < B.base.val ∨ B.base.val+23 ≤ i

def Tape.Separate (_ : Tape B) (start length : Nat) : Prop :=
  start+length ≤ B.base.val ∨ B.base.val+23 ≤ start

def Tape.Frame (T : Tape B) (old new : Array (Word bits)) : Prop :=
  ∀ i, T.Outside i → new[i]? = old[i]?

def Tape.SuffixFrame (T : Tape B) (old new : Array (Word bits)) : Prop :=
  ∀ i, i < T.start ∨ T.start+11 ≤ i → new[i]? = old[i]?

theorem Tape.Separate.outside {T : Tape B} {start length i : Nat}
    (sep : T.Separate start length) (inside : i < length) : T.Outside (start+i) := by
  rcases sep with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem Tape.Frame.trans {T : Tape B} {a b c : Array (Word bits)}
    (ab : T.Frame a b) (bc : T.Frame b c) : T.Frame a c :=
  fun i outside => (bc i outside).trans (ab i outside)

theorem Tape.ofBoard {T : Tape B} {a b : Array (Word bits)} (f : B.Frame a b) :
    T.Frame a b := by
  intro i h
  apply f
  rcases h with before | after
  · exact .inl before
  · exact .inr (by omega)

theorem Tape.ofSuffix {T : Tape B} {a b : Array (Word bits)} (f : T.SuffixFrame a b) :
    T.Frame a b := by
  intro i h
  apply f
  rcases h with before | after
  · exact .inl (by change i < B.base.val+12; omega)
  · exact .inr (by change B.base.val+12+11 ≤ i; omega)

theorem cell_eq {a b : Array (Word bits)} {i v : Nat} (eq : b[i]? = a[i]?)
    (old : atCell a i v) : atCell b i v := by
  unfold atCell at *
  rw [eq]
  exact old

theorem cell_board {T : Tape B} {a b : Array (Word bits)} (frame : B.Frame a b)
    {k v : Nat} (old : atCell a (T.start+k) v) : atCell b (T.start+k) v :=
  cell_eq (frame _ (.inr (Nat.le_add_right _ _))) old

/-- Words from the query and quotient directory that must survive the
drop decoder and the first endpoint read. -/
structure Args where
  first : Nat
  last : Nat
  leftName : Nat
  rightName : Nat
  baseRow : Nat
  top : Nat
  leftKeys : Nat
  directory : Nat

def Args.ofState (s : State M) : Args :=
  ⟨(image s).reg 10, (image s).reg 11, (image s).reg 0, (image s).reg 1,
   (image s).reg 2, (image s).reg 3, (image s).reg 4, (image s).reg 5⟩

structure Saved (T : Tape B) (data : Array (Word bits)) (args : Args) : Prop where
  first : atCell data T.start args.first
  last : atCell data (T.start+1) args.last
  leftName : atCell data (T.start+2) args.leftName
  rightName : atCell data (T.start+3) args.rightName
  baseRow : atCell data (T.start+4) args.baseRow
  top : atCell data (T.start+5) args.top
  leftKeys : atCell data (T.start+6) args.leftKeys
  directory : atCell data (T.start+7) args.directory

theorem Saved.keepFirst {T : Tape B} {a b : Array (Word bits)} {args : Args}
    (saved : Saved T a args) (frame : ∀ k < 8, b[T.start+k]? = a[T.start+k]?) :
    Saved T b args :=
  ⟨cell_eq (frame 0 (by decide)) saved.first, cell_eq (frame 1 (by decide)) saved.last,
   cell_eq (frame 2 (by decide)) saved.leftName, cell_eq (frame 3 (by decide)) saved.rightName,
   cell_eq (frame 4 (by decide)) saved.baseRow, cell_eq (frame 5 (by decide)) saved.top,
   cell_eq (frame 6 (by decide)) saved.leftKeys, cell_eq (frame 7 (by decide)) saved.directory⟩

theorem Saved.keep {T : Tape B} {a b : Array (Word bits)} {args : Args}
    (saved : Saved T a args) (frame : B.Frame a b) : Saved T b args :=
  ⟨cell_board (T := T) (k := 0) frame saved.first, cell_board (T := T) frame saved.last, cell_board (T := T) frame saved.leftName,
    cell_board (T := T) frame saved.rightName, cell_board (T := T) frame saved.baseRow,
    cell_board (T := T) frame saved.top, cell_board (T := T) frame saved.leftKeys, cell_board (T := T) frame saved.directory⟩

structure Call (side : Bool) (args : Args) (decoded : Nat) (s : State M) : Prop where
  word : (image s).reg 0 = decoded
  row : (image s).reg 2 = args.last
  name : (image s).reg 3 = if side then args.rightName else args.leftName
  keys : (image s).reg 4 = args.leftKeys
  zero : (image s).reg 5 = 0
  site : (image s).reg 10 = 4*args.first+(if side then 2 else 1)
  top : (image s).reg 8 = args.top
  dir : (image s).reg 9 = args.directory
  baseRow : (image s).reg 13 = args.baseRow

private def field (T : Tape B) (word : workCap < 2 ^ bits)
    (k : Nat) (offset : k < 11) : Word bits :=
  ⟨T.start+k, Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left offset _) T.fits) word⟩

private def store (T : Tape B) (word : workCap < 2 ^ bits)
    (k : Nat) (offset : k < 11) (r : Fin 15) : List (Op bits) :=
  [.constant 14 (field T word k offset), .store 14 r]

private def load (T : Tape B) (word : workCap < 2 ^ bits)
    (k : Nat) (offset : k < 11) (r : Fin 15) : List (Op bits) :=
  [.constant 14 (field T word k offset), .read r 14]

private def saveOps (T : Tape B) (word : workCap < 2 ^ bits) : List (Op bits) :=
  store T word 0 (by decide) 10 ++ store T word 1 (by decide) 11 ++
  store T word 2 (by decide) 0 ++ store T word 3 (by decide) 1 ++
  store T word 4 (by decide) 2 ++ store T word 5 (by decide) 3 ++
  store T word 6 (by decide) 4 ++ store T word 7 (by decide) 5

def save (T : Tape B) (word : workCap < 2 ^ bits) : Phase M :=
  opsPhase (saveOps T word)

private theorem unchanged {s t : State M} {ops : List (Op bits)}
    (eq : image t = eval ops (image s)) {i : Nat}
    (old : (eval ops (image s)).cell i = (image s).cell i) :
    t.data[i]? = s.data[i]? := by
  apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
  exact (congrArg (fun V : Image => V.cell i) eq).trans old

set_option linter.unusedSimpArgs false in
theorem run_save (T : Tape B) (word : workCap < 2 ^ bits) (input : Input M) (s : State M) :
    ∃ t, run (save T word).code input 17 (Phase.initial s) = some ⟨t,17⟩ ∧
      Saved T t.data (Args.ofState s) ∧ T.SuffixFrame s.data t.data ∧
      (∀ r : Fin 15, r ≠ 14 → (image t).reg r = (image s).reg r) := by
  have safe : Fits workCap (saveOps T word) (image s) := by
    simp [saveOps, store, field, Fits, Op.eval, Op.fits, Image.setReg]
    have room : T.start+11 ≤ workCap := T.fits
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  have cell (i : Nat) : (image t).cell i = (eval (saveOps T word) (image s)).cell i :=
    congrArg (fun v : Image => v.cell i) eq
  refine ⟨t,ran,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try
    change (image t).cell _ = _
    rw [cell]
    simp [Args.ofState, eval, saveOps, store, field, Op.eval, Image.setReg,
      Image.setCell, Nat.add_right_cancel_iff]
  · intro i h
    apply unchanged eq
    have miss (j : Nat) (fit : j < 11) : i ≠ T.start+j := by
      rcases h with hb | ha <;> omega
    have nz : i ≠ T.start := by simpa using miss 0 (by decide)
    simp [eval, saveOps, store, field, Op.eval, Image.setReg, Image.setCell, nz,
      miss 1 (by decide), miss 2 (by decide), miss 3 (by decide), miss 4 (by decide),
      miss 5 (by decide), miss 6 (by decide), miss 7 (by decide)]
  · intro r different
    rw [eq]
    apply eval_reg_eq
    simpa [saveOps, store, Op.destination] using different

private def shift (side : Bool) (wide : 2 < 2^bits) : Word bits :=
  ⟨if side then 2 else 1, Nat.lt_of_le_of_lt (by cases side <;> decide) wide⟩

private def callOps (side : Bool) (wide : 2 < 2^bits) (T : Tape B) (word : workCap < 2^bits) :
    List (Op bits) :=
  load T word 0 (by decide) 10 ++
  [.add 10 10 10, .add 10 10 10, .constant 12 (shift side wide), .add 10 10 12] ++
  load T word 1 (by decide) 2 ++ load T word (if side then 3 else 2) (by cases side <;> decide) 3 ++
  load T word 6 (by decide) 4 ++ load T word 5 (by decide) 8 ++ load T word 7 (by decide) 9 ++
  load T word 4 (by decide) 13 ++ [.constant 5 0]

def setup (side : Bool) (wide : 2 < 2^bits) (T : Tape B) (word : workCap < 2^bits) : Phase M :=
  opsPhase (callOps side wide T word)

set_option linter.unusedSimpArgs false in
theorem run_setup (side : Bool) (wide : 2 < 2^bits) (T : Tape B) (word : workCap < 2^bits)
    (input : Input M) (s : State M) {args : Args}
    (saved : Saved T s.data args) (siteFit : 4*args.first+2 < 2^bits) :
    ∃ t, run (setup side wide T word).code input 20 (Phase.initial s) = some ⟨t,20⟩ ∧
      Call side args ((image s).reg 0) t ∧ t.data = s.data := by
  have a0 : (image s).cell T.start = some args.first := saved.first
  have a1 : (image s).cell (T.start+1) = some args.last := saved.last
  have a2 : (image s).cell (T.start+2) = some args.leftName := saved.leftName
  have a3 : (image s).cell (T.start+3) = some args.rightName := saved.rightName
  have a4 : (image s).cell (T.start+4) = some args.baseRow := saved.baseRow
  have a5 : (image s).cell (T.start+5) = some args.top := saved.top
  have a6 : (image s).cell (T.start+6) = some args.leftKeys := saved.leftKeys
  have a7 : (image s).cell (T.start+7) = some args.directory := saved.directory
  have safe : Fits workCap (callOps side wide T word) (image s) := by
    have room : T.start+11 ≤ workCap := T.fits
    cases side <;>
      simp [callOps, load, field, Fits, Op.eval, Op.fits, Image.setReg, shift,
        a0,a1,a2,a3,a4,a5,a6,a7] <;> omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t, ran, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, memory_eq eq (fun _ => rfl)⟩
  all_goals
    rw [eq]
    cases side <;> simp [eval, callOps, load, field, Op.eval, Image.setReg, shift,
      a0,a1,a2,a3,a4,a5,a6,a7] <;> try omega

private def leftOps (T : Tape B) (word : workCap < 2^bits) : List (Op bits) :=
  store T word 8 (by decide) 9 ++ [.copy 0 8]

def stashRight (T : Tape B) (word : workCap < 2^bits) : Phase M :=
  opsPhase (leftOps T word)

set_option linter.unusedSimpArgs false in
theorem run_stashRight (T : Tape B) (word : workCap < 2^bits) (input : Input M) (s : State M) :
    ∃ t, run (stashRight T word).code input 4 (Phase.initial s) = some ⟨t,4⟩ ∧
      (image t).reg 0 = (image s).reg 8 ∧ atCell t.data (T.start+8) ((image s).reg 9) ∧
      (∀ i, i ≠ T.start+8 → t.data[i]? = s.data[i]?) := by
  have safe : Fits workCap (leftOps T word) (image s) := by
    simp [leftOps, store, field, Fits, Op.eval, Op.fits, Image.setReg]
    have room : T.start+11 ≤ workCap := T.fits
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t,ran,?_,?_,?_⟩
  · rw [eq]; rfl
  · change (image t).cell (T.start+8) = some ((image s).reg 9)
    rw [eq]; simp [eval, leftOps, store, field, Op.eval, Image.setReg, Image.setCell]
  · intro i h
    apply unchanged eq
    simp [eval, leftOps, store, field, Op.eval, Image.setReg, Image.setCell, h]

private def rightOps (T : Tape B) (word : workCap < 2^bits) : List (Op bits) :=
  store T word 9 (by decide) 0 ++ store T word 10 (by decide) 1 ++ load T word 8 (by decide) 0

def stashLeft (T : Tape B) (word : workCap < 2^bits) : Phase M :=
  opsPhase (rightOps T word)

set_option linter.unusedSimpArgs false in
theorem run_stashLeft (T : Tape B) (word : workCap < 2^bits) (input : Input M) (s : State M)
    {right : Nat} (saved : atCell s.data (T.start+8) right) :
    ∃ t, run (stashLeft T word).code input 7 (Phase.initial s) = some ⟨t,7⟩ ∧
      (image t).reg 0 = right ∧ atCell t.data (T.start+9) ((image s).reg 0) ∧
      atCell t.data (T.start+10) ((image s).reg 1) ∧
      (∀ i, i ≠ T.start+9 → i ≠ T.start+10 → t.data[i]? = s.data[i]?) := by
  have r8 : (image s).cell (T.start+8) = some right := saved
  have safe : Fits workCap (rightOps T word) (image s) := by
    simp [rightOps, store, load, field, Fits, Op.eval, Op.fits, Image.setReg, Image.setCell,
      Nat.add_right_cancel_iff, r8]
    have room : T.start+11 ≤ workCap := T.fits
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t,ran,?_,?_,?_,?_⟩
  · rw [eq]
    simp [eval, rightOps, store, load, field, Op.eval, Image.setReg, Image.setCell,
      Nat.add_right_cancel_iff, r8]
  · change (image t).cell _ = _
    rw [eq]
    simp [eval, rightOps, store, load, field, Op.eval, Image.setReg, Image.setCell,
      Nat.add_right_cancel_iff]
  · change (image t).cell _ = _
    rw [eq]
    simp [eval, rightOps, store, load, field, Op.eval, Image.setReg, Image.setCell]
  · intro i h9 h10
    apply unchanged eq
    simp [eval, rightOps, store, load, field, Op.eval, Image.setReg, Image.setCell, h9, h10]

private def finishOps (T : Tape B) (word : workCap < 2^bits) : List (Op bits) :=
  [.copy 2 0, .copy 3 1] ++ load T word 9 (by decide) 0 ++ load T word 10 (by decide) 1

/-- Return the two intervals in slot order, as lower and upper ranks. -/
def finish (T : Tape B) (word : workCap < 2^bits) : Phase M :=
  opsPhase (finishOps T word)

set_option linter.unusedSimpArgs false in
theorem run_finish (T : Tape B) (word : workCap < 2^bits) (input : Input M) (s : State M)
    {lo hiRank : Nat} (leftLo : atCell s.data (T.start+9) lo)
    (leftHi : atCell s.data (T.start+10) hiRank) :
    ∃ t, run (finish T word).code input 7 (Phase.initial s) = some ⟨t,7⟩ ∧
      (image t).reg 0 = lo ∧ (image t).reg 1 = hiRank ∧
      (image t).reg 2 = (image s).reg 0 ∧ (image t).reg 3 = (image s).reg 1 ∧ t.data = s.data := by
  have k9 : (image s).cell (T.start+9) = some lo := leftLo
  have k10 : (image s).cell (T.start+10) = some hiRank := leftHi
  have safe : Fits workCap (finishOps T word) (image s) := by
    simp [finishOps, load, field, Fits, Op.eval, Op.fits, Image.setReg, k9, k10]
    have room : T.start+11 ≤ workCap := T.fits
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t,ran,?_,?_,?_,?_,memory_eq eq (fun _ => rfl)⟩ <;>
    rw [eq] <;> simp [eval, finishOps, load, field, Op.eval, Image.setReg, k9, k10]

end PaperB.StaticLookup.Occurrence.RamPairTape
