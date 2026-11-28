module

public import PaperB.RamPairRecognize
public import PaperB.RamPairIntervals

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace PaperB.StaticLookup.RamQuotientHitArgs

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamDropControl (Board)
open Occurrence.RamPairTape (Tape Args)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (memory_eq)
open RamLayoutStraight (Op Image Fits eval eval_reg_eq)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
variable {board : Board bits workCap}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- The result row is saved beyond the paired reader's writable tape. -/
structure Space (board : Board bits workCap) where
  fits : board.base.val+24 ≤ workCap

def Space.result (_ : Space board) : Nat := board.base.val+23

def Space.Frame (_ : Space board) (a b : Array (Word bits)) : Prop :=
  ∀ i, i < board.base.val ∨ board.base.val+24 ≤ i → b[i]? = a[i]?

theorem Space.Frame.trans {S : Space board} {a b c : Array (Word bits)}
    (ab : S.Frame a b) (bc : S.Frame b c) : S.Frame a c :=
  fun i h => (bc i h).trans (ab i h)

theorem Space.ofTape {T : Tape board} {S : Space board} {a b : Array (Word bits)}
    (frame : T.Frame a b) : S.Frame a b := by
  intro i h
  apply frame
  rcases h with left | right
  · exact .inl left
  · exact .inr (by omega)

structure Meta where
  leftKeys : Nat
  dropRecords : Nat
  dropDirectory : Nat
  occurrenceDirectory : Nat
  top : Nat
  bases : Nat

/-- Field one stores the right key bank for recognition. The hit
handler uses field zero and the remaining directory fields. -/
structure Header (data : Array (Word bits)) (ptr : Nat) (fields : Meta) : Prop where
  leftKeys : atCell data ptr fields.leftKeys
  dropRecords : atCell data (ptr+2) fields.dropRecords
  dropDirectory : atCell data (ptr+3) fields.dropDirectory
  occurrenceDirectory : atCell data (ptr+4) fields.occurrenceDirectory
  top : atCell data (ptr+5) fields.top
  bases : atCell data (ptr+6) fields.bases

theorem Header.keep {a b : Array (Word bits)} {ptr : Nat} {fields : Meta}
    (stored : Header a ptr fields) (frame : ∀ k < 7, b[ptr+k]? = a[ptr+k]?) :
    Header b ptr fields := by
  exact ⟨Occurrence.RamPairTape.cell_eq (frame 0 (by decide)) stored.leftKeys,
    Occurrence.RamPairTape.cell_eq (frame 2 (by decide)) stored.dropRecords,
    Occurrence.RamPairTape.cell_eq (frame 3 (by decide)) stored.dropDirectory,
    Occurrence.RamPairTape.cell_eq (frame 4 (by decide)) stored.occurrenceDirectory,
    Occurrence.RamPairTape.cell_eq (frame 5 (by decide)) stored.top,
    Occurrence.RamPairTape.cell_eq (frame 6 (by decide)) stored.bases⟩

private def tapeWord (T : Tape board) (word : workCap < 2^bits)
    (i : Nat) (inside : i < 11) : Word bits :=
  ⟨T.start+i, Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) T.fits) word⟩

private def resultWord (S : Space board) (word : workCap < 2^bits) : Word bits :=
  ⟨S.result, Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) S.fits) word⟩

private def one (wide : 2 < 2^bits) : Word bits :=
  ⟨1, Nat.lt_trans (by decide : 1 < 2) wide⟩

private def setupOps (wide : 2 < 2^bits) (T : Tape board) (S : Space board)
    (word : workCap < 2^bits) (desc : Word bits) : List (Op bits) :=
  [.constant 14 (resultWord S word), .store 14 0, .copy 10 0,
   .constant 14 (tapeWord T word 3 (by decide)), .read 11 14,
   .constant 14 (tapeWord T word 0 (by decide)), .read 0 14,
   .constant 14 (tapeWord T word 1 (by decide)), .read 1 14,
   .constant 6 (one wide), .add 0 0 6, .add 1 1 6,
   .constant 14 (tapeWord T word 2 (by decide)), .read 2 14,
   .add 12 2 2, .add 12 12 2, .add 2 12 12,
   .constant 14 desc, .read 4 14,
   .constant 6 ⟨2,wide⟩, .add 14 14 6, .read 7 14,
   .constant 6 (one wide), .add 14 14 6, .read 9 14,
   .add 14 14 6, .read 5 14, .add 14 14 6, .read 3 14,
   .add 14 14 6, .read 12 14, .add 2 12 2]

/-- The pair reader starts from the recognized row and the exact target
label. Load its descriptor and compute the address of the target base. -/
def setup (wide : 2 < 2^bits) (T : Tape board) (S : Space board)
    (word : workCap < 2^bits) (desc : Word bits) : Phase M :=
  opsPhase (setupOps wide T S word desc)

private theorem memoryFrame {s t : State M} {ops : List (Op bits)} {i : Nat}
    (eq : image t = eval ops (image s)) (stable : (eval ops (image s)).cell i = (image s).cell i) :
    t.data[i]? = s.data[i]? := by
  apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
  exact (congrArg (fun V : Image => V.cell i) eq).trans stable

set_option linter.unusedSimpArgs false in
theorem run_setup (wide : 2 < 2^bits) (T : Tape board) (S : Space board)
    (word : workCap < 2^bits) (desc : Word bits) (input : Input M) (s : State M)
    {first last x y target : Nat} {fields : Meta}
    (found : (image s).reg 0 = first)
    (req : RamPairKeyArgs.Request T s.data x y target)
    (label : atCell s.data (T.start+3) last)
    (header : Header s.data desc.val fields)
    (descriptorFit : desc.val+7 ≤ board.base.val)
    (baseFits : fields.bases+6*target < workCap)
    (leftFit : x+1 < 2^bits) (rightFit : y+1 < 2^bits) :
    ∃ t, run (setup wide T S word desc).code input 33 (Phase.initial s) = some ⟨t,33⟩ ∧
      Args.ofState t = ⟨first,last,x+1,y+1,fields.bases+6*target,fields.top,fields.leftKeys,fields.occurrenceDirectory⟩ ∧
      (image t).reg 7 = fields.dropRecords ∧ (image t).reg 9 = fields.dropDirectory ∧
      atCell t.data S.result first ∧ (∀ i, i ≠ S.result → t.data[i]? = s.data[i]?) := by
  have room : T.start+11 ≤ workCap := T.fits
  have resultRoom : S.result < workCap := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) S.fits
  have d0 : (image s).cell desc.val = some fields.leftKeys := header.leftKeys
  have d2 : (image s).cell (desc.val+2) = some fields.dropRecords := header.dropRecords
  have d3 : (image s).cell (desc.val+2+1) = some fields.dropDirectory := header.dropDirectory
  have d4 : (image s).cell (desc.val+2+1+1) = some fields.occurrenceDirectory := header.occurrenceDirectory
  have d5 : (image s).cell (desc.val+2+1+1+1) = some fields.top := header.top
  have d6 : (image s).cell (desc.val+2+1+1+1+1) = some fields.bases := header.bases
  have t0 : (image s).cell T.start = some x := req.left
  have t1 : (image s).cell (T.start+1) = some y := req.right
  have t2 : (image s).cell (T.start+2) = some target := req.target
  have t3 : (image s).cell (T.start+3) = some last := label
  have past (j : Nat) (fits : j < 11) : T.start+j ≠ S.result := by
    change board.base.val+12+j ≠ board.base.val+23
    omega
  have atZero : T.start ≠ S.result := by simpa using past 0 (by decide)
  have diff (k : Nat) (fits : k < 7) : desc.val+k ≠ S.result := by
    change desc.val+k ≠ board.base.val+23
    omega
  have o0 : desc.val ≠ S.result := by simpa using diff 0 (by decide)
  have o3 : desc.val+2+1 ≠ S.result := diff 3 (by decide)
  have o4 : desc.val+2+1+1 ≠ S.result := diff 4 (by decide)
  have o5 : desc.val+2+1+1+1 ≠ S.result := diff 5 (by decide)
  have o6 : desc.val+2+1+1+1+1 ≠ S.result := diff 6 (by decide)
  have shape : target+target+target+(target+target+target) = 6*target := by omega
  have safe : Fits workCap (setupOps wide T S word desc) (image s) := by
    simp [setupOps, tapeWord, resultWord, one, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell,
      t0,t1,t2,t3,d0,d2,d3,d4,d5,d6,shape,atZero,past 1 (by decide),past 2 (by decide),
      past 3 (by decide),o0,diff 2 (by decide),o3,o4,o5,o6,leftFit,rightFit,resultRoom]
    have cap := board.fits
    omega
  obtain ⟨a, ran, eq⟩ := run_ops input s _ safe
  have registers (r : Fin 15) :
      (image a).reg r = (eval (setupOps wide T S word desc) (image s)).reg r := by rw [eq]
  refine ⟨a,ran,?_,?_,?_,?_,?_⟩
  · simp [Args.ofState, registers, eval, setupOps, tapeWord, resultWord, one, Op.eval,
      Image.setReg, Image.setCell, t0,t1,t2,t3,d0,d2,d3,d4,d5,d6,shape,atZero,
      past 1 (by decide),past 2 (by decide),past 3 (by decide),o0,diff 2 (by decide),o3,o4,o5,o6,found]
  · simp [registers, eval, setupOps, resultWord, one, Op.eval, Image.setReg, Image.setCell,
      diff 2 (by decide), d2]
  · simp [registers, eval, setupOps, resultWord, one, Op.eval, Image.setReg, Image.setCell, o3,d3]
  · change (image a).cell S.result = some first
    rw [eq]
    simp [eval, setupOps, resultWord, Op.eval, Image.setReg, Image.setCell, found]
  · intro i outside
    apply memoryFrame eq
    simp [eval, setupOps, resultWord, Op.eval, Image.setReg, Image.setCell, outside]

private def returnOps (S : Space board) (word : workCap < 2^bits) : List (Op bits) :=
  [.constant 4 (resultWord S word), .read 4 4]

def recover (S : Space board) (word : workCap < 2^bits) : Phase M :=
  opsPhase (returnOps S word)

set_option linter.unusedSimpArgs false in
theorem run_recover (S : Space board) (word : workCap < 2^bits) (input : Input M) (s : State M)
    {id : Nat} (saved : atCell s.data S.result id) :
    ∃ t, run (recover S word).code input 3 (Phase.initial s) = some ⟨t,3⟩ ∧
      (image t).reg 4 = id ∧ (∀ r : Fin 15, r ≠ 4 → (image t).reg r = (image s).reg r) ∧
      t.data = s.data := by
  have cell : (image s).cell S.result = some id := saved
  have safe : Fits workCap (returnOps S word) (image s) := by
    simp [returnOps, resultWord, Fits, Op.fits, Op.eval, Image.setReg, cell]
    have := S.fits
    change board.base.val+23 < workCap
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t,ran,?_,?_,memory_eq eq (fun _ => rfl)⟩
  · rw [eq]
    simp [eval, returnOps, resultWord, Op.eval, Image.setReg, cell]
  · intro r neq
    rw [eq]
    exact eval_reg_eq _ _ _ (by simpa [returnOps, Op.destination] using neq)

end PaperB.StaticLookup.RamQuotientHitArgs
