module

public import PaperB.RamDecodeDrops

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamDecodeDrops

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout sliceWords)
open RamDropControl (Board Ready controller run_controller)
open RamDropSlots (KeyColumns)
open RamCanonicalDrops (Numbering PackedDrops)
open RamEndpointRows (Banks)
open RamLadder (atCell)
open RamQuotientSeed (image)
open _root_.EX24.PreStep (boundedJumpParent)

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F}
variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^bits} {hw : workCap ≤ 2 ^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw
local notation "G" => buildProperLossForest H rank

/-- All native key rows, birth depths and pointers are outside the query board. -/
structure Outside {n : Nat} (C : Board bits workCap) (B : Banks n workCap) : Prop where
  dir : C.Separate B.descriptor 4
  records : C.Separate B.records (3*n)
  left : C.Separate B.left n
  right : C.Separate B.right n
  drops : C.Separate B.rows (5*n)

private theorem Outside.keep {C : Board bits workCap} {B : Banks F.size workCap} (P : Outside C B)
    (D : Numbering H rank F valid) {x y : Array (Word bits)}
    (sizeX : x.size = workCap) (sizeY : y.size = workCap) (frame : C.Frame x y)
    (directory : Directory B x) (keys : KeyColumns D B x) (drops : PackedDrops D B x) :
    Directory B y ∧ KeyColumns D B y ∧ PackedDrops D B y := by
  have cell {start len off payload : Nat} (zone : C.Separate start len)
      (fit : off < len) (old : atCell x (start+off) payload) : atCell y (start+off) payload := by
    unfold atCell
    rw [frame _ (zone.outside fit)]
    exact old
  have row {j : Nat} (fit : j < 3*F.size) :
      y[B.records+j]? = x[B.records+j]? := frame _ (P.records.outside fit)
  refine ⟨⟨cell P.dir (by decide : 0 < 4) directory.records, cell P.dir (by decide : 1 < 4) directory.left,
    cell P.dir (by decide : 2 < 4) directory.right, cell P.dir (by decide : 3 < 4) directory.rows⟩,
    ⟨⟨keys.records.valid, by simp only [sizeY, ← sizeX]; exact keys.records.fit, ?_, ?_, ?_⟩,
      fun p => cell P.left p.isLt (keys.left p), fun p => cell P.right p.isLt (keys.right p)⟩, ⟨?_⟩⟩
  · intro u fit
    rw [row (by omega)]
    exact keys.records.parent u fit
  · intro u fit
    rw [Nat.add_assoc, row (by omega), ← Nat.add_assoc]
    exact keys.records.depth u fit
  · intro u fit
    rw [Nat.add_assoc, row (by omega), ← Nat.add_assoc]
    exact keys.records.jump u fit
  · intro v
    let j := (D.packed v).val
    have fit : j < F.size := (D.packed v).isLt
    have old := drops.row v
    refine ⟨cell P.drops (by omega : 5*j < 5*F.size) old.birthLeft, ?_, ?_, ?_, ?_⟩
    · simpa only [← Nat.add_assoc] using cell P.drops (by omega : 5*j+1 < 5*F.size)
        (by simpa only [← Nat.add_assoc] using old.birthRight)
    · simpa only [← Nat.add_assoc] using cell P.drops (by omega : 5*j+2 < 5*F.size)
        (by simpa only [← Nat.add_assoc] using old.dropLeft)
    · simpa only [← Nat.add_assoc] using cell P.drops (by omega : 5*j+3 < 5*F.size)
        (by simpa only [← Nat.add_assoc] using old.dropRight)
    · simpa only [← Nat.add_assoc] using cell P.drops (by omega : 5*j+4 < 5*F.size)
        (by simpa only [← Nat.add_assoc] using old.weight)

/-- Compose the bounded three-call drop query with endpoint-leaf readback. -/
def decode (L : RamDropControl.Layout bits workCap F) (dir : Word bits)
    (pos : 0 < F.size) (wide : 16 < 2 ^bits) (word : workCap < 2 ^bits) : Phase M :=
  (controller (hi := hi) (hw := hw) L pos wide word).link
    (collect (by omega) L.board.base dir)

theorem run_decode (D : Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    (L : RamDropControl.Layout bits workCap F) (wide : 16 < 2 ^bits) (word : workCap < 2 ^bits)
    (fit : sliceWords F.size < 2 ^bits) (input : Input M) (s : State M)
    (ok : Ready L valid D.positive wide fit F.size (RamDropWeightInputs.dropWeightAt D) s.data)
    (B : Banks F.size workCap) (dir : Word bits) (dirAt : dir.val = B.descriptor)
    (keyFit : H.vertexCount < 2 ^bits) (sitesFit : 4*F.size+1 ≤ 2 ^bits) (safe : Outside L.board B)
    (directory : Directory B s.data) (keys : KeyColumns D B s.data) (rows : PackedDrops D B s.data)
    (a c : Fin F.size) {A : CutPair H} (key : (G).nodeKey? (D.image a) = some A)
    (path : IsForestAncestor (boundedJumpParent valid) a c)
    (ra : (reg s (liftReg 10)).val = a.val) (rc : (reg s (liftReg 11)).val = c.val)
    (rd : (reg s (liftReg 9)).val = L.directory) (rr : (reg s (liftReg 7)).val = L.records) :
    ∃ t work states, work ≤ 2329 ∧
      run (decode (hi := hi) (hw := hw) L dir D.positive wide word).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (decode (hi := hi) (hw := hw) L dir D.positive wide word).code
        input (Phase.initial s) states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      L.board.Frame s.data t.data ∧ Result D A.fst a c ((image t).reg 8) ∧ Result D A.snd a c ((image t).reg 9) := by
  obtain ⟨b, wb, _, main, left, cb, rb, _, _, mainAt, leftAt, saved, bounds, reported, frame⟩ :=
    run_controller D rankArc flat L wide word fit input s ok a c key path ra rc rd rr
  obtain ⟨db, kb, dropsB⟩ := safe.keep D s.data_size b.data_size frame directory keys rows
  let query : Phase M := collect (by omega) L.board.base dir
  obtain ⟨c', wc, cc, runC, memory, lo, up⟩ :=
    run_collect D rankArc flat (by omega) word input b L.board B dir dirAt keyFit sitesFit db kb dropsB
      a c key path saved.left saved.cutoff mainAt leftAt bounds reported
  obtain ⟨t, states, regs, data, ran, trace, peak⟩ :=
    run_linked_pair (controller L D.positive wide word) query.code (Nat.zero_lt_of_lt query.haltFits) rb runC
  refine ⟨t, wb+wc, states, by omega, ran, trace, peak, ?_, ?_, ?_⟩
  · rw [data, memory]
    exact frame
  · rw [regEq regs 8]; exact lo
  · rw [regEq regs 9]; exact up

end PaperB.StaticLookup.RamDecodeDrops
