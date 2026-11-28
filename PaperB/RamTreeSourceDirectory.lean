module

public import PaperB.RamTreeTraversal
public import PaperB.RamStaticTreeFinish

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

namespace PaperB.StaticLookup.RamTreeSourceDirectory

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamStaticTreeBanks (Source tourWords)
open RamTreeLayoutInit (directoryWords)
open RamLayoutStraight (Op Image Represents Fits eval)

variable {N cap : Nat}

/-- The six source addresses replace the traversal entries already consumed
by the Euler pass. The static builder starts after those addresses. -/
def directoryBase (B : RamTreeRecords.Banks N cap) : Nat :=
  RamTreeTraversal.entryBase B+6

def source (B : RamTreeRecords.Banks N cap) : Source N where
  limit := directoryBase B + directoryWords
  rank := B.rank
  parent := B.parent
  depth := B.depth
  records := B.records
  first := RamTreeTraversal.firstBase B
  visits := RamTreeTraversal.visitBase B
  rankFit := by
    unfold directoryBase RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
      RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth
    omega
  parentFit := by
    have apart := B.apart
    unfold directoryBase RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
      RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
    omega
  depthFit := by
    unfold directoryBase RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
      RamTreeRecords.Banks.limit
    omega
  recordsFit := by
    unfold directoryBase RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
      RamTreeRecords.Banks.limit RamTreeRecords.Banks.depth RamTreeRecords.Banks.rank
    omega
  firstFit := by unfold directoryBase RamTreeTraversal.entryBase RamTreeTraversal.visitBase; omega
  visitsFit := by unfold directoryBase RamTreeTraversal.entryBase tourWords; omega

theorem sourceBounds (B : RamTreeRecords.Banks N cap) :
    RamStaticTreeFinish.SourceBounds (source B) (directoryBase B) := by
  have apart := B.apart
  constructor <;>
    simp only [source, directoryBase, RamTreeTraversal.entryBase, RamTreeTraversal.visitBase,
      RamTreeTraversal.firstBase, RamTreeRecords.Banks.limit, RamTreeRecords.Banks.depth,
      RamTreeRecords.Banks.rank] <;> omega

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def lit (wide : 2 < 2 ^ bits) (k : Nat) (fit : k ≤ 2) : Word bits :=
  ⟨k, Nat.lt_of_le_of_lt fit wide⟩

private def ops (wide : 2 < 2 ^ bits) : List (Op bits) :=
  [.constant 7 0, .read 11 7, .constant 7 (lit wide 1 (by decide)), .read 4 7,
    .constant 7 (lit wide 2 (by decide)), .read 0 7, .constant 7 (lit wide 1 (by decide)),
    .subtract 3 4 0, .subtract 2 3 0, .subtract 2 2 0, .subtract 2 2 0,
    .add 5 4 0, .add 5 5 7, .add 6 5 0, .add 1 6 0, .add 1 1 0,
    .store 1 3, .add 1 1 7, .store 1 11, .add 1 1 7, .store 1 4, .add 1 1 7,
    .store 1 2, .add 1 1 7, .store 1 5, .add 1 1 7, .store 1 6, .add 1 1 7]

def install (wide : 2 < 2 ^ bits) : Phase M := RamLayoutStraight.phase (ops wide)

private theorem regSame (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem regOther (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem regCell (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

private theorem cellReg (I : Image) (r : Fin 15) (v a : Nat) :
    (I.setReg r v).cell a = I.cell a := rfl

private theorem commuteWrite (I : Image) (r : Fin 15) (v a w : Nat) :
    (I.setReg r v).setCell a w = (I.setCell a w).setReg r v := rfl

private def writeHeader (B : RamTreeRecords.Banks N cap) (I : Image) : Image :=
  let d := RamTreeTraversal.entryBase B
  ((((((I.setCell d B.rank).setCell (d+1) B.parent).setCell (d+2) B.depth).setCell
    (d+3) B.records).setCell (d+4) (RamTreeTraversal.firstBase B)).setCell (d+5) (RamTreeTraversal.visitBase B))

set_option linter.unusedSimpArgs false in
/-- Encode the six addresses expected by the packed static-tree builder
in the first six words of the now-unused traversal intervals. -/
theorem run_install (wide : 2 < 2 ^ bits) (input : Input M) (s : State M)
    (B : RamTreeRecords.Banks N workCap)
    (room : (source B).limit ≤ workCap) (word : directoryBase B < 2^bits)
    (header : RamTreeTraversal.Header B s.data) :
    ∃ t, run (install wide).code input 29 (Phase.initial s) = some ⟨t, 29⟩ ∧
      (reg t 0).val = N ∧ (reg t 1).val = directoryBase B ∧
      RamEulerTableBuild.SourcesAt (source B) (directoryBase B) t.data ∧
      RamStaticTreeFinish.SourceAddresses (source B) (directoryBase B) t.data ∧
      atCell t.data (directoryBase B - 3) B.records ∧
      (∀ j, j < RamTreeTraversal.entryBase B ∨ directoryBase B ≤ j → t.data[j]? = s.data[j]?) := by
  let I : Image := ⟨fun r => (reg s r).val, fun j => (s.data[j]?).map Fin.val⟩
  let d := RamTreeTraversal.entryBase B
  have init : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have par : I.cell 0 = some B.parent := header.parent
  have dep : I.cell 1 = some B.depth := header.depth
  have num : I.cell 2 = some N := header.count
  have rk : B.depth-N = B.rank := by unfold RamTreeRecords.Banks.depth; omega
  have recs : B.rank-N-N-N = B.records := by unfold RamTreeRecords.Banks.rank; omega
  have first : B.depth+N+1 = RamTreeTraversal.firstBase B := rfl
  have visit : RamTreeTraversal.firstBase B+N = RamTreeTraversal.visitBase B := rfl
  have entry : RamTreeTraversal.visitBase B+N+N = d := by
    unfold d RamTreeTraversal.entryBase
    omega
  have hi' : d+6 < 2^bits := word
  have cap : d+6+directoryWords ≤ workCap := room
  have rkGe : N ≤ B.depth := by unfold RamTreeRecords.Banks.depth; omega
  have recGe : 3*N ≤ B.rank := by unfold RamTreeRecords.Banks.rank; omega
  have dGe : N ≤ d := by
    unfold d RamTreeTraversal.entryBase
    omega
  have visitLe : RamTreeTraversal.visitBase B ≤ d := by
    unfold d RamTreeTraversal.entryBase
    omega
  have depthLe : B.depth ≤ d := by
    unfold d RamTreeTraversal.entryBase RamTreeTraversal.visitBase RamTreeTraversal.firstBase
      RamTreeRecords.Banks.limit
    omega
  have safe : Fits workCap (ops wide) I := by
    simp (disch := decide) only [ops, Fits, Op.fits, Op.eval, regSame, regOther, regCell,
      cellReg, Fin.val_zero, lit, Fin.val_mk, par, dep, num, rk, recs, first, visit, entry,
      Option.getD_some, Option.isSome_some, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (ops wide) init safe
  have plus3 : d+1+1+1 = d+3 := by omega
  have plus4 : d+1+1+1+1 = d+4 := by omega
  have plus5 : d+1+1+1+1+1 = d+5 := by omega
  have cells (j : Nat) : (t.data[j]?).map Fin.val = (writeHeader B I).cell j := by
    rw [out.2]
    simp (disch := decide) only [eval, ops, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, regCell, cellReg, commuteWrite, Fin.val_zero, Fin.val_mk, lit, par, dep, num,
      rk, recs, first, visit, entry, Option.getD_some, plus3, plus4, plus5, writeHeader, d]
  have f0 : atCell t.data ((directoryBase B)-6) B.rank := by
    unfold atCell
    have atRank : directoryBase B-6 = d := by unfold directoryBase d; omega
    rw [atRank,cells]
    simp [writeHeader,d,Image.setCell]
  have f1 : atCell t.data ((directoryBase B)-5) B.parent := by
    unfold atCell
    have addr : directoryBase B-5 = d+1 := by unfold directoryBase d; omega
    rw [addr,cells]
    simp [writeHeader,d,Image.setCell]
  have f2 : atCell t.data ((directoryBase B)-4) B.depth := by
    unfold atCell
    have addr : directoryBase B-4 = d+2 := by unfold directoryBase d; omega
    rw [addr,cells]
    simp [writeHeader,d,Image.setCell]
  have f3 : atCell t.data ((directoryBase B)-3) B.records := by
    unfold atCell
    have addr : directoryBase B-3 = d+3 := by unfold directoryBase d; omega
    rw [addr,cells]
    simp [writeHeader,d,Image.setCell]
  have f4 : atCell t.data ((directoryBase B)-2) (RamTreeTraversal.firstBase B) := by
    unfold atCell
    have addr : directoryBase B-2 = d+4 := by unfold directoryBase d; omega
    rw [addr,cells]
    simp [writeHeader,d,Image.setCell]
  have f5 : atCell t.data ((directoryBase B)-1) (RamTreeTraversal.visitBase B) := by
    unfold atCell
    have addr : directoryBase B-1 = d+5 := by unfold directoryBase d; omega
    rw [addr,cells]
    simp [writeHeader,d,Image.setCell]
  refine ⟨t, ran, ?_, ?_, ⟨?_, ?_, ?_, f5, f2⟩, ⟨f0,f1,f2,f4,f5⟩, f3, ?_⟩
  · rw [out.1 0]
    change (I.cell 2).getD 0 = N
    rw [num]; rfl
  · rw [out.1 1]
    simp (disch := decide) only [eval, ops, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, regCell, cellReg, Fin.val_zero, Fin.val_mk, lit, par, dep, num,
      rk, recs, first, visit, entry, Option.getD_some]
    change d+1+1+1+1+1+1 = directoryBase B
    unfold directoryBase d
    omega
  · unfold directoryBase; omega
  · change RamTreeTraversal.visitBase B + tourWords N ≤ directoryBase B-6
    unfold directoryBase tourWords RamTreeTraversal.entryBase
    omega
  · change B.depth+N ≤ directoryBase B-6
    unfold directoryBase RamTreeTraversal.entryBase RamTreeTraversal.visitBase
      RamTreeTraversal.firstBase RamTreeRecords.Banks.limit
    omega
  · intro j apart
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    rw [cells]
    change j < d ∨ d+6 ≤ j at apart
    have n0 : j ≠ d := by omega
    have n1 : j ≠ d+1 := by omega
    have n2 : j ≠ d+2 := by omega
    have n3 : j ≠ d+3 := by omega
    have n4 : j ≠ d+4 := by omega
    have n5 : j ≠ d+5 := by omega
    change ((((((I.setCell d B.rank).setCell (d+1) B.parent).setCell (d+2) B.depth).setCell
      (d+3) B.records).setCell (d+4) (RamTreeTraversal.firstBase B)).setCell
      (d+5) (RamTreeTraversal.visitBase B)).cell j = I.cell j
    simp only [Image.setCell, n0,n1,n2,n3,n4,n5,ite_false]

end PaperB.StaticLookup.RamTreeSourceDirectory
