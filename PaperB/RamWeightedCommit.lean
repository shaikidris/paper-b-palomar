module

public import PaperB.RamWeightedFind
public import PaperB.WeightedUnionStep
public import PaperB.RamLayoutStraight

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

namespace PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge

open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Five adjacent columns consume three words per original vertex
and two per reconstruction node. -/
structure Banks (n m cap : Nat) where
  base : Nat
  fits : base + 3 * n + 2 * m ≤ cap

variable {n m : Nat}

def Banks.mass (B : Banks n m workCap) : Nat := B.base + n
def Banks.tops (B : Banks n m workCap) : Nat := B.mass + n
def Banks.links (B : Banks n m workCap) : Nat := B.tops + n
def Banks.labels (B : Banks n m workCap) : Nat := B.links + m
def Banks.limit (B : Banks n m workCap) : Nat := B.labels + m

theorem Banks.limit_le (B : Banks n m workCap) : B.limit ≤ workCap := by
  have h := B.fits
  unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass
  omega

structure Columns (B : Banks n m workCap) (s : MergeState n m) (data : Array (Word bits)) : Prop where
  parent : ParentWords s.forest B.base data
  size : ∀ v : Fin n, atCell data (B.mass + v.val) (s.forest.massAt v)
  top : ∀ v : Fin n, atCell data (B.tops + v.val) (s.getRoot v).val
  links : ∀ v : Fin m, atCell data (B.links + v.val) (s.link v).val
  labels : ∀ v : Fin m, atCell data (B.labels + v.val) (s.label v).val

private def image (s : State M) : Image :=
  ⟨fun j => (reg s j).val, fun a => (s.data[a]?).map Fin.val⟩

private theorem regSame (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem regOther (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem cellReg (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem regCell (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

private theorem commuteWrite (I : Image) (r : Fin 15) (v a w : Nat) :
    (I.setReg r v).setCell a w = (I.setCell a w).setReg r v := rfl

private def commitOps : List (Op bits) :=
  [.add 13 11 7, .store 13 8, .add 12 11 0, .add 13 12 8, .store 13 6,
    .add 12 12 0, .add 13 12 7, .read 6 13, .add 13 12 8, .read 9 13, .store 13 4,
    .add 12 12 0, .add 13 12 6, .store 13 4, .add 13 12 9, .store 13 4,
    .add 12 12 1, .add 13 12 4, .store 13 5]

def commitPhase : Phase M := RamLayoutStraight.phase commitOps

structure Ready (B : Banks n m workCap) (s : MergeState n m) (lose win edge : Fin n)
    (join : Fin m) (a : State M) : Prop where
  originalCount : (reg a 0).val = n
  nodeCount : (reg a 1).val = m
  base : (reg a 11).val = B.base
  loser : (reg a 7).val = lose.val
  winner : (reg a 8).val = win.val
  sum : (reg a 6).val = s.forest.massAt win + s.forest.massAt lose
  join : (reg a 4).val = join.val
  edge : (reg a 5).val = edge.val

private def writes (B : Banks n m workCap) (s : MergeState n m) (lose win edge : Fin n)
    (join : Fin m) (I : Image) : Image :=
  (((((I.setCell (B.base + lose.val) win.val).setCell (B.mass + win.val)
    (s.forest.massAt win + s.forest.massAt lose)).setCell (B.tops + win.val) join.val).setCell
    (B.links + (s.getRoot lose).val) join.val).setCell
    (B.links + (s.getRoot win).val) join.val).setCell (B.labels + join.val) edge.val

set_option linter.unusedSimpArgs false in
private theorem run_commit_image (input : Input M) (a : State M)
    {B : Banks n m workCap} {s : MergeState n m} {lose win edge : Fin n} {join : Fin m}
    (ready : Ready B s lose win edge join a) (src : Columns B s a.data) :
    ∃ t, run (commitPhase (hi := hi) (hw := hw)).code input 20 (Phase.initial a) = some ⟨t, 20⟩ ∧
      (∀ j, (t.data[j]?).map Fin.val = (writes B s lose win edge join (image a)).cell j) ∧
      (∀ r, r ∈ ([0, 1, 2, 3, 4, 5, 7, 8, 11, 14] : List (Fin 15)) → reg t r = reg a r) := by
  let I := image a
  have nR : I.reg 0 = n := ready.originalCount
  have mR : I.reg 1 = m := ready.nodeCount
  have baseR : I.reg 11 = B.base := ready.base
  have rl : I.reg 7 = lose.val := ready.loser
  have rw : I.reg 8 = win.val := ready.winner
  have size : I.reg 6 = s.forest.massAt win + s.forest.massAt lose := ready.sum
  have atJoin : I.reg 4 = join.val := ready.join
  have atEdge : I.reg 5 = edge.val := ready.edge
  have limit := B.limit_le
  have loseLt := lose.isLt
  have winLt := win.isLt
  have joinLt := join.isLt
  have leftLt := (s.getRoot lose).isLt
  have rightLt := (s.getRoot win).isLt
  have left : I.cell (B.tops + lose.val) = some (s.getRoot lose).val := src.top lose
  have right : I.cell (B.tops + win.val) = some (s.getRoot win).val := src.top win
  have readLeft : ((I.setCell (B.base + lose.val) win.val).setCell (B.mass + win.val)
      (s.forest.massAt win + s.forest.massAt lose)).cell (B.tops + lose.val) =
      some (s.getRoot lose).val := by
    have a0 : B.tops + lose.val ≠ B.base + lose.val := by unfold Banks.tops Banks.mass; omega
    have a1 : B.tops + lose.val ≠ B.mass + win.val := by unfold Banks.tops Banks.mass; omega
    simp only [Image.setCell, a0, a1, ite_false, left]
  have readRight : ((I.setCell (B.base + lose.val) win.val).setCell (B.mass + win.val)
      (s.forest.massAt win + s.forest.massAt lose)).cell (B.tops + win.val) =
      some (s.getRoot win).val := by
    have a0 : B.tops + win.val ≠ B.base + lose.val := by unfold Banks.tops Banks.mass; omega
    have a1 : B.tops + win.val ≠ B.mass + win.val := by unfold Banks.tops Banks.mass; omega
    simp only [Image.setCell, a0, a1, ite_false, right]
  dsimp only [Banks.tops, Banks.mass] at readLeft readRight
  have safe : Fits workCap (commitOps (bits := bits)) I := by
    simp (disch := decide) only [commitOps, Fits, Op.fits, Op.eval, regSame, regOther,
      cellReg, regCell, commuteWrite, nR, mR, baseR, rl, rw, size, atJoin, atEdge, Banks.mass,
      Banks.tops, Banks.links, Banks.labels, readLeft, readRight,
      Option.isSome_some, Option.getD_some, true_and, and_true]
    unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass at *
    omega
  obtain ⟨t, _, ran, _, _, rep⟩ := RamLayoutStraight.run_phase input a commitOps
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ?_, ?_⟩
  · intro addr
    rw [rep.2]
    simp (disch := decide) only [writes, eval, commitOps, List.foldl_cons, List.foldl_nil,
      Op.eval, regSame, regOther, cellReg, regCell, commuteWrite, nR, mR, baseR, rl, rw, size,
      atJoin, atEdge, Banks.mass, Banks.tops, Banks.links, Banks.labels,
      readLeft, readRight, Option.getD_some]
    rfl
  · intro r mem
    apply Fin.ext
    rw [rep.1, RamLayoutStraight.eval_reg_eq]
    · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h | h | h | h | h | h | h | h <;> subst r <;> simp [commitOps, Op.destination]

@[simp] theorem connect_root (s : MergeState n m) (lose win edge : Fin n) (join : Fin m) (v : Fin n) :
    (s.connect lose win edge join).getRoot v = if v = win then join else s.getRoot v := by
  by_cases same : v = win
  · subst v
    simp [MergeState.connect, MergeState.getRoot]
  · have ne : win.val ≠ v.val := fun h => same (Fin.ext h.symm)
    simp [MergeState.connect, MergeState.getRoot, ne, same]

set_option linter.unusedSimpArgs false in
/-- Six stores update the five columns. The old component roots are
loaded before the survivor's root cell is overwritten. -/
theorem run_commit (input : Input M) (a : State M)
    {B : Banks n m workCap} {s : MergeState n m} {lose win edge : Fin n} {join : Fin m}
    (ready : Ready B s lose win edge join a) (src : Columns B s a.data) :
    ∃ t, run (commitPhase (hi := hi) (hw := hw)).code input 20 (Phase.initial a) = some ⟨t, 20⟩ ∧
      Columns B (s.connect lose win edge join) t.data ∧
      (∀ r, r ∈ ([0, 1, 2, 3, 4, 5, 7, 8, 11, 14] : List (Fin 15)) → reg t r = reg a r) ∧
      (∀ addr, addr < B.base ∨ B.limit ≤ addr → t.data[addr]? = a.data[addr]?) := by
  obtain ⟨t, ran, out, regs⟩ := run_commit_image input a ready src
  have loseLt := lose.isLt
  have winLt := win.isLt
  have linkL := (s.getRoot lose).isLt
  have linkR := (s.getRoot win).isLt
  have labelFit := join.isLt
  have nPos : 0 < n := by omega
  have mPos : 0 < m := by omega
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_⟩, regs, ?_⟩
  · intro v
    have fit := v.isLt
    have old : (image a).cell (B.base + v.val) = some (s.forest.parent v).val := src.parent v
    unfold atCell
    rw [out]
    change (writes B s lose win edge join (image a)).cell (B.base + v.val) =
      some ((s.forest.attach lose win).parent v).val
    rw [Forest.parent_attach]
    by_cases same : v = lose
    · subst v
      simp (disch := omega) [writes, Image.setCell, Banks.mass, Banks.tops,
        Banks.links, Banks.labels, Nat.ne_of_gt nPos, Nat.ne_of_gt mPos] <;> (repeat first | rfl | omega | split)
    · have neq : v.val ≠ lose.val := fun h => same (Fin.ext h)
      simp (disch := omega) [writes, Image.setCell, Banks.mass, Banks.tops,
        Banks.links, Banks.labels, neq, same, old] <;> (repeat first | rfl | omega | split)
  · intro v
    have fit := v.isLt
    have old : (image a).cell (B.mass + v.val) = some (s.forest.massAt v) := src.size v
    dsimp only [Banks.mass] at old
    unfold atCell
    rw [out]
    change _ = some ((s.forest.attach lose win).massAt v)
    rw [Forest.mass_attach]
    by_cases same : v = win
    · subst v
      simp (disch := omega) [writes, Image.setCell, Banks.mass, Banks.tops,
        Banks.links, Banks.labels, Nat.ne_of_gt nPos, Nat.ne_of_gt mPos] <;> (repeat first | rfl | omega | split)
    · have neq : v.val ≠ win.val := fun h => same (Fin.ext h)
      simp (disch := omega) [writes, Image.setCell, Banks.mass, Banks.tops,
        Banks.links, Banks.labels, neq, same, old] <;> (repeat first | rfl | omega | split)
  · intro v
    have fit := v.isLt
    have old : (image a).cell (B.tops + v.val) = some (s.getRoot v).val := src.top v
    dsimp only [Banks.tops, Banks.mass] at old
    unfold atCell
    rw [out, connect_root]
    by_cases same : v = win
    · subst v
      simp (disch := omega) [writes, Image.setCell, Banks.mass, Banks.tops,
        Banks.links, Banks.labels, Nat.ne_of_gt nPos, Nat.ne_of_gt mPos] <;> (repeat first | rfl | omega | split)
    · have neq : v.val ≠ win.val := fun h => same (Fin.ext h)
      simp (disch := omega) [writes, Image.setCell, Banks.mass, Banks.tops,
        Banks.links, Banks.labels, neq, same, old] <;> (repeat first | rfl | omega | split)
  · intro v
    have fit := v.isLt
    have old : (image a).cell (B.links + v.val) = some (s.link v).val := src.links v
    dsimp only [Banks.links, Banks.tops, Banks.mass] at old
    unfold atCell
    rw [out, MergeState.connect_link]
    by_cases right : v = s.getRoot win
    · subst v
      simp (disch := omega) [writes, Image.setCell, Banks.mass, Banks.tops,
        Banks.links, Banks.labels, Nat.ne_of_gt nPos, Nat.ne_of_gt mPos] <;> (repeat first | rfl | omega | split)
    · have r : v.val ≠ (s.getRoot win).val := fun h => right (Fin.ext h)
      by_cases left : v = s.getRoot lose
      · subst v
        simp (disch := omega) [writes, Image.setCell, Banks.mass, Banks.tops,
          Banks.links, Banks.labels, r, right, Nat.ne_of_gt nPos, Nat.ne_of_gt mPos] <;> (repeat first | rfl | omega | split)
      · have l : v.val ≠ (s.getRoot lose).val := fun h => left (Fin.ext h)
        simp (disch := omega) [writes, Image.setCell, Banks.mass, Banks.tops,
          Banks.links, Banks.labels, l, r, left, right, old] <;> (repeat first | rfl | omega | split)
  · intro v
    have fit := v.isLt
    have old : (image a).cell (B.labels + v.val) = some (s.label v).val := src.labels v
    dsimp only [Banks.labels, Banks.links, Banks.tops, Banks.mass] at old
    unfold atCell
    rw [out, MergeState.connect_label]
    by_cases same : v = join
    · subst v
      simp [writes, Image.setCell]
    · have neq : v.val ≠ join.val := fun h => same (Fin.ext h)
      simp (disch := omega) [writes, Image.setCell, Banks.mass, Banks.tops,
        Banks.links, Banks.labels, neq, same, old] <;> (repeat first | rfl | omega | split)
  · intro j outside
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    rw [out]
    unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass at outside
    have a0 : j ≠ B.base + lose.val := by omega
    have a1 : j ≠ B.base + n + win.val := by omega
    have a2 : j ≠ B.base + n + n + win.val := by omega
    have a3 : j ≠ B.base + n + n + n + (s.getRoot lose).val := by omega
    have a4 : j ≠ B.base + n + n + n + (s.getRoot win).val := by omega
    have a5 : j ≠ B.base + n + n + n + m + join.val := by omega
    simp only [writes, Image.setCell, Banks.mass, Banks.tops, Banks.links, Banks.labels,
      a0, a1, a2, a3, a4, a5, ite_false]
    rfl

end PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge
