module

public import PaperB.RamPairCandidate

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamPairLabels

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamDataSliceAdapter (liftReg)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (regEq memory_eq)
open RamLayoutStraight (Op Image Fits eval eval_reg_eq)
open RamLadder (atCell)
open RamCanonicalDrops (Numbering)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def ranks : List (Op bits) :=
  [.add 1 4 6, .read 1 1, .add 10 4 7, .read 10 10]

private def choose (r : Fin 15) : Phase M := opsPhase [.copy 10 r]

private def chooseLater : Phase M :=
  Compare.branch (liftReg 1) (liftReg 10) (choose 7).code (choose 6).code

private def load : List (Op bits) :=
  [.add 10 5 10, .read 10 10, .add 11 5 11, .read 11 11]

/-- The stored endpoint order uses vertex IDs. The candidate lookup
needs the later endpoint in topological order. Read both ranks,
then load its pair label and the target's pair label. -/
def phase : Phase M :=
  (opsPhase ranks).link (chooseLater.link (opsPhase load))

private theorem run_chooseLater (input : Input M) (s : State M) :
    ∃ t, run (chooseLater (hi := hi) (hw := hw)).code input 4 (Phase.initial s) = some ⟨t,4⟩ ∧
      (image t).reg 10 = (if (image s).reg 1 < (image s).reg 10 then (image s).reg 7 else (image s).reg 6) ∧
      (∀ r : Fin 15, r ≠ 10 → (image t).reg r = (image s).reg r) ∧ t.data = s.data := by
  let src : Fin 15 := if (image s).reg 1 < (image s).reg 10 then 7 else 6
  have safe : Fits workCap ([.copy 10 src] : List (Op bits)) (image s) := ⟨trivial,trivial⟩
  obtain ⟨u, ran, eq⟩ := run_ops input s [.copy 10 src] safe
  let yes : Phase M := choose 7
  let no : Phase M := choose 6
  have exec : run (if (reg s (liftReg 1)).val < (reg s (liftReg 10)).val then yes.code else no.code)
      input 2 (Phase.initial s) = some ⟨u,2⟩ := by
    change run (if (image s).reg 1 < (image s).reg 10 then yes.code else no.code) _ _ _ = _
    by_cases side : (image s).reg 1 < (image s).reg 10
    · simpa [src, yes, choose, side] using ran
    · simpa [src, no, choose, side] using ran
  obtain ⟨t, step, regs, same⟩ := Compare.run_branch input s (liftReg 1) (liftReg 10) yes.code no.code exec
  refine ⟨t,step,?_,?_,same.trans (memory_eq eq (fun _ => rfl))⟩
  · rw [regEq regs 10, eq]
    change (image s).reg src = _
    unfold src
    split <;> rfl
  · intro r other
    rw [regEq regs r, eq]
    exact eval_reg_eq _ _ _ (by simpa [Op.destination] using other)

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F}
local notation "G" => buildProperLossForest H rank

structure Columns (D : Numbering H rank F valid) (ranks labels : Nat)
    (data : Array (Word bits)) : Prop where
  ranksFit : ranks+H.vertexCount ≤ data.size
  labelsFit : labels+H.vertexCount ≤ data.size
  ranksAt : ∀ v : Fin H.vertexCount, atCell data (ranks+v.val) (rank v)
  labelsAt : ∀ v : Fin H.vertexCount, ∃ a : Fin F.size,
    atCell data (labels+v.val) a.val ∧ D.image a = (G).label v

theorem Columns.keep {D : Numbering H rank F valid} {ranks labels : Nat} {x y : Array (Word bits)}
    (cols : Columns D ranks labels x) (size : y.size = x.size)
    (r : ∀ j < H.vertexCount, y[ranks+j]? = x[ranks+j]?)
    (l : ∀ j < H.vertexCount, y[labels+j]? = x[labels+j]?) :
    Columns D ranks labels y := by
  refine ⟨by rw [size]; exact cols.ranksFit, by rw [size]; exact cols.labelsFit, ?_, ?_⟩
  · intro v
    exact Occurrence.RamPairTape.cell_eq (r _ v.isLt) (cols.ranksAt v)
  · intro v
    obtain ⟨a, atRow, image⟩ := cols.labelsAt v
    exact ⟨a, Occurrence.RamPairTape.cell_eq (l _ v.isLt) atRow, image⟩

theorem run_phase (D : Numbering H rank F valid) (word : workCap < 2^bits)
    (input : Input M) (s : State M) {rankBase labelBase : Nat}
    (cols : Columns D rankBase labelBase s.data) (A : CutPair H) (y : Fin H.vertexCount)
    (ranksAt : (image s).reg 4 = rankBase) (labelsAt : (image s).reg 5 = labelBase)
    (left : (image s).reg 6 = A.fst.val) (right : (image s).reg 7 = A.snd.val)
    (target : (image s).reg 11 = y.val) :
    ∃ t u a c, run (phase (hi := hi) (hw := hw)).code input 14 (Phase.initial s) = some ⟨t,14⟩ ∧
      A.Mem u ∧ (∀ v, A.Mem v → rank v ≤ rank u) ∧
      (image t).reg 10 = a.val ∧ (image t).reg 11 = c.val ∧
      D.image a = (G).label u ∧ D.image c = (G).label y ∧
      (∀ r : Fin 15, r ≠ 1 → r ≠ 10 → r ≠ 11 → (image t).reg r = (image s).reg r) ∧
      t.data = s.data := by
  have kL : (image s).cell (rankBase+A.fst.val) = some (rank A.fst) := cols.ranksAt A.fst
  have kR : (image s).cell (rankBase+A.snd.val) = some (rank A.snd) := cols.ranksAt A.snd
  have rcap : rankBase+H.vertexCount ≤ workCap := Nat.le_trans cols.ranksFit (Nat.le_of_eq s.data_size)
  have lcap : labelBase+H.vertexCount ≤ workCap := Nat.le_trans cols.labelsFit (Nat.le_of_eq s.data_size)
  have fitL := A.fst.isLt
  have fitR := A.snd.isLt
  have fitY := y.isLt
  have firstSafe : Fits workCap (ranks (bits := bits)) (image s) := by
    simp [ranks, Fits, Op.fits, Op.eval, Image.setReg, ranksAt, left, right, kL, kR]
    omega
  obtain ⟨u, runU, eqU⟩ := run_ops input s (ranks (bits := bits)) firstSafe
  have ru1 : (image u).reg 1 = rank A.fst := by
    rw [eqU]; simp [eval, ranks, Op.eval, Image.setReg, ranksAt, left, kL]
  have ru10 : (image u).reg 10 = rank A.snd := by
    rw [eqU]; simp [eval, ranks, Op.eval, Image.setReg, ranksAt, right, kR]
  have stableU (r : Fin 15) (r1 : r ≠ 1) (r10 : r ≠ 10) : (image u).reg r = (image s).reg r := by
    rw [eqU]
    simp [eval, ranks, Op.eval, Image.setReg, r1, r10]
  have memU := memory_eq eqU (fun _ => rfl)
  obtain ⟨v, runV, selected, stableV, memV⟩ := run_chooseLater input u
  rw [ru1, ru10, stableU 7 (by decide) (by decide), stableU 6 (by decide) (by decide), right, left] at selected
  let later := if rank A.fst < rank A.snd then A.snd else A.fst
  have row : (image v).reg 10 = later.val := by
    rw [selected]
    unfold later
    split <;> rfl
  have bounds : A.Mem later ∧ (∀ x, A.Mem x → rank x ≤ rank later) := by
    by_cases h : rank A.fst < rank A.snd
    · rw [show later = A.snd from ite_eq_left h]
      refine ⟨Or.inr rfl, ?_⟩
      intro x m
      rcases m with rfl | rfl <;> omega
    · rw [show later = A.fst from ite_eq_right h]
      refine ⟨Or.inl rfl, ?_⟩
      intro x m
      rcases m with rfl | rfl <;> omega
  obtain ⟨a, al, ai⟩ := cols.labelsAt later
  obtain ⟨c, cl, ci⟩ := cols.labelsAt y
  have memo := memV.trans memU
  have av : (image v).cell (labelBase+later.val) = some a.val := by
    change atCell v.data (labelBase+later.val) a.val
    rw [memo]
    exact al
  have cv : (image v).cell (labelBase+y.val) = some c.val := by
    change atCell v.data (labelBase+y.val) c.val
    rw [memo]
    exact cl
  have labelV := (stableV 5 (by decide)).trans ((stableU 5 (by decide) (by decide)).trans labelsAt)
  have targetV := (stableV 11 (by decide)).trans ((stableU 11 (by decide) (by decide)).trans target)
  have secondSafe : Fits workCap (load (bits := bits)) (image v) := by
    simp [load, Fits, Op.fits, Op.eval, Image.setReg, row, labelV, targetV, av, cv]
    have := later.isLt
    omega
  obtain ⟨z, runZ, eqZ⟩ := run_ops input v (load (bits := bits)) secondSafe
  have outA : (image z).reg 10 = a.val := by
    rw [eqZ]; simp [eval, load, Op.eval, Image.setReg, row, labelV, av]
  have outC : (image z).reg 11 = c.val := by
    rw [eqZ]; simp [eval, load, Op.eval, Image.setReg, targetV, labelV, cv]
  let loadPhase : Phase M := opsPhase load
  let next : Phase M := chooseLater.link loadPhase
  obtain ⟨middle, _, registers, data, ranMid, _, _⟩ :=
    run_linked_pair chooseLater loadPhase.code (Nat.zero_lt_of_lt loadPhase.haltFits) runV runZ
  obtain ⟨t, _, ts, tm, ran, _, _⟩ := run_linked_pair (opsPhase ranks) next.code
    (Nat.zero_lt_of_lt next.haltFits) runU ranMid
  have rt := ts.trans registers
  refine ⟨t,later,a,c,ran,bounds.1,bounds.2,(regEq rt 10).trans outA,(regEq rt 11).trans outC,
    ai,ci,?_,tm.trans (data.trans ((memory_eq eqZ (fun _ => rfl)).trans memo))⟩
  intro register one ten eleven
  have keep : (image z).reg register = (image v).reg register := by
    rw [eqZ]
    simp [eval, load, Op.eval, Image.setReg, ten, eleven]
  exact (regEq rt register).trans (keep.trans ((stableV register ten).trans (stableU register one ten)))

end PaperB.StaticLookup.RamPairLabels
