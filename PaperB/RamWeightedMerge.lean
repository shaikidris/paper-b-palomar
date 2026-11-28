module

public import PaperB.RamWeightedCommit
public import PaperB.RamEndpointSelect
public import PaperB.WeightedUnionSweep

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge

open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamEndpointSelect (Pick)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw
variable {n m : Nat}

/-- Registers carried across the two finds and the merge. The input
endpoints use registers 2 and 3, and both can be replaced. -/
structure Request (B : Banks n m workCap) (edge : Fin n) (join : Fin m)
    (s : State M) : Prop where
  originalCount : (reg s 0).val = n
  nodeCount : (reg s 1).val = m
  base : (reg s 11).val = B.base
  join : (reg s 4).val = join.val
  edge : (reg s 5).val = edge.val

private def protectedRegs : List (Fin 15) := [0, 1, 4, 5, 11, 14]

private def Kept (s t : State M) : Prop := ∀ r, r ∈ protectedRegs → reg t r = reg s r

private theorem Kept.trans {s a t : State M} (h : Kept s a) (g : Kept a t) : Kept s t :=
  fun i mem => (g i mem).trans (h i mem)

private theorem Request.carry {B : Banks n m workCap} {e : Fin n} {join : Fin m}
    {s t : State M} (h : Request B e join s) (regs : Kept s t) : Request B e join t := by
  constructor
  · rw [regs 0 (by decide), h.originalCount]
  · rw [regs 1 (by decide), h.nodeCount]
  · rw [regs 11 (by decide), h.base]
  · rw [regs 4 (by decide), h.join]
  · rw [regs 5 (by decide), h.edge]

private def image (s : State M) : Image :=
  ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩

private theorem regSame (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem regOther (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem cellReg (I : Image) (dst : Fin 15) (v a : Nat) :
    (I.setReg dst v).cell a = I.cell a := rfl

private theorem sameData {s t : State M} {I : Image}
    (initial : Represents s I) (out : ∀ a, (t.data[a]?).map Fin.val = I.cell a) :
    t.data = s.data := by
  apply Array.ext_getElem?
  intro a
  exact Option.map_injective (f := (Fin.val : Word bits → Nat))
    (fun _ _ eq => Fin.ext eq) ((out a).trans (initial.2 a).symm)

private def movePhase (dst srcReg : Fin 15) : Phase M :=
  RamLayoutStraight.phase [Op.copy dst srcReg]

private theorem run_move (input : Input M) (s : State M) (dst srcReg : Fin 15) :
    ∃ t, run (movePhase (hi := hi) (hw := hw) dst srcReg).code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      reg t dst = reg s srcReg ∧ (∀ r, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s [Op.copy dst srcReg] initial ⟨trivial, trivial⟩
  refine ⟨t, ran, Fin.ext ((out.1 dst).trans (regSame I _ _)), ?_, sameData initial out.2⟩
  intro r neq
  apply Fin.ext
  exact (out.1 r).trans (regOther I _ _ _ neq)

private theorem find_frame {s t : State M}
    (h : ∀ r : Fin 15, r ≠ 7 → r ≠ 13 → reg t r = reg s r) : Kept s t := by
  intro r mem
  have ne7 : r ≠ 7 := by rintro rfl; exact (by decide : 7 ∉ protectedRegs) mem
  have ne13 : r ≠ 13 := by rintro rfl; exact (by decide : 13 ∉ protectedRegs) mem
  exact h r ne7 ne13

private theorem move_frame {s t : State M} {d : Fin 15} (scratch : d ∉ protectedRegs)
    (h : ∀ r : Fin 15, r ≠ d → reg t r = reg s r) : Kept s t :=
  fun r mem => h r (fun same => scratch (same ▸ mem))

private def findPhases : List (Phase M) :=
  [movePhase 7 2, findPhase, movePhase 2 7, movePhase 7 3, findPhase]

/-- The second search preserves the first representative in register 2. -/
private theorem run_find_pair (input : Input M) (s : State M) {B : Banks n m workCap}
    {q : MergeState n m} (ok : q.forest.Valid) (x y edge : Fin n) (join : Fin m)
    (req : Request B edge join s) (src : Columns B q s.data)
    (left : (reg s 2).val = x.val) (right : (reg s 3).val = y.val) :
    ∃ t work, work ≤ 12 * (n.log2 + 1) + 7 ∧
      PhasesRun input (findPhases (hi := hi) (hw := hw)) s t work ∧
      (reg t 2).val = (q.component x).val ∧ (reg t 7).val = (q.component y).val ∧
      Kept s t ∧ t.data = s.data := by
  have space := B.fits
  have parentCap : B.base + n ≤ workCap := by omega
  obtain ⟨a, rA, xA, regsA, dataA⟩ := run_move input s 7 2
  have keptA := move_frame (by decide : (7 : Fin 15) ∉ protectedRegs) regsA
  obtain ⟨b, wb, _, cb, rB, _, _, xB, regsB, dataB⟩ :=
    run_find input a ok x (by rw [xA, left])
      ((req.carry keptA).base) parentCap (by rw [dataA]; exact src.parent)
  have keptB := find_frame regsB
  obtain ⟨c, rC, saveX, regsC, dataC⟩ := run_move input b 2 7
  have keptC := move_frame (by decide : (2 : Fin 15) ∉ protectedRegs) regsC
  obtain ⟨d, rD, yD, regsD, dataD⟩ := run_move input c 7 3
  have keptD := move_frame (by decide : (7 : Fin 15) ∉ protectedRegs) regsD
  have yReady : (reg d 7).val = y.val := by
    rw [yD, regsC 3 (show (3 : Fin 15) ≠ 2 from by decide), regsB 3 (show (3 : Fin 15) ≠ 7 from by decide) (show (3 : Fin 15) ≠ 13 from by decide), regsA 3 (show (3 : Fin 15) ≠ 7 from by decide), right]
  have keptThroughD := ((keptA.trans keptB).trans keptC).trans keptD
  obtain ⟨f, wf, _, cf, rF, _, _, yF, regsF, dataF⟩ :=
    run_find input d ok y yReady (req.carry keptThroughD).base parentCap
      (by rw [dataD, dataC, dataB, dataA]; exact src.parent)
  have keptF := find_frame regsF
  refine ⟨Phase.initial f, 2 + (wb + (2 + (2 + (wf + 1)))), by omega,
    .cons rA (.cons rB (.cons rC (.cons rD (.cons rF .nil)))), ?_, yF,
    keptThroughD.trans keptF, ?_⟩
  · change (reg f 2).val = _
    rw [regsF 2 (show (2 : Fin 15) ≠ 7 from by decide) (show (2 : Fin 15) ≠ 13 from by decide), regsD 2 (show (2 : Fin 15) ≠ 7 from by decide), saveX]
    exact xB
  · exact (dataF.trans dataD).trans (dataC.trans (dataB.trans dataA))

private def massOps : List (Op bits) :=
  [.copy 3 7, .add 12 11 0, .add 13 12 2, .read 6 13, .add 13 12 3, .read 9 13]

private def massPhase : Phase M := RamLayoutStraight.phase massOps

private structure Sizes (q : MergeState n m) (u v : Fin n) (s : State M) : Prop where
  left : (reg s 2).val = u.val
  right : (reg s 3).val = v.val
  leftSize : (reg s 6).val = q.forest.massAt u
  rightSize : (reg s 9).val = q.forest.massAt v

set_option linter.unusedSimpArgs false in
private theorem run_sizes (input : Input M) (s : State M)
    {B : Banks n m workCap} {q : MergeState n m} {edge : Fin n} {join : Fin m}
    (req : Request B edge join s) (src : Columns B q s.data)
    (u v : Fin n) (left : (reg s 2).val = u.val) (right : (reg s 7).val = v.val) :
    ∃ t, run (massPhase (hi := hi) (hw := hw)).code input 7 (Phase.initial s) = some ⟨t, 7⟩ ∧
      Sizes q u v t ∧ Kept s t ∧ t.data = s.data := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have l : I.reg 2 = u.val := left
  have r : I.reg 7 = v.val := right
  have count : I.reg 0 = n := req.originalCount
  have base : I.reg 11 = B.base := req.base
  have fit := B.fits
  have lu := u.isLt
  have rv := v.isLt
  have leftWord : I.cell (B.base + n + u.val) = some (q.forest.massAt u) := src.size u
  have rightWord : I.cell (B.base + n + v.val) = some (q.forest.massAt v) := src.size v
  have safe : Fits workCap (massOps (bits := bits)) I := by
    simp (disch := decide) only [massOps, Fits, Op.fits, Op.eval, regSame, regOther, cellReg,
      l, r, count, base, leftWord, rightWord, Option.isSome_some, Option.getD_some, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s massOps initial safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_⟩, ?_, sameData initial out.2⟩
  · rw [out.1, RamLayoutStraight.eval_reg_eq massOps I 2 (by simp [massOps, Op.destination]), l]
  · rw [out.1]
    simp (disch := decide) only [eval, massOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, l, r, count, base, leftWord, rightWord, Option.getD_some] <;> rfl
  · rw [out.1]
    simp (disch := decide) only [eval, massOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, l, r, count, base, leftWord, rightWord, Option.getD_some] <;> rfl
  · rw [out.1]
    simp (disch := decide) only [eval, massOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, cellReg, l, r, count, base, leftWord, rightWord, Option.getD_some] <;> rfl
  · intro j mem
    apply Fin.ext
    rw [out.1, RamLayoutStraight.eval_reg_eq]
    · rfl
    · simp only [protectedRegs, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h | h | h | h <;> subst j <;> simp [massOps, Op.destination]

private def orientPicks : List Pick :=
  [⟨false, 9, 6, 7, 3, 2⟩, ⟨false, 9, 6, 8, 2, 3⟩]

private def orientPhase : Phase M :=
  pipelinePhase (orientPicks.map Pick.phase)

/-- A tie chooses the second representative, as in the array model. -/
def orientation (q : MergeState n m) (u v : Fin n) : Fin n × Fin n :=
  if q.forest.massAt v < q.forest.massAt u then (v,u) else (u,v)

private theorem run_orient (input : Input M) (s : State M) {q : MergeState n m} {u v : Fin n}
    (sizes : Sizes q u v s) :
    let pair := orientation q u v
    ∃ t work, work ≤ 11 ∧
      run (orientPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t 7).val = pair.1.val ∧ (reg t 8).val = pair.2.val ∧
      (reg t 6).val = q.forest.massAt u ∧ (reg t 9).val = q.forest.massAt v ∧
      Kept s t ∧ t.data = s.data := by
  intro pair
  obtain ⟨a, steps, bound, ran, regs, data⟩ :=
    RamEndpointSelect.run_picks input s orientPicks
  obtain ⟨t, _, finalRegs, finalData, exec, _, _⟩ := run_pipeline ran
  have view (r : Fin 15) := MicroTableBuild.linked_register_eq finalRegs r
  refine ⟨t, steps, bound, ?_, ?_, ?_, ?_, ?_, ?_, finalData.trans data⟩
  · simpa only [orientPhase, pipelinePhase_code] using exec
  · rw [view, regs 7]
    change _ = (orientation q u v).1.val
    by_cases smaller : q.forest.massAt v < q.forest.massAt u <;>
      simp [orientPicks, Pick.eval, orientation, sizes.left, sizes.right, sizes.leftSize, sizes.rightSize, smaller]
  · rw [view, regs 8]
    change _ = (orientation q u v).2.val
    by_cases smaller : q.forest.massAt v < q.forest.massAt u <;>
      simp [orientPicks, Pick.eval, orientation, sizes.left, sizes.right, sizes.leftSize, sizes.rightSize, smaller]
  · rw [view, regs 6]
    exact sizes.leftSize
  · rw [view, regs 9]
    exact sizes.rightSize
  · intro j mem
    apply Fin.ext
    rw [view, regs j]
    simp only [protectedRegs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h | h | h | h | h <;> subst j <;> rfl

private def sumPhase : Phase M :=
  RamLayoutStraight.phase [Op.add 6 6 9]

private theorem run_sum (input : Input M) (s : State M)
    (fit : (reg s 6).val + (reg s 9).val < 2 ^ bits) :
    ∃ t, run (sumPhase (hi := hi) (hw := hw)).code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      (reg t 6).val = (reg s 6).val + (reg s 9).val ∧
      (∀ j, j ≠ 6 → reg t j = reg s j) ∧ t.data = s.data := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s [Op.add 6 6 9] initial
    ⟨fit, trivial⟩
  refine ⟨t, ran, (out.1 6).trans (regSame I _ _), ?_, sameData initial out.2⟩
  intro r ne
  exact Fin.ext ((out.1 r).trans (regOther I _ _ _ ne))

private theorem merge_oriented (q : MergeState n m) (x y edge : Fin n) (join : Fin m)
    (different : q.component x ≠ q.component y) :
    let pair := orientation q (q.component x) (q.component y)
    (q.merge x y edge join).1 = q.connect pair.1 pair.2 edge join := by
  unfold MergeState.merge orientation
  dsimp only [MergeState.component]
  have ne : (q.forest.find x).1 ≠ (q.forest.find y).1 := different
  rw [ite_eq_right ne]
  by_cases swap : q.forest.massAt (q.forest.find y).1 < q.forest.massAt (q.forest.find x).1
  · simp only [swap, ite_true, ite_eq_right (Nat.not_le_of_lt swap)]
  · simp only [swap, ite_false, ite_eq_left (Nat.le_of_not_gt swap)]

private theorem orientation_sum (q : MergeState n m) (u v : Fin n) :
    let p := orientation q u v
    q.forest.massAt p.2 + q.forest.massAt p.1 = q.forest.massAt u + q.forest.massAt v := by
  unfold orientation
  split
  · rfl
  · exact Nat.add_comm _ _

private def findPairPhase : Phase M := pipelinePhase findPhases

def mergePhase : Phase M :=
  pipelinePhase [findPairPhase, massPhase, orientPhase, sumPhase, commitPhase]

/-- The word-RAM union starts with endpoint IDs and a merge ID in
registers. It performs two logarithmic finds, compares sizes with the
array model's tie rule, and writes that model's exact next columns. -/
theorem run_merge (input : Input M) (s : State M) {B : Banks n m workCap}
    {q : MergeState n m} (ok : q.forest.Valid) (x y edge : Fin n) (join : Fin m)
    (different : q.component x ≠ q.component y)
    (req : Request B edge join s) (src : Columns B q s.data)
    (left : (reg s 2).val = x.val) (right : (reg s 3).val = y.val) :
    ∃ t work states, work ≤ 12 * (n.log2 + 1) + 48 ∧
      run (mergePhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (mergePhase (hi := hi) (hw := hw)).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      Columns B (q.merge x y edge join).1 t.data ∧ Request B edge join t ∧
      reg t 14 = reg s 14 ∧
      (∀ j, j < B.base ∨ B.limit ≤ j → t.data[j]? = s.data[j]?) := by
  let u := q.component x
  let v := q.component y
  let pair := orientation q u v
  obtain ⟨a, wa, costA, pairPhases, uA, vA, keptA, sameA⟩ :=
    run_find_pair input s ok x y edge join req src left right
  obtain ⟨b, _, bRegs, bMem, findRun, _, _⟩ := run_pipeline pairPhases
  have findB : run (findPairPhase (hi := hi) (hw := hw)).code input wa (Phase.initial s) = some ⟨b, wa⟩ := by
    simpa only [findPairPhase, pipelinePhase_code] using findRun
  have keptB : Kept s b := by
    intro j mem
    rw [MicroTableBuild.linked_register_eq bRegs j, keptA j mem]
  have sameB := bMem.trans sameA
  have uB : (reg b 2).val = u.val := by rw [MicroTableBuild.linked_register_eq bRegs 2]; exact uA
  have vB : (reg b 7).val = v.val := by rw [MicroTableBuild.linked_register_eq bRegs 7]; exact vA
  obtain ⟨c, readC, sizes, keptC, sameC⟩ :=
    run_sizes input b (req.carry keptB) (by rw [sameB]; exact src) u v uB vB
  obtain ⟨d, wd, costD, sorted, loser, winner, sizeU, sizeV, keptD, sameD⟩ :=
    run_orient input c sizes
  have mergeEq : (q.merge x y edge join).1 = q.connect pair.1 pair.2 edge join :=
    merge_oriented q x y edge join different
  have massOK := (q.merge_spec ok x y edge join different).1
  change (q.merge x y edge join).1.forest.Valid at massOK
  rw [mergeEq] at massOK
  have budget := massOK.mass_le pair.2
  change ((q.forest.attach pair.1 pair.2).massAt pair.2) ≤ n at budget
  rw [Forest.mass_attach, ite_eq_left rfl] at budget
  have sumEq : q.forest.massAt pair.2 + q.forest.massAt pair.1 =
      q.forest.massAt u + q.forest.massAt v := orientation_sum q u v
  have fit := B.fits
  have nodePos : 0 < m := Nat.zero_lt_of_lt join.isLt
  have safeSum : (reg d 6).val + (reg d 9).val < 2 ^ bits := by
    rw [sizeU, sizeV, ← sumEq]
    omega
  obtain ⟨e, sumE, sum, eRest, sameE⟩ := run_sum input d safeSum
  have keptE := move_frame (by decide : (6 : Fin 15) ∉ protectedRegs) eRest
  have preservedE := (((keptB.trans keptC).trans keptD).trans keptE)
  have dataE := ((sameE.trans sameD).trans sameC).trans sameB
  have reqE := req.carry preservedE
  have ready : Ready B q pair.1 pair.2 edge join e :=
    ⟨reqE.originalCount, reqE.nodeCount, reqE.base,
      by rw [eRest 7 (show (7 : Fin 15) ≠ 6 from by decide), loser],
      by rw [eRest 8 (show (8 : Fin 15) ≠ 6 from by decide), winner],
      by rw [sum, sizeU, sizeV, sumEq],
      reqE.join, reqE.edge⟩
  obtain ⟨f, commit, cols, fRegs, fMem⟩ := run_commit input e ready (by rw [dataE]; exact src)
  have exec : PhasesRun input [findPairPhase, massPhase, orientPhase, sumPhase, commitPhase]
      s (Phase.initial f) (wa + (7 + (wd + (2 + (20 + 1))))) :=
    .cons findB (.cons readC (.cons sorted (.cons sumE (.cons commit .nil))))
  obtain ⟨t, states, regsT, memT, runT, trace, peak⟩ := run_pipeline exec
  have keptF : Kept e f := by
    intro j mem
    apply fRegs
    simp only [protectedRegs, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    rcases mem with h | h | h | h | h | h <;> subst j <;> decide
  have keptT : Kept s t := by
    intro j mem
    exact (MicroTableBuild.linked_register_eq regsT j).trans
      ((preservedE.trans keptF) j mem)
  simp only [← pipelinePhase_code] at runT trace
  refine ⟨t, wa + (7 + (wd + (2 + (20 + 1)))), states, by omega,
    runT, trace, peak, ?_, req.carry keptT, keptT 14 (by decide), ?_⟩
  · rw [memT, Phase.initial_data, mergeEq]
    exact cols
  · intro j outside
    rw [memT, Phase.initial_data, fMem j outside, dataE]

open LabelledQuotient

/-- On a certified sorted prefix the two finds cannot agree. The
packed merge builds exactly the next array state of the sweep. -/
theorem run_sweep_step {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) (O : Order root) (i : Fin (n - 1))
    (input : Input M) (s : State M) (B : Banks n (nodeCount n) workCap)
    (req : Request B (O.edge i) (joinId i) s)
    (src : Columns B (sweep parent O i.val).1 s.data)
    (child : (reg s 2).val = (O.edge i).val)
    (parentId : (reg s 3).val = (parent (O.edge i)).val) :
    ∃ t work states, work ≤ 12 * (n.log2 + 1) + 48 ∧
      run (mergePhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (mergePhase (hi := hi) (hw := hw)).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      Columns B (sweep parent O (i.val + 1)).1 t.data ∧
      Request B (O.edge i) (joinId i) t ∧ reg t 14 = reg s 14 ∧
      (∀ j, j < B.base ∨ B.limit ≤ j → t.data[j]? = s.data[j]?) := by
  have ready := (sweep_valid T O i.val (Nat.le_of_lt i.isLt)).1
  have distinct := distinct_ends T i ready
  rw [sweep_step]
  exact run_merge input s ready.forest (O.edge i) (parent (O.edge i))
    (O.edge i) (joinId i) distinct req src child parentId

end PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge
