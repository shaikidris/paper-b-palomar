module

public import PaperB.RamPairCandidate

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamPairKey

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamDataSliceAdapter (liftReg)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (regEq memory_eq)
open RamLayoutStraight (Op Image Fits eval eval_reg_eq)
open RamLadder (atCell)
open RamEndpointRows (Banks)
open RamCanonicalDrops (Numbering)
open RetainedProperLoss (encodeBackPair encodeBackPair_eq_iff)
open _root_.EX24.PreStep (boundedJumpParent)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def skip : Phase M := opsPhase []
private def zero : Phase M := opsPhase [.constant 0 0]

private def second (a b : Fin 15) : Phase M :=
  Compare.branch (liftReg b) (liftReg a) zero.code skip.code

private def retain (a b : Fin 15) : Phase M :=
  Compare.branch (liftReg a) (liftReg b) zero.code (second a b).code

private def regKeep (s t : State M) : Prop :=
  ∀ r : Fin 15, r ≠ 0 → (image t).reg r = (image s).reg r

private theorem run_zero (input : Input M) (s : State M) :
    ∃ t, run (zero (hi := hi) (hw := hw)).code input 2 (Phase.initial s) = some ⟨t,2⟩ ∧
      (image t).reg 0 = 0 ∧ regKeep s t ∧ t.data = s.data := by
  have safe : Fits workCap ([.constant 0 0] : List (Op bits)) (image s) := ⟨trivial,trivial⟩
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t,ran,?_,?_, memory_eq eq (fun _ => rfl)⟩
  · rw [eq]; rfl
  · intro r other
    rw [eq]
    exact eval_reg_eq _ _ _ (by simpa [Op.destination] using other)

private theorem run_skip (input : Input M) (s : State M) :
    ∃ t, run (skip (hi := hi) (hw := hw)).code input 1 (Phase.initial s) = some ⟨t,1⟩ ∧
      image t = image s ∧ t.data = s.data := by
  obtain ⟨t, ran, eq⟩ := run_ops input s [] trivial
  exact ⟨t,ran,eq,memory_eq eq (fun _ => rfl)⟩

private theorem test_lt (input : Input M) (s : State M) (a b : Fin 15)
    (yes no : Phase M) {t : State M} {work : Nat}
    (runIt : run (if (image s).reg a < (image s).reg b then yes.code else no.code)
      input work (Phase.initial s) = some ⟨t,work⟩) :
    ∃ u, run (Compare.branch (liftReg a) (liftReg b) yes.code no.code).code
      input (work+2) (Phase.initial s) = some ⟨u,work+2⟩ ∧ u.regs = t.regs ∧ u.data = t.data :=
  Compare.run_branch input s (liftReg a) (liftReg b) yes.code no.code runIt

private theorem run_second (input : Input M) (s : State M) (a b : Fin 15) :
    ∃ t work, work ≤ 4 ∧ run (second a b).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      (image t).reg 0 = (if (image s).reg b < (image s).reg a then 0 else (image s).reg 0) ∧
      regKeep s t ∧ t.data = s.data := by
  by_cases less : (image s).reg b < (image s).reg a
  · obtain ⟨u, ran, out, frame, mem⟩ := run_zero input s
    have exec : run (if (image s).reg b < (image s).reg a then zero.code else skip.code)
        input 2 (Phase.initial s) = some ⟨u,2⟩ := by rwa [ite_eq_left less]
    obtain ⟨t, step, regs, data⟩ := test_lt input s b a zero skip exec
    exact ⟨t,4,by decide,step, by rw [ite_eq_left less, regEq regs 0, out],
      fun r h => (regEq regs r).trans (frame r h), data.trans mem⟩
  · obtain ⟨u, ran, eq, mem⟩ := run_skip input s
    have exec : run (if (image s).reg b < (image s).reg a then zero.code else skip.code)
        input 1 (Phase.initial s) = some ⟨u,1⟩ := by rwa [ite_eq_right less]
    obtain ⟨t, step, regs, data⟩ := test_lt input s b a zero skip exec
    exact ⟨t,3,by decide,step,by rw [ite_eq_right less, regEq regs 0, eq],
      fun r _ => (regEq regs r).trans (congrArg (fun V : Image => V.reg r) eq), data.trans mem⟩

private theorem run_retain (input : Input M) (s : State M) (a b : Fin 15) :
    ∃ t work, work ≤ 6 ∧ run (retain a b).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      (image t).reg 0 = (if (image s).reg a = (image s).reg b then (image s).reg 0 else 0) ∧
      regKeep s t ∧ t.data = s.data := by
  by_cases less : (image s).reg a < (image s).reg b
  · obtain ⟨u, ran, out, frame, mem⟩ := run_zero input s
    have exec : run (if (image s).reg a < (image s).reg b then zero.code else (second a b).code)
        input 2 (Phase.initial s) = some ⟨u,2⟩ := by rwa [ite_eq_left less]
    obtain ⟨t, step, regs, data⟩ := test_lt input s a b zero (second a b) exec
    exact ⟨t,4,by decide,step,by rw [ite_eq_right (Nat.ne_of_lt less), regEq regs 0, out],
      fun r h => (regEq regs r).trans (frame r h), data.trans mem⟩
  · obtain ⟨u, work, cost, ran, out, frame, mem⟩ := run_second input s a b
    have exec : run (if (image s).reg a < (image s).reg b then zero.code else (second a b).code)
        input work (Phase.initial s) = some ⟨u,work⟩ := by rwa [ite_eq_right less]
    obtain ⟨t, step, regs, data⟩ := test_lt input s a b zero (second a b) exec
    refine ⟨t,work+2,by omega,step,?_,fun r h => (regEq regs r).trans (frame r h),data.trans mem⟩
    rw [regEq regs 0, out]
    by_cases equal : (image s).reg a = (image s).reg b
    · rw [ite_eq_left equal, ite_eq_right (by omega)]
    · rw [ite_eq_right equal, ite_eq_left (by omega)]

private def loadOps : List (Op bits) :=
  [.add 6 4 0, .read 6 6, .add 7 5 0, .read 7 7]

private def compareKeys : Phase M := (opsPhase loadOps).link ((retain 2 6).link (retain 3 7))

/-- A zero candidate needs no key reads. A positive candidate survives
only if both of the stored key words agree with the request. -/
def phase : Phase M := Compare.branch (liftReg 8) (liftReg 0) compareKeys.code skip.code

private theorem run_compare (word : workCap < 2^bits) (input : Input M) (s : State M)
    {id leftBase rightBase x y : Nat}
    (candidate : (image s).reg 0 = id) (left : (image s).reg 4 = leftBase) (right : (image s).reg 5 = rightBase)
    (leftRoom : leftBase+id < workCap) (rightRoom : rightBase+id < workCap)
    (leftAt : atCell s.data (leftBase+id) x) (rightAt : atCell s.data (rightBase+id) y) :
    ∃ t work, work ≤ 17 ∧ run (compareKeys (hi := hi) (hw := hw)).code input work (Phase.initial s) =
      some ⟨t,work⟩ ∧
      (image t).reg 0 = (if (image s).reg 2 = x ∧ (image s).reg 3 = y then id else 0) ∧
      t.data = s.data := by
  have hx : (image s).cell (leftBase+id) = some x := leftAt
  have hy : (image s).cell (rightBase+id) = some y := rightAt
  have safe : Fits workCap (loadOps (bits := bits)) (image s) := by
    simp [loadOps, Fits, Op.fits, Op.eval, Image.setReg, candidate, left, right,
      leftRoom, rightRoom, hx, hy]
    omega
  obtain ⟨u, ranU, eq⟩ := run_ops input s (loadOps (bits := bits)) safe
  have ux : (image u).reg 6 = x := by
    rw [eq]; simp [eval, loadOps, Op.eval, Image.setReg, candidate, left, hx]
  have uy : (image u).reg 7 = y := by
    rw [eq]; simp [eval, loadOps, Op.eval, Image.setReg, candidate, right, hy]
  obtain ⟨v, wv, cv, ranV, outV, kv, mv⟩ := run_retain input u 2 6
  obtain ⟨z, wz, cz, ranZ, outZ, _, mz⟩ := run_retain input v 3 7
  let secondHalf : Phase M := (retain 2 6).link (retain 3 7)
  obtain ⟨p, _, rp, mp, runP, _, _⟩ := run_linked_pair (retain 2 6) (retain 3 7).code
    (Nat.zero_lt_of_lt (retain (hi := hi) (hw := hw) 3 7).haltFits) ranV ranZ
  obtain ⟨t, _, rt, mt, ran, _, _⟩ := run_linked_pair (opsPhase loadOps) secondHalf.code
    (Nat.zero_lt_of_lt secondHalf.haltFits) ranU runP
  refine ⟨t,5+(wv+wz),by omega,ran,?_,mt.trans (mp.trans (mz.trans (mv.trans (memory_eq eq (fun _ => rfl)))))⟩
  rw [regEq (rt.trans rp) 0, outZ, kv 3 (by decide), kv 7 (by decide), outV, ux, uy]
  rw [show (image u).reg 0 = id from (congrArg (fun V : Image => V.reg 0) eq).trans candidate]
  have agree : ∀ r ∈ ([2,3] : List (Fin 15)), (image u).reg r = (image s).reg r := by
    intro r h
    rw [eq]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl <;> rfl
  rw [agree 2 (by decide), agree 3 (by decide)]
  by_cases h : (image s).reg 2 = x <;>
    by_cases k : (image s).reg 3 = y <;> simp [h,k]

theorem run_phase (word : workCap < 2^bits) (input : Input M) (s : State M)
    {id leftBase rightBase x y : Nat}
    (candidate : (image s).reg 0 = id) (left : (image s).reg 4 = leftBase)
    (right : (image s).reg 5 = rightBase) (zeroTest : (image s).reg 8 = 0)
    (readable : 0 < id → leftBase+id < workCap ∧ rightBase+id < workCap ∧
      atCell s.data (leftBase+id) x ∧ atCell s.data (rightBase+id) y) :
    ∃ t work, work ≤ 19 ∧ run (phase (hi := hi) (hw := hw)).code input work (Phase.initial s) =
      some ⟨t,work⟩ ∧
      (image t).reg 0 = (if (image s).reg 2 = x ∧ (image s).reg 3 = y then id else 0) ∧
      t.data = s.data := by
  by_cases positive : 0 < id
  · obtain ⟨roomL, roomR, readL, readR⟩ := readable positive
    obtain ⟨u, work, cost, ran, out, mem⟩ := run_compare word input s candidate left right roomL roomR readL readR
    have test : (image s).reg 8 < (image s).reg 0 := by rwa [zeroTest, candidate]
    have exec : run (if (image s).reg 8 < (image s).reg 0 then compareKeys.code else skip.code)
        input work (Phase.initial s) = some ⟨u,work⟩ := by rwa [ite_eq_left test]
    obtain ⟨t, ranT, regs, data⟩ := test_lt input s 8 0 compareKeys skip exec
    exact ⟨t,work+2,by omega,ranT,(regEq regs 0).trans out,data.trans mem⟩
  · have empty : id = 0 := by omega
    have test : ¬ (image s).reg 8 < (image s).reg 0 := by rwa [zeroTest,candidate]
    obtain ⟨u, ran, eq, mem⟩ := run_skip input s
    have exec : run (if (image s).reg 8 < (image s).reg 0 then compareKeys.code else skip.code)
        input 1 (Phase.initial s) = some ⟨u,1⟩ := by rwa [ite_eq_right test]
    obtain ⟨t, ranT, regs, data⟩ := test_lt input s 8 0 compareKeys skip exec
    exact ⟨t,3,by decide,ranT,by rw [regEq regs 0, eq, candidate, empty]; split <;> rfl,data.trans mem⟩

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F}

def accepted (D : Numbering H rank F valid) (A : CutPair H) (v : Option (Fin F.size)) :
    Option (Fin F.size) :=
  v.filter (fun i => decide (D.left i.val = A.fst.val+1 ∧ D.right i.val = A.snd.val))

theorem accepted_some_iff (D : Numbering H rank F valid) (A : CutPair H)
    (v : Option (Fin F.size)) (i : Fin F.size) :
    accepted D A v = some i ↔ v = some i ∧ D.key i.val = some A := by
  have keys : (D.left i.val = A.fst.val+1 ∧ D.right i.val = A.snd.val) ↔
      D.key i.val = some A := by
    rw [← encodeBackPair_eq_iff]
    change (D.left i.val = (encodeBackPair (some A)).1 ∧
      D.right i.val = (encodeBackPair (some A)).2) ↔ _
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  cases v with
  | none => simp [accepted]
  | some c =>
    by_cases same : c = i
    · subst c
      simp [accepted, keys]
    · simp [accepted, same]

/-- Compare the actual two packed key words for a candidate row. -/
theorem run_native (D : Numbering H rank F valid) (K : Banks F.size workCap)
    (word : workCap < 2^bits) (input : Input M) (s : State M)
    (keyL : ∀ v : Fin F.size, atCell s.data (K.left+v.val) (D.left v.val))
    (keyR : ∀ v : Fin F.size, atCell s.data (K.right+v.val) (D.right v.val))
    (A : CutPair H) (v : Option (Fin F.size))
    (codeAt : (image s).reg 0 = RamPairCandidate.resultCode v)
    (left : (image s).reg 4 = K.left) (right : (image s).reg 5 = K.right)
    (zeroTest : (image s).reg 8 = 0)
    (x : (image s).reg 2 = A.fst.val+1) (y : (image s).reg 3 = A.snd.val) :
    ∃ t work, work ≤ 19 ∧ run (phase (hi := hi) (hw := hw)).code input work (Phase.initial s) =
      some ⟨t,work⟩ ∧ (image t).reg 0 = RamPairCandidate.resultCode (accepted D A v) ∧
      t.data = s.data := by
  cases v with
  | none =>
    have id : (image s).reg 0 = 0 := codeAt
    have unread : 0 < 0 → K.left+0 < workCap ∧ K.right+0 < workCap ∧
        atCell s.data (K.left+0) 0 ∧ atCell s.data (K.right+0) 0 :=
      fun h => (Nat.lt_irrefl _ h).elim
    obtain ⟨t, w, cost, ran, out, same⟩ := run_phase word input s id left right zeroTest unread
    exact ⟨t,w,cost,ran,by simpa [accepted,RamPairCandidate.resultCode] using out,same⟩
  | some v =>
    have id : (image s).reg 0 = v.val := codeAt
    have roomL : K.left+v.val < workCap := by have := K.leftBefore; have := K.fits; have := v.isLt; omega
    have roomR : K.right+v.val < workCap := by have := K.rightBefore; have := K.fits; have := v.isLt; omega
    obtain ⟨t, w, cost, ran, out, same⟩ := run_phase word input s id left right zeroTest
      (fun _ => ⟨roomL,roomR,keyL v,keyR v⟩)
    refine ⟨t,w,cost,ran,?_ ,same⟩
    rw [out, x, y]
    unfold accepted RamPairCandidate.resultCode
    by_cases matched : D.left v.val = A.fst.val+1 ∧ D.right v.val = A.snd.val
    · have reverse : A.fst.val+1 = D.left v.val ∧ A.snd.val = D.right v.val :=
        ⟨matched.1.symm, matched.2.symm⟩
      simp only [Option.filter_some, decide_eq_true matched, ↓reduceIte, Option.map_some, Option.getD_some,
        ite_eq_left reverse]
    · have reverse : ¬ (A.fst.val+1 = D.left v.val ∧ A.snd.val = D.right v.val) :=
        fun h => matched ⟨h.1.symm,h.2.symm⟩
      simp only [Option.filter_some, decide_eq_false matched, Bool.false_eq_true, ↓reduceIte,
        Option.map_none, Option.getD_none, ite_eq_right reverse]

end PaperB.StaticLookup.RamPairKey
