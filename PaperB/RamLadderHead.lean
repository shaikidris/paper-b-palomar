module

public import PaperB.RamLadderPacked

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamLadder

open LabelledQuotient LadderHeights ExtendedLadder
open RamProgram
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_branchLt_true step_branchLt_false sub_val_exact)
open WordOps (add_no_wrap)

variable {bits inputCap workCap N : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Registers shared by the scanner and the inlined row writer.
    Register 9 carries the running output address. -/
structure ScanRegisters (B : Banks N workCap) (O : RowBanks N workCap) (root : Fin N)
    (s : State M) : Prop where
  directory : (reg s 0).val = O.directory
  parentBase : (reg s 1).val = B.parentBase
  depthBase : (reg s 2).val = B.depthBase
  bottomBase : (reg s 3).val = B.bottomBase
  childBase : (reg s 4).val = B.childBase
  zero : (reg s 5).val = 0
  count : (reg s 6).val = N
  one : (reg s 7).val = 1
  rootReg : (reg s 14).val = root.val

theorem ScanRegisters.keep {B : Banks N workCap} {O : RowBanks N workCap} {root : Fin N}
    {s t : State M} (old : ScanRegisters B O root s)
    (stable : ∀ r : Fin 15, r.val < 8 ∨ r = 14 → reg t r = reg s r) :
    ScanRegisters B O root t where
  directory := (congrArg Fin.val (stable 0 (by decide))).trans old.directory
  parentBase := (congrArg Fin.val (stable 1 (by decide))).trans old.parentBase
  depthBase := (congrArg Fin.val (stable 2 (by decide))).trans old.depthBase
  bottomBase := (congrArg Fin.val (stable 3 (by decide))).trans old.bottomBase
  childBase := (congrArg Fin.val (stable 4 (by decide))).trans old.childBase
  zero := (congrArg Fin.val (stable 5 (by decide))).trans old.zero
  count := (congrArg Fin.val (stable 6 (by decide))).trans old.count
  one := (congrArg Fin.val (stable 7 (by decide))).trans old.one
  rootReg := (congrArg Fin.val (stable 14 (by decide))).trans old.rootReg

def ScanLive (r : Fin 15) : Prop := r.val < 10 ∨ r = 14

instance (r : Fin 15) : Decidable (ScanLive r) := by
  unfold ScanLive
  infer_instance

theorem scanLive_ne (r d : Fin 15) (live : ScanLive r) (low : 10 ≤ d.val) (top : d.val < 14) :
    r ≠ d := by
  intro eq
  subst r
  rcases live with below | equal
  · omega
  · subst d
    exact (by decide : ¬ (14 : Nat) < 14) top

/-- Compare two vertex IDs for equality using the two unsigned branches. -/
def branchUnlessEq (x y : Fin 15) (entry different equal : Nat) : List (Instr bits 15) :=
  [.branchLt x y different (entry + 1), .branchLt y x different equal]

theorem test_equality (input : Input M) {code : Program M} {s : State M}
    {x y : Fin 15} {entry different equal a b : Nat}
    (place : Placed code entry (branchUnlessEq x y entry different equal))
    (pc : s.pc = entry) (next : entry + 1 < code.size)
    (diffFits : different < code.size) (eqFits : equal < code.size)
    (left : (reg s x).val = a) (right : (reg s y).val = b) :
    ∃ t ticks, ticks ≤ 2 ∧ Steps code input ticks s t ∧
      t.pc = (if a = b then equal else different) ∧
      (∀ r, reg t r = reg s r) ∧ t.data = s.data := by
  have first : code[s.pc]? = some (.branchLt x y different (entry + 1)) := by
    rw [pc, ← Nat.add_zero entry]
    exact place 0 _ rfl
  by_cases less : a < b
  · obtain ⟨t, step, loc, keep, data⟩ := step_branchLt_true (input := input) first
      (by rw [left, right]; exact less) diffFits
    exact ⟨t, 1, by decide, .cons step (.zero t), by rw [ite_eq_right (Nat.ne_of_lt less)]; exact loc, keep, data⟩
  · obtain ⟨u, step, loc, keep, data⟩ := step_branchLt_false (input := input) first
      (by rw [left, right]; omega) next
    have second : code[u.pc]? = some (.branchLt y x different equal) := by
      rw [loc]
      exact place 1 _ rfl
    by_cases greater : b < a
    · obtain ⟨t, back, done, survives, same⟩ := step_branchLt_true (input := input) second
        (by rw [keep x, keep y, left, right]; exact greater) diffFits
      refine ⟨t, 2, by decide, .cons step (.cons back (.zero t)), ?_, ?_, same.trans data⟩
      · rw [ite_eq_right (Nat.ne_of_gt greater)]
        exact done
      · intro r
        rw [survives r, keep r]
    · obtain ⟨t, back, done, survives, same⟩ := step_branchLt_false (input := input) second
        (by rw [keep x, keep y, left, right]; omega) eqFits
      refine ⟨t, 2, by decide, .cons step (.cons back (.zero t)), ?_, ?_, same.trans data⟩
      · rw [ite_eq_left (show a = b by omega)]
        exact done
      · intro r
        rw [survives r, keep r]

def headBody (entry skip : Nat) : List (Instr bits 15) :=
  branchUnlessEq 8 14 entry (entry + 2) (entry + 8) ++
    indexedDataRead 10 1 8 ++ indexedDataRead 11 4 10 ++
    branchUnlessEq 8 11 (entry + 6) (entry + 8) skip

/-- At the end of the head test the PC selects exactly one of the
    row-preparation block and the scan increment. -/
theorem select_head (input : Input M) {code : Program M} {s : State M}
    {entry skip : Nat} {B : Banks N workCap} {O : RowBanks N workCap}
    {root v : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    {order : Order root parent} {rows : Rows N}
    (place : Placed code entry (headBody entry skip)) (pc : s.pc = entry)
    (next : entry + 8 < code.size) (skipFits : skip < code.size)
    (regs : ScanRegisters B O root s) (vReg : (reg s 8).val = v.val)
    (tree : TreeAt B root parent depth order s.data) (table : RowsAt B root rows s.data) :
    ∃ t ticks, ticks ≤ 8 ∧ Steps code input ticks s t ∧
      t.pc = (if IsHead root parent rows v then entry + 8 else skip) ∧
      (∀ r : Fin 15, ScanLive r → reg t r = reg s r) ∧ t.data = s.data := by
  have rootTest : Placed code entry (branchUnlessEq 8 14 entry (entry + 2) (entry + 8)) :=
    placedTwo (by rw [← Nat.add_zero entry]; exact place 0 _ rfl) (place 1 _ rfl)
  obtain ⟨a, rootWork, rootBound, testRoot, apc, keepA, dataA⟩ :=
    test_equality input rootTest pc (by omega) (by omega) next vReg regs.rootReg
  by_cases rootEq : v = root
  · have isHead : IsHead root parent rows v := .inl rootEq
    refine ⟨a, rootWork, by omega, testRoot, ?_, fun r _ => keepA r, dataA⟩
    rw [apc, ite_eq_left isHead, ite_eq_left (congrArg Fin.val rootEq)]
  · have rootDifferent : v.val ≠ root.val := fun eq => rootEq (Fin.ext eq)
    rw [ite_eq_right rootDifferent] at apc
    have parentPlace : Placed code (entry + 2) (indexedDataRead 10 1 8) :=
      placedTwo (place 2 _ rfl) (by rw [Nat.add_assoc]; exact place 3 _ rfl)
    have parentFit : B.parentBase + v.val < workCap := by
      have := B.parentBefore
      have := B.bottomBefore
      have := B.childFits
      have := v.isLt
      omega
    obtain ⟨b, parentRead, bpc, bParent, keepB, dataB⟩ :=
      readOfCells input parentPlace apc (by omega)
        (by rw [keepA 1, regs.parentBase]) (by rw [keepA 8, vReg])
        parentFit (by rw [dataA]; exact tree.parent v)
    have childPlace : Placed code (entry + 4) (indexedDataRead 11 4 10) :=
      placedTwo (place 4 _ rfl) (by rw [Nat.add_assoc]; exact place 5 _ rfl)
    have childFit : B.childBase + (parent v).val < workCap :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (parent v).isLt _) B.childFits
    obtain ⟨c, childRead, cpc, cChild, keepC, dataC⟩ :=
      readOfCells input childPlace (by omega) (by omega)
        (by rw [keepB 4 (by decide : (4 : Fin 15) ≠ 10), keepA 4, regs.childBase])
        bParent childFit (by rw [dataB, dataA]; exact table.child (parent v))
    have childTest : Placed code (entry + 6) (branchUnlessEq 8 11 (entry + 6) (entry + 8) skip) :=
      placedTwo (place 6 _ rfl) (by rw [Nat.add_assoc]; exact place 7 _ rfl)
    obtain ⟨t, childWork, childBound, testChild, tpc, keepT, dataT⟩ :=
      test_equality input childTest (by omega) (by omega) next skipFits
        (by rw [keepC 8 (by decide : (8 : Fin 15) ≠ 11), keepB 8 (by decide : (8 : Fin 15) ≠ 10),
          keepA 8, vReg]) cChild
    have path : Steps code input (rootWork + 2 + 2 + childWork) s t :=
      ((testRoot.append parentRead).append childRead).append testChild
    refine ⟨t, rootWork + 2 + 2 + childWork, by omega, path, ?_, ?_,
      dataT.trans (dataC.trans (dataB.trans dataA))⟩
    · rw [tpc]
      by_cases eq : v.val = encodeChild root (rows[(parent v).val]'(parent v).isLt).child
      · have notHead : ¬ IsHead root parent rows v := by
          intro head
          exact ((isHead_iff_encoded (bits := bits) (inputCap := inputCap) (workCap := workCap) v).mp head).elim rootEq (fun h => h eq.symm)
        rw [ite_eq_left eq, ite_eq_right notHead]
      · have isHead : IsHead root parent rows v :=
          (isHead_iff_encoded (bits := bits) (inputCap := inputCap) (workCap := workCap) v).mpr (.inr (Ne.symm eq))
        rw [ite_eq_right eq, ite_eq_left isHead]
    · intro r live
      rw [keepT r, keepC r (scanLive_ne r 11 live (by decide) (by decide)),
        keepB r (scanLive_ne r 10 live (by decide) (by decide)), keepA r]

end PaperB.StaticLookup.RamLadder
