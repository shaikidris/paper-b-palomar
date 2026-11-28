module

public import PaperB.StaticEulerOffsets
public import PaperB.RamForestProgram

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

/-! The fixed word-RAM scatter body for a prepared tree row. It writes
the vertex's first position, the entry visit, and the return visit. -/

namespace PaperB.StaticLookup.RamEulerScatter

open LabelledQuotient
open RamProgram
open RamForestProgram (layout)
open WordOps (add_no_wrap)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Registers 0 through 7 hold the two bases, vertex, parent, entry,
exclusive stop, depth and unit constant. Registers 8 through 10 are scratch. -/
def rowCode : Program M :=
  #[.add 8 4 4, .sub 8 8 6, .add 9 5 5, .sub 9 9 6, .sub 9 9 7,
    .add 10 1 2, .storeData 10 8, .add 10 0 8, .storeData 10 2,
    .add 10 0 9, .storeData 10 3, .halt]

private theorem writePair {entry : Nat} {tmp base index src : Fin 15}
    (input : Input M) {s : State M}
    (fetch₀ : (rowCode (hi := hi) (hw := hw))[entry]? = some (.add tmp base index))
    (fetch₁ : (rowCode (hi := hi) (hw := hw))[entry + 1]? = some (.storeData tmp src))
    (pc : s.pc = entry) (next : entry + 2 < 12) (distinct : src ≠ tmp)
    (fits : (reg s base).val + (reg s index).val < workCap) :
    ∃ t, Steps rowCode input 2 s t ∧ t.pc = entry + 2 ∧
      (t.data[(reg s base).val + (reg s index).val]?).map Fin.val = some (reg s src).val ∧
      (∀ address, address ≠ (reg s base).val + (reg s index).val → t.data[address]? = s.data[address]?) ∧
      (∀ r, r ≠ tmp → reg t r = reg s r) := by
  have codeAt : Placed (rowCode (hi := hi) (hw := hw)) entry (indexedDataWrite tmp base index src) := by
    intro i op read
    have bound : i < 2 := (List.getElem?_eq_some_iff.mp read).1
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have eq := Option.some.inj read
      rw [Nat.add_zero, fetch₀, eq]
    · have eq := Option.some.inj read
      rw [fetch₁, eq]
  obtain ⟨t, path, loc, written, _, frame⟩ := indexedDataWrite_steps
    (input := input) codeAt pc (by exact next) distinct fits
  refine ⟨t, path, loc, ?_, ?_, frame⟩
  · rw [written, Array.getElem?_set_self (by rw [s.data_size]; exact fits)]
    rfl
  · intro address other
    rw [written, Array.getElem?_set_ne (by rw [s.data_size]; exact fits) (Ne.symm other)]

private theorem sub_val_exact {x y : Machine.Word bits} (le : y.val ≤ x.val) :
    (WordOps.sub x y).val = x.val - y.val := by
  rw [WordOps.sub_val, show 2 ^ bits + x.val - y.val = (x.val - y.val) + 2 ^ bits by omega,
    Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt)

/-- The five arithmetic instructions use addition and subtraction only. -/
private theorem computeOffsets (input : Input M) (s : State M) (pc : s.pc = 0)
    (unit : (reg s 7).val = 1)
    (enterFits : (reg s 4).val + (reg s 4).val < 2 ^ bits)
    (stopFits : (reg s 5).val + (reg s 5).val < 2 ^ bits)
    (enterDepth : (reg s 6).val ≤ (reg s 4).val + (reg s 4).val)
    (returnDepth : (reg s 6).val + 1 ≤ (reg s 5).val + (reg s 5).val) :
    ∃ t, Steps rowCode input 5 s t ∧ t.pc = 5 ∧
      (reg t 8).val = 2 * (reg s 4).val - (reg s 6).val ∧
      (reg t 9).val = 2 * (reg s 5).val - (reg s 6).val - 1 ∧
      (∀ r : Fin 15, r ≠ 8 → r ≠ 9 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := rowCode (hi := hi) (hw := hw)
  have size : code.size = 12 := rfl
  obtain ⟨a, stA, pcA, valA, keepA, dataA⟩ := step_add_at (input := input)
    (code := code) (s := s) (dst := 8) (lhs := 4) (rhs := 4)
    (by rw [pc]; rfl) (by rw [pc, size]; decide)
  have doubledEntry := (congrArg Fin.val valA).trans (add_no_wrap _ _ enterFits)
  obtain ⟨b, stB, pcB, valB, keepB, dataB⟩ := step_sub_at (input := input)
    (code := code) (s := a) (dst := 8) (lhs := 8) (rhs := 6)
    (by rw [pcA, pc]; rfl) (by rw [pcA, pc, size]; decide)
  have depA := keepA 6 (by decide : (6 : Fin 15) ≠ 8)
  have entAtB : (reg b 8).val = 2 * (reg s 4).val - (reg s 6).val := by
    rw [valB, sub_val_exact (by rw [doubledEntry, depA]; exact enterDepth), doubledEntry, depA, Nat.two_mul]
  obtain ⟨c, stC, pcC, valC, keepC, dataC⟩ := step_add_at (input := input)
    (code := code) (s := b) (dst := 9) (lhs := 5) (rhs := 5)
    (by rw [pcB, pcA, pc]; rfl) (by rw [pcB, pcA, pc, size]; decide)
  have stopB : reg b 5 = reg s 5 := (keepB 5 (by decide : (5 : Fin 15) ≠ 8)).trans (keepA 5 (by decide : (5 : Fin 15) ≠ 8))
  have doubledStop : (reg c 9).val = (reg s 5).val + (reg s 5).val := by
    rw [valC, stopB, add_no_wrap _ _ stopFits]
  obtain ⟨d, stD, pcD, valD, keepD, dataD⟩ := step_sub_at (input := input)
    (code := code) (s := c) (dst := 9) (lhs := 9) (rhs := 6)
    (by rw [pcC, pcB, pcA, pc]; rfl) (by rw [pcC, pcB, pcA, pc, size]; decide)
  have depC : reg c 6 = reg s 6 :=
    (keepC 6 (by decide : (6 : Fin 15) ≠ 9)).trans ((keepB 6 (by decide : (6 : Fin 15) ≠ 8)).trans depA)
  have beforeReturn : (reg d 9).val = (reg s 5).val + (reg s 5).val - (reg s 6).val := by
    rw [valD, sub_val_exact (by rw [doubledStop, depC]; omega), doubledStop, depC]
  obtain ⟨e, stE, pcE, valE, keepE, dataE⟩ := step_sub_at (input := input)
    (code := code) (s := d) (dst := 9) (lhs := 9) (rhs := 7)
    (by rw [pcD, pcC, pcB, pcA, pc]; rfl) (by rw [pcD, pcC, pcB, pcA, pc, size]; decide)
  have unitD : (reg d 7).val = 1 := by
    rw [keepD 7 (by decide : (7 : Fin 15) ≠ 9), keepC 7 (by decide : (7 : Fin 15) ≠ 9), keepB 7 (by decide : (7 : Fin 15) ≠ 8), keepA 7 (by decide : (7 : Fin 15) ≠ 8), unit]
  refine ⟨e, .cons stA (.cons stB (.cons stC (.cons stD (.cons stE (.zero e))))),
    by rw [pcE, pcD, pcC, pcB, pcA, pc], ?_, ?_, ?_, dataE.trans (dataD.trans (dataC.trans (dataB.trans dataA)))⟩
  · rw [keepE 8 (by decide : (8 : Fin 15) ≠ 9), keepD 8 (by decide : (8 : Fin 15) ≠ 9), keepC 8 (by decide : (8 : Fin 15) ≠ 9), entAtB]
  · rw [valE, sub_val_exact (by rw [unitD, beforeReturn]; omega), beforeReturn, unitD, Nat.two_mul]
  · intro r other8 other9
    rw [keepE r other9, keepD r other9, keepC r other9, keepB r other8, keepA r other8]

/-- Inputs are one tree row and two disjoint output regions. The return
slot of the root can be kept as a temporary final cell and omitted at
sealing. -/
structure PreparedRow {N : Nat} (root : Fin N) (parent : Fin N → Fin N) (depth : Fin N → Nat)
    (v : Fin N) (s : State M) (eulerBase firstBase : Nat) : Prop where
  pc : s.pc = 0
  euler : (reg s 0).val = eulerBase
  first : (reg s 1).val = firstBase
  vertex : (reg s 2).val = v.val
  up : (reg s 3).val = (parent v).val
  entry : (reg s 4).val = LabelledQuotient.entry root parent depth v
  stop : (reg s 5).val = LabelledQuotient.entry root parent depth v +
    (dfsSubtree root parent depth v).length
  depthWord : (reg s 6).val = depth v
  one : (reg s 7).val = 1
  roomEuler : eulerBase + 2 * N ≤ workCap
  roomFirst : firstBase + N ≤ workCap
  separate : eulerBase + 2 * N ≤ firstBase ∨ firstBase + N ≤ eulerBase
  unsigned : 2 * (LabelledQuotient.entry root parent depth v +
    (dfsSubtree root parent depth v).length) < 2 ^ bits

/-- The fixed body takes eleven instructions and writes exactly its
three destinations for every prepared row of a valid tree. -/
theorem writeEulerRow {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (input : Input M) {v : Fin N} {s : State M} {eulerBase firstBase : Nat}
    (row : PreparedRow root parent depth v s eulerBase firstBase) :
    let ent := enterOffset root parent depth v
    let ret := returnOffset root parent depth v
    ∃ t, Steps rowCode input 11 s t ∧ t.pc = 11 ∧
      (t.data[firstBase + v.val]?).map Fin.val = some ent ∧
      (t.data[eulerBase + ent]?).map Fin.val = some v.val ∧
      (t.data[eulerBase + ret]?).map Fin.val = some (parent v).val ∧
      (∀ a, a ≠ firstBase + v.val → a ≠ eulerBase + ent → a ≠ eulerBase + ret → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, r ≠ 8 → r ≠ 9 → r ≠ 10 → reg t r = reg s r) := by
  intro ent ret
  obtain ⟨entOK, retOK, enterHere, returnHere, noUnderflow1, noUnderflow2⟩ := treeEvents_offsets tree v
  have wordLen : (treeEvents root parent depth root).length = 2 * N :=
    (treeEvents_exact tree root).1.trans (congrArg (2 * ·) (length_dfsPreorder tree))
  rw [wordLen] at entOK retOK
  change ent < 2 * N at entOK
  change ret < 2 * N at retOK
  have diff : ent ≠ ret := by
    intro eq
    have same : (⟨ent, wordLen.symm ▸ entOK⟩ : Fin (treeEvents root parent depth root).length) =
        ⟨ret, wordLen.symm ▸ retOK⟩ := Fin.ext eq
    have bad := enterHere.symm.trans ((congrArg (fun i : Fin (treeEvents root parent depth root).length =>
      (treeEvents root parent depth root)[i.val]) same).trans returnHere)
    cases bad
  obtain ⟨a, start, pcA, entA, retA, keepA, dataA⟩ := computeOffsets input s row.pc row.one
    (by rw [row.entry]; have := row.unsigned; rw [Nat.mul_add, Nat.two_mul] at this; omega)
    (by rw [row.stop]; exact Nat.two_mul _ ▸ row.unsigned)
    (by rw [row.depthWord, row.entry, ← Nat.two_mul]; exact noUnderflow1)
    (by rw [row.depthWord, row.stop, ← Nat.two_mul]; exact noUnderflow2)
  rw [row.entry, row.depthWord] at entA
  rw [row.stop, row.depthWord] at retA
  change (reg a 8).val = ent at entA
  change (reg a 9).val = ret at retA
  have firstA : (reg a 1).val + (reg a 2).val = firstBase + v.val := by
    rw [keepA 1 (by decide) (by decide), keepA 2 (by decide) (by decide), row.first, row.vertex]
  obtain ⟨b, stamp, pcB, firstB, frameB, keepB⟩ := writePair input (s := a) (entry := 5)
    (tmp := 10) (base := 1) (index := 2) (src := 8) rfl rfl pcA (by decide) (by decide)
    (by rw [firstA]; have := row.roomFirst; have := v.isLt; omega)
  have eulerB : (reg b 0).val = eulerBase := by rw [keepB 0 (by decide), keepA 0 (by decide) (by decide), row.euler]
  have slotB : (reg b 0).val + (reg b 8).val = eulerBase + ent := by
    rw [eulerB, keepB 8 (by decide), entA]
  obtain ⟨c, visit, pcC, entC, frameC, keepC⟩ := writePair input (s := b) (entry := 7)
    (tmp := 10) (base := 0) (index := 8) (src := 2) rfl rfl pcB (by decide) (by decide)
    (by rw [slotB]; have := row.roomEuler; omega)
  have slotC : (reg c 0).val + (reg c 9).val = eulerBase + ret := by
    rw [keepC 0 (by decide), eulerB, keepC 9 (by decide), keepB 9 (by decide), retA]
  obtain ⟨t, returnVisit, pcT, retT, frameT, keepT⟩ := writePair input (s := c) (entry := 9)
    (tmp := 10) (base := 0) (index := 9) (src := 3) rfl rfl pcC (by decide) (by decide)
    (by rw [slotC]; have := row.roomEuler; omega)
  have separate (p : Nat) (fit : p < 2 * N) : firstBase + v.val ≠ eulerBase + p := by
    have := v.isLt
    rcases row.separate with left | right <;> omega
  have firstFinal : (t.data[firstBase + v.val]?).map Fin.val = some ent := by
    rw [frameT _ (by rw [slotC]; exact separate ret retOK),
      frameC _ (by rw [slotB]; exact separate ent entOK), ← firstA, firstB, entA]
  have entFinal : (t.data[eulerBase + ent]?).map Fin.val = some v.val := by
    rw [frameT _ (by rw [slotC]; omega), ← slotB, entC, keepB 2 (by decide),
      keepA 2 (by decide) (by decide), row.vertex]
  have retFinal : (t.data[eulerBase + ret]?).map Fin.val = some (parent v).val := by
    rw [← slotC, retT, keepC 3 (by decide), keepB 3 (by decide), keepA 3 (by decide) (by decide), row.up]
  refine ⟨t, ((start.append stamp).append visit).append returnVisit, pcT, firstFinal, entFinal, retFinal, ?_, ?_⟩
  · intro addr noFirst noEnter noReturn
    rw [frameT addr (by rwa [slotC]), frameC addr (by rwa [slotB]), frameB addr (by rwa [firstA]), dataA]
  · intro r other8 other9 other10
    rw [keepT r other10, keepC r other10, keepB r other10, keepA r other8 other9]

end PaperB.StaticLookup.RamEulerScatter
