module

public import PaperB.StaticSparseMinimum
public import PaperB.RamForestSweepBase
public import PaperB.RamForestPhaseLink

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.MacroDoubleCell

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_imm_at step_mov_at step_branchLt_true step_branchLt_false mapHaltToGoto linked_return_of_halt_map)
open WordOps (add_no_wrap)
open Machine (Word)

variable {bits inputCap workCap blocks width : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Fill one sparse row cell by comparing the preceding row's two
winners. An incomplete interval copies the left word. -/
def cellCode : Program M :=
  #[.add 6 1 3, .loadData 6 6, .add 7 3 4, .branchLt 7 5 4 12,
    .add 7 1 7, .loadData 7 7, .add 8 0 6, .loadData 8 8, .add 9 0 7,
    .loadData 9 9, .branchLt 9 8 11 12, .mov 6 7, .add 10 2 3, .storeData 10 6, .halt]

def cellPhase : Phase M :=
  Phase.ofLast (cellCode (hi := hi) (hw := hw)) 14 rfl rfl rfl

structure Banks (blocks cap : Nat) where
  depths : Nat
  oldRow : Nat
  newRow : Nat
  depthsFit : depths + blocks ≤ cap
  oldFit : oldRow + blocks ≤ cap
  newFit : newRow + blocks ≤ cap

structure Sources (B : Banks blocks workCap) (values : Fin blocks → Nat)
    (row : SparseMinimumRow values width) (data : Array (Word bits)) : Prop where
  depth : ∀ j : Fin blocks, (data[B.depths + j.val]?).map Fin.val = some (values j)
  cell : ∀ j : Fin blocks, (data[B.oldRow + j.val]?).map Fin.val = some (row.atStart j).val

private theorem twice_atStart {values : Fin blocks → Nat} (row : SparseMinimumRow values width)
    (pos : 0 < width) (j : Fin blocks) :
    (row.double pos).atStart j =
      if inside : j.val + width < blocks then
        smallerIndex values (row.atStart j) (row.atStart ⟨j.val + width, inside⟩)
      else row.atStart j := by
  simp only [SparseMinimumRow.atStart, SparseMinimumRow.double, Array.getElem_ofFn]

private theorem readPair (input : Input M) {s : State M}
    {j value : Nat} {d base index : Fin 15}
    (pc : s.pc = j) (fetch₀ : (cellCode (hi := hi) (hw := hw))[j]? = some (.add d base index))
    (fetch₁ : (cellCode (hi := hi) (hw := hw))[j + 1]? = some (.loadData d d))
    (next : j + 2 < 15) (fits : (reg s base).val + (reg s index).val < workCap)
    (cell : (s.data[(reg s base).val + (reg s index).val]?).map Fin.val = some value) :
    ∃ t, Steps (cellCode (hi := hi) (hw := hw)) input 2 s t ∧ t.pc = j + 2 ∧
      (reg t d).val = value ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  let code := cellCode (hi := hi) (hw := hw)
  have size : code.size = 15 := rfl
  have placed : Placed code j (indexedDataRead d base index) := by
    intro k op word
    have inside : k < 2 := (List.getElem?_eq_some_iff.mp word).1
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.add_zero, fetch₀, Option.some.inj word]
    · rw [fetch₁, Option.some.inj word]
  obtain ⟨t, path, loc, done, keep, data⟩ := indexedDataRead_steps
    (input := input) (code := code) placed pc (by rwa [size]) fits
  have decoded := congrArg (Option.map Fin.val) done
  rw [cell] at decoded
  exact ⟨t, path, loc, Option.some.inj decoded, keep, data⟩

private theorem pick {B : Banks blocks workCap} {values : Fin blocks → Nat}
    {row : SparseMinimumRow values width} (pos : 0 < width) (input : Input M) (j : Fin blocks)
    {s : State M} (pc : s.pc = 0) (S : Sources B values row s.data)
    (depth : (reg s 0).val = B.depths) (source : (reg s 1).val = B.oldRow)
    (index : (reg s 3).val = j.val) (span : (reg s 4).val = width) (count : (reg s 5).val = blocks)
    (wide : j.val + width < 2 ^ bits) :
    ∃ t work, work ≤ 12 ∧ Steps (cellCode (hi := hi) (hw := hw)) input work s t ∧ t.pc = 12 ∧
      (reg t 6).val = ((row.double pos).atStart j).val ∧
      (∀ r : Fin 15, r.val < 6 ∨ 10 ≤ r.val → reg t r = reg s r) ∧ t.data = s.data := by
  let code := cellCode (hi := hi) (hw := hw)
  have size : code.size = 15 := rfl
  let left := row.atStart j
  have head : (reg s 1).val + (reg s 3).val = B.oldRow + j.val := by rw [source, index]
  obtain ⟨a, readLeft, apc, leftA, ak, ad⟩ := readPair input (j := 0) (base := 1) (index := 3) (d := 6)
    pc rfl rfl (by decide) (by
      rw [head]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) B.oldFit)
    (by rw [head]; exact S.cell j)
  obtain ⟨v, add, vpc, rightIndex, vk, vd⟩ := step_add_at (input := input) (code := code)
    (s := a) (dst := 7) (lhs := 3) (rhs := 4)
    (by rw [apc]; rfl) (by rw [apc, size]; exact (by decide : 3 < 15))
  have jA : (reg a 3).val = j.val := by rw [ak 3 (by decide), index]
  have widthA : (reg a 4).val = width := by rw [ak 4 (by decide), span]
  have unsigned : (reg a 3).val + (reg a 4).val < 2 ^ bits := by rwa [jA, widthA]
  have rightV : (reg v 7).val = j.val + width := by
    rw [rightIndex, add_no_wrap _ _ unsigned, jA, widthA]
  have countV : (reg v 5).val = blocks := by rw [vk 5 (by decide : (5 : Fin 15) ≠ 7), ak 5 (by decide), count]
  have vpc' : v.pc = 3 := by rw [vpc, apc]
  have sameV := vd.trans ad
  have started : Steps code input 3 s v := readLeft.append (.cons add (.zero v))
  have leftV : (reg v 6).val = left.val := by rw [vk 6 (by decide : (6 : Fin 15) ≠ 7), leftA]
  have stable (r : Fin 15) (live : r.val < 6 ∨ 10 ≤ r.val) : reg v r = reg s r := by
    have n7 : r ≠ 7 := fun e => by subst r; exact (by decide : ¬ ((7 : Fin 15).val < 6 ∨ 10 ≤ (7 : Fin 15).val)) live
    have n6 : r ≠ 6 := fun e => by subst r; exact (by decide : ¬ ((6 : Fin 15).val < 6 ∨ 10 ≤ (6 : Fin 15).val)) live
    exact (vk r n7).trans (ak r n6)
  by_cases inside : j.val + width < blocks
  · let rightIndex : Fin blocks := ⟨j.val + width, inside⟩
    let right := row.atStart rightIndex
    obtain ⟨p, yes, ppc, pk, pd⟩ := step_branchLt_true (input := input) (code := code)
      (s := v) (x := 7) (y := 5) (yesPC := 4) (noPC := 12)
      (by rw [vpc']; rfl) (by rwa [rightV, countV]) (by rw [size]; decide)
    have ptr : (reg p 1).val + (reg p 7).val = B.oldRow + rightIndex.val := by
      rw [pk 1, stable 1 (Or.inl (by decide)), source, pk 7, rightV]
    obtain ⟨q, readRight, qpc, rightQ, qk, qd⟩ := readPair input (j := 4) (base := 1) (index := 7) (d := 7)
      ppc rfl rfl (by decide) (by rw [ptr]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) B.oldFit)
      (by rw [ptr, pd, sameV]; exact S.cell rightIndex)
    have leftPtr : (reg q 0).val + (reg q 6).val = B.depths + left.val := by
      rw [qk 0 (by decide), pk 0, stable 0 (Or.inl (by decide)), depth, qk 6 (by decide), pk 6, leftV]
    have dataQ := qd.trans (pd.trans sameV)
    obtain ⟨u, readDepthLeft, upc, lval, uk, ud⟩ := readPair input (j := 6) (base := 0) (index := 6) (d := 8)
      qpc rfl rfl (by decide) (by rw [leftPtr]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left left.isLt _) B.depthsFit)
      (by rw [leftPtr, dataQ]; exact S.depth left)
    have rightPtr : (reg u 0).val + (reg u 7).val = B.depths + right.val := by
      rw [uk 0 (by decide), qk 0 (by decide), pk 0, stable 0 (Or.inl (by decide)), depth,
        uk 7 (by decide), rightQ]
    have dataU := ud.trans dataQ
    obtain ⟨w, readDepthRight, wpc, rval, wk, wd⟩ := readPair input (j := 8) (base := 0) (index := 7) (d := 9)
      upc rfl rfl (by decide) (by rw [rightPtr]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left right.isLt _) B.depthsFit)
      (by rw [rightPtr, dataU]; exact S.depth right)
    have leftW : (reg w 8).val = values left := by rw [wk 8 (by decide), lval]
    have dataW := wd.trans dataU
    have wFrame (r : Fin 15) (live : r.val < 6 ∨ 10 ≤ r.val) : reg w r = reg s r := by
      have away (d : Fin 15) (lo : 6 ≤ d.val) (hi : d.val < 10) : r ≠ d := fun e => by subst r; omega
      rw [wk r (away 9 (by decide) (by decide)), uk r (away 8 (by decide) (by decide)),
        qk r (away 7 (by decide) (by decide)), pk r, stable r live]
    have first : Steps code input 10 s w :=
      (((started.append (.cons yes (.zero p))).append readRight).append readDepthLeft).append readDepthRight
    have candidate : (row.double pos).atStart j = smallerIndex values left right := by
      rw [twice_atStart, dite_eq_left inside]
    by_cases better : values right < values left
    · obtain ⟨x, test, xpc, xk, xd⟩ := step_branchLt_true (input := input) (code := code)
        (s := w) (x := 9) (y := 8) (yesPC := 11) (noPC := 12)
        (by rw [wpc]; rfl) (by rwa [rval, leftW]) (by rw [size]; decide)
      obtain ⟨t, save, loc, best, tk, td⟩ := step_mov_at (input := input) (code := code)
        (s := x) (d := 6) (src := 7) (by rw [xpc]; rfl) (by rw [xpc, size]; decide)
      refine ⟨t, 12, by decide, first.append (.cons test (.cons save (.zero t))), by rw [loc, xpc], ?_, ?_,
        td.trans (xd.trans dataW)⟩
      · rw [best, xk 7, wk 7 (by decide), uk 7 (by decide), rightQ,
          candidate, smallerIndex, ite_eq_right (Nat.not_le_of_gt better)]
      · intro r live
        have different : r ≠ 6 := fun e => by subst r; omega
        rw [tk r different, xk r, wFrame r live]
    · obtain ⟨t, test, loc, tk, td⟩ := step_branchLt_false (input := input) (code := code)
        (s := w) (x := 9) (y := 8) (yesPC := 11) (noPC := 12)
        (by rw [wpc]; rfl) (by rw [rval, leftW]; exact Nat.le_of_not_lt better) (by rw [size]; decide)
      refine ⟨t, 11, by decide, first.append (.cons test (.zero t)), loc, ?_,
        fun r live => (tk r).trans (wFrame r live), td.trans dataW⟩
      rw [tk 6, wk 6 (by decide), uk 6 (by decide), qk 6 (by decide), pk 6, leftV,
        candidate, smallerIndex, ite_eq_left (Nat.le_of_not_lt better)]
  · obtain ⟨t, no, loc, tk, td⟩ := step_branchLt_false (input := input) (code := code)
      (s := v) (x := 7) (y := 5) (yesPC := 4) (noPC := 12)
      (by rw [vpc']; rfl) (by rw [rightV, countV]; exact Nat.le_of_not_lt inside) (by rw [size]; decide)
    refine ⟨t, 4, by decide, started.append (.cons no (.zero t)), loc, ?_,
      fun r live => (tk r).trans (stable r live), td.trans sameV⟩
    rw [tk 6, leftV, twice_atStart, dite_eq_right inside]

/-- Produce one exact cell of the doubled row, including the short-end
case. The trace charges the guard, indexed reads, comparison, write and
halt, and changes no other arena word. -/
theorem run_cellPhase (B : Banks blocks workCap) (values : Fin blocks → Nat)
    (row : SparseMinimumRow values width) (pos : 0 < width) (j : Fin blocks)
    (input : Input M) (s : State M) (S : Sources B values row s.data)
    (depth : (reg s 0).val = B.depths) (source : (reg s 1).val = B.oldRow)
    (dest : (reg s 2).val = B.newRow) (index : (reg s 3).val = j.val)
    (span : (reg s 4).val = width) (count : (reg s 5).val = blocks)
    (wide : j.val + width < 2 ^ bits) :
    ∃ t states work, work ≤ 15 ∧
      run (cellPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (cellPhase (hi := hi) (hw := hw)).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (t.data[B.newRow + j.val]?).map Fin.val = some ((row.double pos).atStart j).val ∧
      (∀ addr, addr ≠ B.newRow + j.val → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, r.val < 6 ∨ 11 ≤ r.val → reg t r = reg s r) := by
  let code := cellCode (hi := hi) (hw := hw)
  have size : code.size = 15 := rfl
  obtain ⟨u, work, bound, selected, loc, chosen, saved, data⟩ :=
    pick pos input j (s := Phase.initial s) rfl S depth source index span count wide
  have placed : Placed code 12 (indexedDataWrite 10 2 3 6) := by
    intro k op word
    have fit : k < 2 := (List.getElem?_eq_some_iff.mp word).1
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact congrArg some (Option.some.inj word)
    · exact congrArg some (Option.some.inj word)
  have address : (reg u 2).val + (reg u 3).val = B.newRow + j.val := by
    rw [saved 2 (Or.inl (by decide)), saved 3 (Or.inl (by decide))]
    change (reg s 2).val + (reg s 3).val = _
    rw [dest, index]
  have fits : (reg u 2).val + (reg u 3).val < workCap := by
    rw [address]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) B.newFit
  obtain ⟨t, write, tpc, stored, _, keep⟩ := indexedDataWrite_steps (input := input) (code := code)
    placed loc (by rw [size]; decide) (by decide : (6 : Fin 15) ≠ 10) fits
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  have exec := (selected.append write).halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace exec
  refine ⟨t, states, work + 2 + 1, by omega, exec, trace, trace.peak_eq, ?_, ?_, ?_⟩
  · rw [← address, stored, Array.getElem?_set_self (by rw [u.data_size]; exact fits)]
    exact congrArg some chosen
  · intro addr untouched
    rw [stored, Array.getElem?_set_ne (by rw [u.data_size]; exact fits) (by rwa [address, ne_comm]), data, Phase.initial_data]
  · intro r live
    have other : r ≠ (10 : Fin 15) := fun eq => by subst r; exact (by decide : ¬ ((10 : Fin 15).val < 6 ∨ 11 ≤ (10 : Fin 15).val)) live
    have stable : r.val < 6 ∨ 10 ≤ r.val := by omega
    exact (keep r other).trans (saved r stable)

private def rowHead (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 3 0, .imm 14 ⟨1, wide⟩, .branchLt 3 5 3 20]
private def rowTail : Program M := #[.add 3 3 14, .goto 2, .halt]

/-- An entire doubled row is one loop around the fixed cell phase. -/
def rowCode (wide : 1 < 2 ^ bits) : Program M :=
  rowHead (hi := hi) (hw := hw) wide ++
    (cellCode (hi := hi) (hw := hw)).map (mapHaltToGoto 3 18) ++ rowTail (hi := hi) (hw := hw)

private theorem rowSize (wide : 1 < 2 ^ bits) : (rowCode (hi := hi) (hw := hw) wide).size = 21 := by
  simp only [rowCode, Array.size_append, Array.size_map]
  rfl

private theorem rowMiddle (wide : 1 < 2 ^ bits) :
    (rowHead (hi := hi) (hw := hw) wide ++
      (cellCode (hi := hi) (hw := hw)).map (mapHaltToGoto 3 18)).size = 18 := by
  simp only [Array.size_append, Array.size_map]
  rfl

private theorem rowFetchHead (wide : 1 < 2 ^ bits) (j : Nat) (fit : j < 3) :
    (rowCode (hi := hi) (hw := hw) wide)[j]? = (rowHead (hi := hi) (hw := hw) wide)[j]? := by
  unfold rowCode
  rw [Array.getElem?_append_left (by rw [rowMiddle]; omega), Array.getElem?_append_left fit]

private theorem rowFetchTail (wide : 1 < 2 ^ bits) (j : Nat) :
    (rowCode (hi := hi) (hw := hw) wide)[18 + j]? = (rowTail (hi := hi) (hw := hw))[j]? := by
  unfold rowCode
  rw [Array.getElem?_append_right (by rw [rowMiddle]; omega), show 18 + j -
    ((rowHead (hi := hi) (hw := hw) wide) ++
      (cellCode (hi := hi) (hw := hw)).map (mapHaltToGoto 3 18)).size = j by
    simp only [Array.size_append, Array.size_map]
    change 18 + j - 18 = j
    omega]

private theorem rowFetchCell (wide : 1 < 2 ^ bits) (i : Nat) (op : Instr bits 15)
    (fetch : (cellCode (hi := hi) (hw := hw))[i]? = some op) :
    (rowCode (hi := hi) (hw := hw) wide)[3 + i]? = some (mapHaltToGoto 3 18 op) := by
  have inside : i < 15 := (Array.getElem?_eq_some_iff.mp fetch).1
  unfold rowCode
  rw [Array.getElem?_append_left (by rw [rowMiddle]; omega),
    Array.getElem?_append_right (by change 3 ≤ 3 + i; omega)]
  rw [show 3 + i - (rowHead (hi := hi) (hw := hw) wide).size = i by
    change 3 + i - 3 = i
    omega]
  rw [Array.getElem?_map, fetch]
  rfl

def rowPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (rowCode (hi := hi) (hw := hw) wide) 20 (rowSize wide)
    ((rowFetchTail wide 2).trans rfl) (by
      simp only [rowCode, Array.toList_append, Array.toList_map, rowHead, cellCode, rowTail]
      rfl)

def rowCallerRegister (r : Fin 15) : Prop := r.val < 3 ∨ r.val = 4 ∨ r.val = 5 ∨ (11 ≤ r.val ∧ r.val < 14)

private theorem callerRegister_ne {r changed : Fin 15} (held : rowCallerRegister r)
    (scratch : changed.val = 3 ∨ changed.val = 14) : r ≠ changed := by
  intro eq
  subst r
  unfold rowCallerRegister at held
  omega

private theorem init_row (wide : 1 < 2 ^ bits) (input : Input M) (s : State M) :
    ∃ t, Steps (rowCode (hi := hi) (hw := hw) wide) input 2 (Phase.initial s) t ∧ t.pc = 2 ∧
      (reg t 3).val = 0 ∧ (reg t 14).val = 1 ∧ t.data = s.data ∧
      (∀ r : Fin 15, rowCallerRegister r → reg t r = reg s r) := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have size : code.size = 21 := rowSize wide
  let start := Phase.initial s
  have pc : start.pc = 0 := rfl
  obtain ⟨a, init, apc, zero, ak, ad⟩ := step_imm_at (input := input) (code := code)
    (s := start) (d := 3) (w := 0)
    ((rowFetchHead wide 0 (by decide)).trans rfl) (by rw [pc, size]; decide)
  obtain ⟨t, set1, loc, one, tk, td⟩ := step_imm_at (input := input) (code := code)
    (s := a) (d := 14) (w := ⟨1, wide⟩)
    (by rw [apc, pc]; exact (rowFetchHead wide 1 (by decide)).trans rfl)
    (by rw [apc, pc, size]; decide)
  refine ⟨t, .cons init (.cons set1 (.zero t)), by rw [loc, apc, pc], ?_, by rw [one], td.trans ad, ?_⟩
  · rw [tk 3 (by decide), zero]; rfl
  · intro r live
    exact (tk r (callerRegister_ne live (Or.inr rfl))).trans (ak r (callerRegister_ne live (Or.inl rfl)))

private theorem write_cell (B : Banks blocks workCap) {values : Fin blocks → Nat}
    (row : SparseMinimumRow values width) (pos : 0 < width) (j : Fin blocks)
    (wide : 1 < 2 ^ bits) (input : Input M) {s : State M} (S : Sources B values row s.data)
    (pc : s.pc = 2) (depth : (reg s 0).val = B.depths) (source : (reg s 1).val = B.oldRow)
    (dest : (reg s 2).val = B.newRow) (index : (reg s 3).val = j.val)
    (span : (reg s 4).val = width) (count : (reg s 5).val = blocks) (unit : (reg s 14).val = 1)
    (word : blocks + width ≤ 2 ^ bits) :
    ∃ t work, work ≤ 18 ∧ Steps (rowCode (hi := hi) (hw := hw) wide) input work s t ∧ t.pc = 2 ∧
      (reg t 3).val = j.val + 1 ∧ (reg t 14).val = 1 ∧
      (t.data[B.newRow + j.val]?).map Fin.val = some ((row.double pos).atStart j).val ∧
      (∀ addr, addr ≠ B.newRow + j.val → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, rowCallerRegister r → reg t r = reg s r) := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have size : code.size = 21 := rowSize wide
  obtain ⟨a, next, apc, ak, ad⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 3) (y := 5) (yesPC := 3) (noPC := 20)
    (by rw [pc]; exact (rowFetchHead wide 2 (by decide)).trans rfl)
    (by rw [index, count]; exact j.isLt) (by rw [size]; decide)
  obtain ⟨u, _, work, bound, ran, _, _, written, frame, keep⟩ :=
    run_cellPhase B values row pos j input a (by rw [ad]; exact S)
      (by rw [ak 0, depth]) (by rw [ak 1, source]) (by rw [ak 2, dest])
      (by rw [ak 3, index]) (by rw [ak 4, span]) (by rw [ak 5, count])
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt _) word)
  have linked : Steps code input work (relocateStatePC 3 (Phase.initial a)) {u with pc := 18} :=
    linked_return_of_halt_map (entry := 3) (ret := 18) ran (rowFetchCell wide) (by rw [size]; decide)
  have origin : relocateStatePC 3 (Phase.initial a) = a := by
    change {a with pc := 3} = a
    rw [← apc]
  rw [origin] at linked
  let after : State M := {u with pc := 18}
  obtain ⟨d, bump, dpc, advanced, dk, dd⟩ := step_add_at (input := input) (code := code)
    (s := after) (dst := 3) (lhs := 3) (rhs := 14)
    ((rowFetchTail wide 0).trans rfl) (by rw [size]; exact (by decide : 19 < 21))
  let t : State M := {d with pc := 2}
  have jump : step code input d = some (.next t) :=
    step_goto_at (by rw [show d.pc = 19 from dpc]; exact (rowFetchTail wide 1).trans rfl)
      (by rw [size]; decide)
  have oldI : (reg after 3).val = j.val := by
    change (reg u 3).val = _
    rw [keep 3 (Or.inl (by decide)), ak 3, index]
  have oldOne : (reg after 14).val = 1 := by
    change (reg u 14).val = _
    rw [keep 14 (Or.inr (by decide)), ak 14, unit]
  have bumpFit : (reg after 3).val + (reg after 14).val < 2 ^ bits := by
    rw [oldI, oldOne]
    exact Nat.lt_of_le_of_lt j.isLt (count ▸ (reg s 5).isLt)
  have data : t.data = u.data := dd
  refine ⟨t, 1 + work + 2, by omega,
    ((Steps.cons next (Steps.zero a)).append linked).append (.cons bump (.cons jump (.zero t))),
    rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change (reg d 3).val = _
    rw [advanced, add_no_wrap _ _ bumpFit, oldI, oldOne]
  · change (reg d 14).val = _
    rw [dk 14 (by decide : (14 : Fin 15) ≠ 3)]
    exact oldOne
  · rw [data]; exact written
  · intro addr other
    rw [data, frame addr other, ad]
  · intro r live
    have stable : r.val < 6 ∨ 11 ≤ r.val := by unfold rowCallerRegister at live; omega
    change reg d r = _
    exact (dk r (callerRegister_ne live (Or.inl rfl))).trans ((keep r stable).trans (ak r))

/-- Advance a complete sparse table row with a linear instruction and
word-space bound. The old row and depth bank are read in place. -/
theorem run_rowPhase (B : Banks blocks workCap) (values : Fin blocks → Nat)
    (row : SparseMinimumRow values width) (pos : 0 < width)
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M) (S : Sources B values row s.data)
    (depth : (reg s 0).val = B.depths) (source : (reg s 1).val = B.oldRow)
    (dest : (reg s 2).val = B.newRow) (span : (reg s 4).val = width) (count : (reg s 5).val = blocks)
    (depthBefore : B.depths + blocks ≤ B.newRow) (sourceBefore : B.oldRow + blocks ≤ B.newRow)
    (word : blocks + width ≤ 2 ^ bits) :
    ∃ t states work, work ≤ 18 * blocks + 4 ∧
      run (rowPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (rowPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ j : Fin blocks, (t.data[B.newRow + j.val]?).map Fin.val = some ((row.double pos).atStart j).val) ∧
      (∀ addr, (addr < B.newRow ∨ B.newRow + blocks ≤ addr) → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, rowCallerRegister r → reg t r = reg s r) := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have size : code.size = 21 := rowSize wide
  have scan : ∀ k ≤ blocks, ∃ t work, work ≤ 18 * k + 2 ∧
      Steps code input work (Phase.initial s) t ∧ t.pc = 2 ∧ (reg t 3).val = k ∧ (reg t 14).val = 1 ∧
      (∀ j : Fin blocks, j.val < k → (t.data[B.newRow + j.val]?).map Fin.val =
        some ((row.double pos).atStart j).val) ∧
      (∀ addr, (addr < B.newRow ∨ B.newRow + k ≤ addr) → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, rowCallerRegister r → reg t r = reg s r) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨t, rows, pc, cursor, unit, data, keep⟩ := init_row wide input s
      exact ⟨t, 2, by decide, rows, pc, cursor, unit,
        fun j impossible => False.elim (Nat.not_lt_zero j.val impossible), fun _ _ => by rw [data], keep⟩
    | succ k ih =>
      intro bound
      obtain ⟨u, work, cost, path, pc, index, unit, cells, frame, keep⟩ := ih (by omega)
      have live : Sources B values row u.data := by
        constructor
        · intro j
          rw [frame _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) depthBefore))]
          exact S.depth j
        · intro j
          rw [frame _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) sourceBefore))]
          exact S.cell j
      let j : Fin blocks := ⟨k, bound⟩
      obtain ⟨u', cost', bound', localSteps, back, advanced, unit', stored, others, kept⟩ :=
        write_cell B row pos j wide input live pc
          (by rw [keep 0 (by unfold rowCallerRegister; decide), depth]) (by rw [keep 1 (by unfold rowCallerRegister; decide), source])
          (by rw [keep 2 (by unfold rowCallerRegister; decide), dest]) index (by rw [keep 4 (by unfold rowCallerRegister; decide), span])
          (by rw [keep 5 (by unfold rowCallerRegister; decide), count]) unit word
      have val : j.val = k := rfl
      refine ⟨u', work + cost', by omega, path.append localSteps, back, advanced, unit', ?_, ?_,
        fun r held => (kept r held).trans (keep r held)⟩
      · intro i already
        by_cases eq : i = j
        · subst i
          exact stored
        · have different : i.val ≠ j.val := fun same => eq (Fin.ext same)
          rw [others _ (by omega)]
          exact cells i (by omega)
      · intro addr outside
        rw [others _ (by omega), frame addr (by omega)]
  obtain ⟨u, work, bound, path, pc, index, _, cells, frame, keep⟩ := scan blocks (Nat.le_refl _)
  have width : (reg u 5).val = blocks := (congrArg Fin.val (keep 5 (by unfold rowCallerRegister; decide))).trans count
  obtain ⟨t, stop, loc, tk, td⟩ := step_branchLt_false (input := input) (code := code)
    (s := u) (x := 3) (y := 5) (yesPC := 3) (noPC := 20)
    (by rw [pc]; exact (rowFetchHead wide 2 (by decide)).trans rfl)
    (by rw [index, width]; exact Nat.le_refl _) (by rw [size]; decide)
  have halted : step code input t = some (.halted t) :=
    step_halt_at (by rw [loc]; exact (rowFetchTail wide 2).trans rfl)
  have ran := (path.append (.cons stop (.zero t))).halts halted
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  exact ⟨t, states, work + 1 + 1, by omega, ran, trace, trace.peak_eq,
    fun j => by rw [td]; exact cells j j.isLt, fun addr outside => by rw [td, frame addr outside],
    fun r held => (tk r).trans (keep r held)⟩

end PaperB.StaticLookup.MacroDoubleCell
