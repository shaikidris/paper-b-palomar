module

public import PaperB.RamMicroMinimumRow
public import PaperB.RamDepthSeekFrame

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace PaperB.StaticLookup.MicroDecode

open RamProgram
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (step_imm_at step_mov_at step_shr15_at step_branchLt_true step_branchLt_false sub_val_exact)
open WordOps (add_no_wrap)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Height 4 and the unconsumed bits in 2 advance together.
The unit constant is in 5, and 7 and 8 are scratch. -/
def stepCode : Program M :=
  #[.shr1 7 2, .add 8 7 7, .branchLt 8 2 3 5, .add 4 4 5,
    .goto 6, .sub 4 4 5, .mov 2 7, .halt]

def stepPhase : FixedROM.Phase M :=
  FixedROM.Phase.ofLast (stepCode (hi := hi) (hw := hw)) 7 rfl rfl rfl

private theorem height_window (b c i : Nat) :
    b ≤ shapeHeight b c i + i ∧ shapeHeight b c i ≤ b + i := by
  induction i with
  | zero => simp [shapeHeight]
  | succ i ih =>
    rw [shapeHeight]
    have low := ih.1
    have high := ih.2
    split <;> omega

/-- The oddness test uses only a one-bit shift, a doubling and a comparison.
One iteration reveals the next decoded height and consumes exactly one bit. -/
theorem next_shape_height {b c i : Nat} (input : Input M) {s : State M}
    (pc : s.pc = 0) (inShape : i < b) (unsigned : 2 * b < 2 ^ bits)
    (shape : (reg s 2).val = c >>> i) (height : (reg s 4).val = shapeHeight b c i)
    (one : (reg s 5).val = 1) :
    ∃ t work, work ≤ 6 ∧ Steps (stepCode (hi := hi) (hw := hw)) input work s t ∧ t.pc = 7 ∧
      (reg t 2).val = c >>> (i + 1) ∧ (reg t 4).val = shapeHeight b c (i + 1) ∧
      (∀ r : Fin 15, r ≠ 2 → r ≠ 4 → r ≠ 7 → r ≠ 8 → reg t r = reg s r) ∧ t.data = s.data := by
  let rom := stepCode (hi := hi) (hw := hw)
  have size : rom.size = 8 := rfl
  obtain ⟨a, shift, apc, half, ak, ad⟩ := step_shr15_at (input := input)
    (code := rom) (s := s) (d := 7) (src := 2)
    (by rw [pc]; rfl) (by rw [pc, size]; decide)
  obtain ⟨v, twice, vpc, even, vk, vd⟩ := step_add_at (input := input)
    (code := rom) (s := a) (dst := 8) (lhs := 7) (rhs := 7)
    (by rw [apc, pc]; rfl) (by rw [apc, pc, size]; decide)
  have halfFits : (reg a 7).val + (reg a 7).val < 2 ^ bits := by
    rw [half]
    have := (reg s 2).isLt
    omega
  have evenV : (reg v 8).val = 2 * ((c >>> i) / 2) := by
    rw [even, add_no_wrap _ _ halfFits, half, shape, Nat.two_mul]
  have shiftedV : (reg v 7).val = c >>> (i + 1) := by
    rw [vk 7 (by decide : (7 : Fin 15) ≠ 8), half, shape, Nat.shiftRight_succ]
  have vKeep (r : Fin 15) (n7 : r ≠ 7) (n8 : r ≠ 8) : reg v r = reg s r :=
    (vk r n8).trans (ak r n7)
  have shapeV : (reg v 2).val = c >>> i := by rw [vKeep 2 (by decide) (by decide), shape]
  have heightV : (reg v 4).val = shapeHeight b c i := by rw [vKeep 4 (by decide) (by decide), height]
  have oneV : (reg v 5).val = 1 := by rw [vKeep 5 (by decide) (by decide), one]
  have read : Steps rom input 2 s v := .cons shift (.cons twice (.zero v))
  have atTest : v.pc = 2 := by rw [vpc, apc, pc]
  have oldBounds := height_window b c i
  have parity : (c >>> i).testBit 0 = c.testBit i := by rw [Nat.testBit_shiftRight, Nat.add_zero]
  by_cases rise : c.testBit i = true
  · have odd : (c >>> i) % 2 = 1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr (parity.trans rise)
    obtain ⟨u, test, upc, uk, ud⟩ := step_branchLt_true (input := input)
      (code := rom) (s := v) (x := 8) (y := 2) (yesPC := 3) (noPC := 5)
      (by rw [atTest]; rfl) (by rw [evenV, shapeV]; omega) (by rw [size]; decide)
    have hU : (reg u 4).val = shapeHeight b c i := by rw [uk 4, heightV]
    have oneU : (reg u 5).val = 1 := by rw [uk 5, oneV]
    obtain ⟨w, add, wpc, sum, wk, wd⟩ := step_add_at (input := input)
      (code := rom) (s := u) (dst := 4) (lhs := 4) (rhs := 5)
      (by rw [upc]; rfl) (by rw [upc, size]; decide)
    let m : State M := {w with pc := 6}
    have jump : step rom input w = some (.next m) :=
      step_goto_at (by rw [wpc, upc]; rfl) (by rw [size]; decide)
    obtain ⟨t, save, loc, saved, tk, td⟩ := step_mov_at (input := input)
      (code := rom) (s := m) (d := 2) (src := 7) rfl (by rw [size]; exact (by decide : 7 < 8))
    have fits : (reg u 4).val + (reg u 5).val < 2 ^ bits := by rw [hU, oneU]; omega
    refine ⟨t, 6, by decide, read.append (.cons test (.cons add (.cons jump (.cons save (.zero t))))),
      loc, ?_, ?_, ?_, td.trans (wd.trans (ud.trans (vd.trans ad)))⟩
    · rw [saved]
      change (reg w 7).val = _
      rw [wk 7 (by decide : (7 : Fin 15) ≠ 4), uk 7, shiftedV]
    · rw [tk 4 (by decide)]
      change (reg w 4).val = _
      rw [sum, add_no_wrap _ _ fits, hU, oneU, shapeHeight, ite_eq_left rise]
    · intro r n2 n4 n7 n8
      exact (tk r n2).trans ((wk r n4).trans ((uk r).trans (vKeep r n7 n8)))
  · have fall : c.testBit i = false := by cases h : c.testBit i <;> simp_all
    have evenBit : (c >>> i) % 2 = 0 := Nat.mod_two_eq_zero_iff_testBit_zero.mpr (parity.trans fall)
    obtain ⟨u, test, upc, uk, ud⟩ := step_branchLt_false (input := input)
      (code := rom) (s := v) (x := 8) (y := 2) (yesPC := 3) (noPC := 5)
      (by rw [atTest]; rfl) (by rw [evenV, shapeV]; omega) (by rw [size]; decide)
    have hU : (reg u 4).val = shapeHeight b c i := by rw [uk 4, heightV]
    have oneU : (reg u 5).val = 1 := by rw [uk 5, oneV]
    obtain ⟨w, sub, wpc, diff, wk, wd⟩ := step_sub_at (input := input)
      (code := rom) (s := u) (dst := 4) (lhs := 4) (rhs := 5)
      (by rw [upc]; rfl) (by rw [upc, size]; decide)
    obtain ⟨t, save, loc, saved, tk, td⟩ := step_mov_at (input := input)
      (code := rom) (s := w) (d := 2) (src := 7)
      (by rw [wpc, upc]; rfl) (by rw [wpc, upc, size]; decide)
    have positive : (reg u 5).val ≤ (reg u 4).val := by rw [hU, oneU]; omega
    refine ⟨t, 5, by decide, read.append (.cons test (.cons sub (.cons save (.zero t)))),
      by rw [loc, wpc, upc], ?_, ?_, ?_, td.trans (wd.trans (ud.trans (vd.trans ad)))⟩
    · rw [saved, wk 7 (by decide : (7 : Fin 15) ≠ 4), uk 7, shiftedV]
    · rw [tk 4 (by decide), diff, sub_val_exact positive, hU, oneU, shapeHeight, ite_eq_right rise]
    · intro r n2 n4 n7 n8
      exact (tk r n2).trans ((wk r n4).trans ((uk r).trans (vKeep r n7 n8)))

private def firstCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 3 0, .mov 4 1, .imm 5 ⟨1, wide⟩, .branchLt 3 1 4 16,
    .add 6 0 3, .storeData 6 4]

private def lastCode : Program M := #[.goto 14, .add 3 3 5, .goto 3, .halt]

/-- Decode one shared shape into a scratch column by consuming one bit
per height. The caller supplies base, width and code in registers 0–2. -/
def shapeCode (wide : 1 < 2 ^ bits) : Program M :=
  firstCode (hi := hi) (hw := hw) wide ++
    ((stepCode (hi := hi) (hw := hw)).extract 0 7).map (relocateInstr 6) ++
    lastCode (hi := hi) (hw := hw)

private theorem shape_size (wide : 1 < 2 ^ bits) : (shapeCode (hi := hi) (hw := hw) wide).size = 17 := by
  simp only [shapeCode, Array.size_append, Array.size_map, Array.size_extract]
  rfl

private theorem body_size (wide : 1 < 2 ^ bits) :
    (firstCode (hi := hi) (hw := hw) wide ++
      ((stepCode (hi := hi) (hw := hw)).extract 0 7).map (relocateInstr 6)).size = 13 := by
  simp only [Array.size_append, Array.size_map, Array.size_extract]
  rfl

private theorem fetchFirst (wide : 1 < 2 ^ bits) (i : Nat) (fit : i < 6) :
    (shapeCode (hi := hi) (hw := hw) wide)[i]? = (firstCode (hi := hi) (hw := hw) wide)[i]? := by
  unfold shapeCode
  rw [Array.getElem?_append_left (by rw [body_size]; omega), Array.getElem?_append_left fit]

private theorem fetchLast (wide : 1 < 2 ^ bits) (j : Nat) :
    (shapeCode (hi := hi) (hw := hw) wide)[13 + j]? = (lastCode (hi := hi) (hw := hw))[j]? := by
  unfold shapeCode
  rw [Array.getElem?_append_right (by rw [body_size]; omega)]
  rw [show 13 + j - (firstCode (hi := hi) (hw := hw) wide ++
    ((stepCode (hi := hi) (hw := hw)).extract 0 7).map (relocateInstr 6)).size = j by
      simp only [Array.size_append, Array.size_map, Array.size_extract]
      change 13 + j - 13 = j
      omega]

/-- The shape decoder has one halt, so the fixed ROM linker can place the
table-row writer after it. -/
def shapePhase (wide : 1 < 2 ^ bits) : FixedROM.Phase M :=
  FixedROM.Phase.ofLast (shapeCode (hi := hi) (hw := hw) wide) 16 (shape_size wide)
    ((fetchLast wide 3).trans rfl)
    (by
      simp only [shapeCode, Array.toList_append, Array.toList_map, Array.toList_extract,
        firstCode, stepCode, lastCode]
      rfl)

private theorem placedStep (wide : 1 < 2 ^ bits) (i : Nat) (op : Instr bits 15)
    (body : i ≠ 7) (fetch : (stepCode (hi := hi) (hw := hw))[i]? = some op) :
    (shapeCode (hi := hi) (hw := hw) wide)[6 + i]? = some (relocateInstr 6 op) := by
  have bound : i < 8 := (Array.getElem?_eq_some_iff.mp fetch).1
  have short : i < 7 := by omega
  unfold shapeCode
  rw [Array.getElem?_append_left (by rw [body_size]; omega),
    Array.getElem?_append_right (show 6 ≤ 6 + i by omega)]
  rw [show 6 + i - (firstCode (hi := hi) (hw := hw) wide).size = i by
    change 6 + i - 6 = i; omega]
  rw [Array.getElem?_map, Array.getElem?_extract]
  change Option.map (relocateInstr 6) (if i < 7 then (stepCode (hi := hi) (hw := hw))[0 + i]? else none) = _
  rw [ite_eq_left short, Nat.zero_add, fetch]
  rfl

private structure DecodeAt (b code base i : Nat) (s : State M) : Prop where
  pc : s.pc = 3
  out : (reg s 0).val = base
  width : (reg s 1).val = b
  tail : (reg s 2).val = code >>> i
  cursor : (reg s 3).val = i
  height : (reg s 4).val = shapeHeight b code i
  one : (reg s 5).val = 1

private theorem outsideScratch {r tmp : Fin 15}
    (preserved : r.val < 2 ∨ 9 ≤ r.val) (lower : 2 ≤ tmp.val) (upper : tmp.val < 9) :
    r ≠ tmp := by
  intro eq
  subst r
  omega

private theorem init_decode {b c base : Nat} (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (out : (reg s 0).val = base) (width : (reg s 1).val = b) (bitsIn : (reg s 2).val = c) :
    ∃ t, Steps (shapeCode (hi := hi) (hw := hw) wide) input 3 (FixedROM.Phase.initial s) t ∧
      DecodeAt b c base 0 t ∧ t.data = s.data ∧
      (∀ r : Fin 15, (r.val < 2 ∨ 9 ≤ r.val) → reg t r = reg s r) := by
  let start := FixedROM.Phase.initial s
  let code := shapeCode (hi := hi) (hw := hw) wide
  have size : code.size = 17 := shape_size wide
  have startPC : start.pc = 0 := rfl
  obtain ⟨a, zero, apc, za, ak, ad⟩ := step_imm_at (input := input) (code := code)
    (s := start) (d := 3) (w := 0) ((fetchFirst wide 0 (by decide)).trans rfl)
    (by rw [startPC, size]; decide)
  obtain ⟨v, initial, vpc, vv, vk, vd⟩ := step_mov_at (input := input) (code := code)
    (s := a) (d := 4) (src := 1)
    (by rw [apc, startPC]; exact (fetchFirst wide 1 (by decide)).trans rfl)
    (by rw [apc, startPC, size]; decide)
  obtain ⟨t, unit, loc, one, tk, td⟩ := step_imm_at (input := input) (code := code)
    (s := v) (d := 5) (w := ⟨1, wide⟩)
    (by rw [vpc, apc, startPC]; exact (fetchFirst wide 2 (by decide)).trans rfl)
    (by rw [vpc, apc, startPC, size]; decide)
  refine ⟨t, .cons zero (.cons initial (.cons unit (.zero t))), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    td.trans (vd.trans ad), ?_⟩
  · rw [loc, vpc, apc, startPC]
  · rw [tk 0 (by decide), vk 0 (by decide), ak 0 (by decide)]
    exact out
  · rw [tk 1 (by decide), vk 1 (by decide), ak 1 (by decide)]
    exact width
  · rw [tk 2 (by decide), vk 2 (by decide), ak 2 (by decide), Nat.shiftRight_zero]
    exact bitsIn
  · rw [tk 3 (by decide), vk 3 (by decide), za]
    rfl
  · rw [tk 4 (by decide), vv, ak 1 (by decide)]
    exact width
  · rw [one]
  · intro r stable
    exact (tk r (outsideScratch stable (by decide) (by decide))).trans
      ((vk r (outsideScratch stable (by decide) (by decide))).trans
        (ak r (outsideScratch stable (by decide) (by decide))))

private theorem decode_row {b c base i : Nat}
    (wide : 1 < 2 ^ bits) (input : Input M) {s : State M} (atRow : DecodeAt b c base i s)
    (before : i < b) (room : base + b ≤ workCap) (unsigned : 2 * b < 2 ^ bits) :
    ∃ t work, work ≤ 12 ∧ Steps (shapeCode (hi := hi) (hw := hw) wide) input work s t ∧
      DecodeAt b c base (i + 1) t ∧ (t.data[base + i]?).map Fin.val = some (shapeHeight b c i) ∧
      (∀ addr, addr ≠ base + i → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, (r.val < 2 ∨ 9 ≤ r.val) → reg t r = reg s r) := by
  let code := shapeCode (hi := hi) (hw := hw) wide
  have size : code.size = 17 := shape_size wide
  obtain ⟨a, guard, apc, ak, ad⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 3) (y := 1) (yesPC := 4) (noPC := 16)
    (by rw [atRow.pc]; exact (fetchFirst wide 3 (by decide)).trans rfl)
    (by rwa [atRow.cursor, atRow.width]) (by rw [size]; decide)
  have placed : Placed code 4 (indexedDataWrite 6 0 3 4) := by
    intro j op h
    have bounds : j < 2 := (List.getElem?_eq_some_iff.mp h).1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact (fetchFirst wide 4 (by decide)).trans
        ((congrArg some (Option.some.inj h)) : some (.add 6 0 3) = some op)
    · exact (fetchFirst wide 5 (by decide)).trans
        ((congrArg some (Option.some.inj h)) : some (.storeData 6 4) = some op)
  have addr : (reg a 0).val + (reg a 3).val = base + i := by rw [ak 0, ak 3, atRow.out, atRow.cursor]
  have fits : (reg a 0).val + (reg a 3).val < workCap := by rw [addr]; omega
  obtain ⟨bS, write, bpc, upd, _, bk⟩ := indexedDataWrite_steps (input := input)
    (code := code) placed apc (by rw [size]; decide) (by decide : (4 : Fin 15) ≠ 6) fits
  have bKeep (r : Fin 15) (not6 : r ≠ 6) : reg bS r = reg s r := (bk r not6).trans (ak r)
  let worker := FixedROM.Phase.initial bS
  have shapeW : (reg worker 2).val = c >>> i := by
    change (reg bS 2).val = _
    rw [bKeep 2 (by decide), atRow.tail]
  have heightW : (reg worker 4).val = shapeHeight b c i := by
    change (reg bS 4).val = _
    rw [bKeep 4 (by decide), atRow.height]
  have unitW : (reg worker 5).val = 1 := by
    change (reg bS 5).val = _
    rw [bKeep 5 (by decide), atRow.one]
  obtain ⟨decoded, cost, bound, steps, loc, shifted, nextH, keeps, data⟩ :=
    next_shape_height input (s := worker) rfl before unsigned shapeW heightW unitW
  have halted : step (stepCode (hi := hi) (hw := hw)) input decoded = some (.halted decoded) :=
    step_halt_at (by rw [loc]; rfl)
  have linked : Steps code input (cost + 1) (relocateStatePC 6 worker) {decoded with pc := 14} :=
    linked_return_of_trace (base := 6) (ret := 14)
      (fun i op other fetch => placedStep wide i op (by simpa only [loc] using other) fetch)
      (by rw [loc]; exact (fetchLast wide 0).trans rfl) (by rw [size]; decide) steps halted
  have origin : relocateStatePC 6 worker = bS := by
    change {bS with pc := 6} = bS
    have at6 : bS.pc = 6 := bpc
    rw [← at6]
  rw [origin] at linked
  let bumpFrom : State M := {decoded with pc := 14}
  obtain ⟨d, bump, dpc, bumpValue, dk, dd⟩ := step_add_at (input := input) (code := code)
    (s := bumpFrom) (dst := 3) (lhs := 3) (rhs := 5)
    ((fetchLast wide 1).trans rfl) (by rw [size]; exact (by decide : 15 < 17))
  let t : State M := {d with pc := 3}
  have back : step code input d = some (.next t) :=
    step_goto_at (by rw [show d.pc = 15 from dpc]; exact (fetchLast wide 2).trans rfl)
      (by rw [size]; decide)
  have bumpCursor : (reg bumpFrom 3).val = i := by
    change (reg decoded 3).val = _
    rw [keeps 3 (by decide) (by decide) (by decide) (by decide)]
    change (reg bS 3).val = _
    rw [bKeep 3 (by decide), atRow.cursor]
  have bumpOne : (reg bumpFrom 5).val = 1 := by
    change (reg decoded 5).val = _
    rw [keeps 5 (by decide) (by decide) (by decide) (by decide), unitW]
  have bumpFits : (reg bumpFrom 3).val + (reg bumpFrom 5).val < 2 ^ bits := by
    rw [bumpCursor, bumpOne]
    omega
  have dataT : t.data = bS.data := dd.trans data
  have fetchGuard := Steps.cons guard (Steps.zero a)
  refine ⟨t, 1 + 2 + (cost + 1) + 2, by omega,
    ((fetchGuard.append write).append linked).append (.cons bump (.cons back (.zero t))),
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change (reg d 0).val = _
    rw [dk 0 (by decide : (0 : Fin 15) ≠ 3)]
    change (reg decoded 0).val = _
    rw [keeps 0 (by decide) (by decide) (by decide) (by decide)]
    change (reg bS 0).val = _
    rw [bKeep 0 (by decide), atRow.out]
  · change (reg d 1).val = _
    rw [dk 1 (by decide : (1 : Fin 15) ≠ 3)]
    change (reg decoded 1).val = _
    rw [keeps 1 (by decide) (by decide) (by decide) (by decide)]
    change (reg bS 1).val = _
    rw [bKeep 1 (by decide), atRow.width]
  · change (reg d 2).val = _
    rw [dk 2 (by decide : (2 : Fin 15) ≠ 3)]
    exact shifted
  · change (reg d 3).val = _
    rw [bumpValue, add_no_wrap _ _ bumpFits, bumpCursor, bumpOne]
  · change (reg d 4).val = _
    rw [dk 4 (by decide : (4 : Fin 15) ≠ 3)]
    exact nextH
  · change (reg d 5).val = _
    rw [dk 5 (by decide : (5 : Fin 15) ≠ 3)]
    exact bumpOne
  · rw [dataT, ← addr, upd, Array.getElem?_set_self (by rw [a.data_size]; exact fits)]
    simp only [Option.map_some]
    rw [ak 4, atRow.height]
  · intro k other
    rw [dataT, upd, Array.getElem?_set_ne (by rw [a.data_size]; exact fits)
      (by rwa [addr, ne_comm]), ad]
  · intro r stable
    change reg d r = _
    exact (dk r (outsideScratch (tmp := 3) stable (by decide) (by decide))).trans
      ((keeps r (outsideScratch stable (by decide) (by decide))
        (outsideScratch stable (by decide) (by decide))
        (outsideScratch stable (by decide) (by decide))
        (outsideScratch stable (by decide) (by decide))).trans
        (bKeep r (outsideScratch stable (by decide) (by decide))))

/-- Construct all decoded heights in at most twelve instructions per
height plus the fixed setup and final guard and halt. All storage is in
the original fixed arena. -/
theorem run_shapeCode {b c base : Nat} (wide : 1 < 2 ^ bits) (input : Input M)
    (s : State M) (out : (reg s 0).val = base) (width : (reg s 1).val = b)
    (bitsIn : (reg s 2).val = c) (room : base + b ≤ workCap) (unsigned : 2 * b < 2 ^ bits) :
    ∃ t states work, work ≤ 12 * b + 5 ∧
      run (shapeCode (hi := hi) (hw := hw) wide) input work (FixedROM.Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (shapeCode (hi := hi) (hw := hw) wide) input (FixedROM.Phase.initial s) states
        ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ i < b, (t.data[base + i]?).map Fin.val = some (shapeHeight b c i)) ∧
      (∀ addr, (addr < base ∨ base + b ≤ addr) → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, (r.val < 2 ∨ 9 ≤ r.val) → reg t r = reg s r) := by
  let code := shapeCode (hi := hi) (hw := hw) wide
  have size : code.size = 17 := shape_size wide
  have scans : ∀ i ≤ b, ∃ t work, work ≤ 12 * i + 3 ∧
      Steps code input work (FixedROM.Phase.initial s) t ∧ DecodeAt b c base i t ∧
      (∀ j < i, (t.data[base + j]?).map Fin.val = some (shapeHeight b c j)) ∧
      (∀ addr, (addr < base ∨ base + i ≤ addr) → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, (r.val < 2 ∨ 9 ≤ r.val) → reg t r = reg s r) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨t, start, atRow, contents, keep⟩ := init_decode wide input s out width bitsIn
      exact ⟨t, 3, by decide, start, atRow, fun j impossible => False.elim (Nat.not_lt_zero j impossible),
        fun k _ => by rw [contents], keep⟩
    | succ i ih =>
      intro bound
      obtain ⟨t, work, workBound, path, atRow, written, frame, keep⟩ := ih (by omega)
      obtain ⟨u, more, moreBound, rowSteps, next, stamp, restore, rowKeep⟩ :=
        decode_row wide input atRow bound room unsigned
      refine ⟨u, work + more, by omega, path.append rowSteps, next, ?_, ?_, fun r stable => (rowKeep r stable).trans (keep r stable)⟩
      · intro j old
        by_cases eq : j = i
        · subst j
          exact stamp
        · rw [restore _ (by omega)]
          exact written j (by omega)
      · intro k past
        rw [restore _ (by omega), frame k (by omega)]
  obtain ⟨u, work, bound, path, atRow, results, frame, keep⟩ := scans b (Nat.le_refl b)
  obtain ⟨t, stop, loc, same, data⟩ := step_branchLt_false (input := input) (code := code)
    (s := u) (x := 3) (y := 1) (yesPC := 4) (noPC := 16)
    (by rw [atRow.pc]; exact (fetchFirst wide 3 (by decide)).trans rfl)
    (by rw [atRow.cursor, atRow.width]; exact Nat.le_refl b) (by rw [size]; decide)
  have halt : step code input t = some (.halted t) :=
    step_halt_at (by rw [loc]; exact (fetchLast wide 3).trans rfl)
  have exactRun := (path.append (.cons stop (.zero t))).halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace exactRun
  exact ⟨t, states, work + 1 + 1, by omega, exactRun, trace, trace.peak_eq,
    fun i fit => by rw [data]; exact results i fit, fun k out => by rw [data]; exact frame k out,
    fun r stable => (same r).trans (keep r stable)⟩

private def rowSetupCode : Program M := #[.mov 3 1, .mov 1 11, .mov 2 12, .halt]

/-- Marshal the prepared height bank, output bank and row parameter
    for a fixed row writer. -/
def rowSetupPhase : FixedROM.Phase M :=
  FixedROM.Phase.ofLast (rowSetupCode (hi := hi) (hw := hw)) 3 rfl rfl rfl

theorem run_rowSetup (input : Input M) (s : State M) :
    ∃ t, run (rowSetupPhase (hi := hi) (hw := hw)).code input 4 (FixedROM.Phase.initial s) = some ⟨t, 4⟩ ∧
      reg t 0 = reg s 0 ∧ reg t 1 = reg s 11 ∧ reg t 2 = reg s 12 ∧ reg t 3 = reg s 1 ∧ t.data = s.data := by
  let code := rowSetupCode (hi := hi) (hw := hw)
  let start := FixedROM.Phase.initial s
  have size : code.size = 4 := rfl
  have pc : start.pc = 0 := rfl
  obtain ⟨a, sizeMove, apc, width, ak, ad⟩ := step_mov_at (input := input) (code := code)
    (s := start) (d := 3) (src := 1) rfl (by rw [pc, size]; decide)
  obtain ⟨v, outputMove, vpc, output, vk, vd⟩ := step_mov_at (input := input) (code := code)
    (s := a) (d := 1) (src := 11) (by rw [apc, pc]; rfl) (by rw [apc, pc, size]; decide)
  obtain ⟨t, lowerMove, loc, lower, tk, td⟩ := step_mov_at (input := input) (code := code)
    (s := v) (d := 2) (src := 12)
    (by rw [vpc, apc, pc]; rfl) (by rw [vpc, apc, pc, size]; decide)
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [loc, vpc, apc, pc]; rfl)
  have path : Steps code input 3 start t := .cons sizeMove (.cons outputMove (.cons lowerMove (.zero t)))
  refine ⟨t, path.halts halt, ?_, ?_, ?_, ?_, td.trans (vd.trans ad)⟩
  · rw [tk 0 (by decide), vk 0 (by decide), ak 0 (by decide)]
    rfl
  · rw [tk 1 (by decide), output, ak 11 (by decide)]
    rfl
  · rw [lower, vk 12 (by decide), ak 12 (by decide)]
    rfl
  · rw [tk 3 (by decide), vk 3 (by decide), width]
    rfl

/-- A full row worker taking a shape code, an offset and two bank bases.
The row address and lower offset enter in registers 11 and 12. -/
def decodeRowPhase (wide : 1 < 2 ^ bits) : FixedROM.Phase M :=
  (shapePhase (hi := hi) (hw := hw) wide).link
    ((rowSetupPhase (hi := hi) (hw := hw)).link (MicroRow.rowPhase wide))

/-- Decode the shape and write its requested row on the same trace.
This phase has linear work in the block width and retains all words
outside the two declared banks. No height input is assumed. -/
theorem run_decodeRowPhase {b : Nat} (banks : MicroRow.RowBanks b workCap)
    (c : Fin (2 ^ b)) (lo : Fin b)
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M) (unsigned : 2 * b < 2 ^ bits)
    (heights : (reg s 0).val = banks.heightBase) (width : (reg s 1).val = b)
    (codeReg : (reg s 2).val = c.val) (output : (reg s 11).val = banks.outputBase)
    (lower : (reg s 12).val = lo.val) :
    ∃ t states work, work ≤ 24 * b + 14 ∧
      run (decodeRowPhase (hi := hi) (hw := hw) wide).code input work (FixedROM.Phase.initial s)
        = some ⟨t, work⟩ ∧
      SuccessfulTrace (decodeRowPhase (hi := hi) (hw := hw) wide).code input
        (FixedROM.Phase.initial s) states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ j : Fin b, (t.data[banks.outputBase + j.val]?).map Fin.val =
        some (RamMicroMinimum.answerOffset c lo j).val) ∧
      (∀ addr, (addr < banks.outputBase ∨ banks.outputBase + b ≤ addr) →
        (addr < banks.heightBase ∨ banks.heightBase + b ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  open FixedROM in
  obtain ⟨d, _, workD, boundD, decoded, _, _, filled, preserved, keep⟩ :=
    run_shapeCode wide input s heights width codeReg banks.heightFits unsigned
  obtain ⟨a, arranged, readBase, outputBase, lowerReg, widthReg, same⟩ := run_rowSetup input d
  have rowHeights : (reg a 0).val = banks.heightBase := by
    rw [readBase, keep 0 (by decide), heights]
  have rowOutput : (reg a 1).val = banks.outputBase := by
    rw [outputBase, keep 11 (by decide), output]
  have rowLower : (reg a 2).val = lo.val := by rw [lowerReg, keep 12 (by decide), lower]
  have rowWidth : (reg a 3).val = b := by rw [widthReg, keep 1 (by decide), width]
  have src : MicroRow.HeightsAt banks (fun j => shapeHeight b c.val j.val) a.data := fun j => by
    rw [same]
    exact filled j.val j.isLt
  obtain ⟨u, _, workR, boundR, rows, _, _, answers, frame⟩ :=
    MicroRow.run_shape_row banks c lo wide input a rowHeights rowOutput rowLower rowWidth src
  let row := MicroRow.rowPhase (hi := hi) (hw := hw) wide
  let right := (rowSetupPhase (hi := hi) (hw := hw)).link row
  have rowFits : 0 < row.code.size := Nat.zero_lt_of_lt row.haltFits
  have rightFits : 0 < right.code.size := Nat.zero_lt_of_lt right.haltFits
  obtain ⟨v, _, _, uv, rRun, _, _⟩ := FixedROM.run_linked_pair
    (rowSetupPhase (hi := hi) (hw := hw)) row.code rowFits arranged rows
  have rRun' : run right.code input (4 + workR) (FixedROM.Phase.initial d) = some ⟨v, 4 + workR⟩ := rRun
  obtain ⟨t, states, _, tv, allRun, allTrace, peak⟩ := FixedROM.run_linked_pair
    (shapePhase (hi := hi) (hw := hw) wide) right.code rightFits decoded rRun'
  refine ⟨t, states, workD + (4 + workR), by omega, allRun, allTrace, peak, ?_, ?_⟩
  · intro j
    rw [tv, uv]
    exact answers j
  · intro addr noOutput noHeights
    rw [tv, uv, frame addr noOutput, same, preserved addr noHeights]

theorem decodeRowPhase_size (wide : 1 < 2 ^ bits) :
    (decodeRowPhase (hi := hi) (hw := hw) wide).code.size = 37 := by
  unfold decodeRowPhase
  simp only [FixedROM.Phase.link, FixedROM.join, Array.size_append, Array.size_set, Array.size_map]
  change (shapeCode (hi := hi) (hw := hw) wide).size + (4 + 16) = 37
  rw [shape_size]

/-- The row worker reserves the four high registers for its caller.
This follows from the actual destinations, including the relocated ROM. -/
theorem decodeRow_register_frame (wide : 1 < 2 ^ bits) (input : Input M)
    {s t : State M} {work : Nat}
    (execution : run (decodeRowPhase (hi := hi) (hw := hw) wide).code input work
      (FixedROM.Phase.initial s) = some ⟨t, work⟩)
    (r : Fin 15) (saved : 11 ≤ r.val) : reg t r = reg s r := by
  apply run_register_frame execution r
  have cases : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by
    have stop := r.isLt
    rcases (show r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 by omega) with
      h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  unfold decodeRowPhase
  apply FixedROM.link_register_frame
  · rcases cases with rfl | rfl | rfl | rfl <;> rfl'
  · apply FixedROM.link_register_frame
    · rcases cases with rfl | rfl | rfl | rfl <;> rfl'
    · rcases cases with rfl | rfl | rfl | rfl <;> rfl'

end PaperB.StaticLookup.MicroDecode
