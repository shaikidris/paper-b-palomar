module

public import PaperB.RamPackedMicroTable

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.MicroTableBuild

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (step_imm_at step_mov_at step_storeData_at step_branchLt_true step_branchLt_false)
open WordOps (add_no_wrap)
open Machine (Word)

variable {bits inputCap workCap b : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Compute `2^b` by doubling, fill the descriptor, and prepare the
first shape address. Registers 0, 1, 2 and 14 hold the table base,
width, height-bank base and descriptor base. -/
def setupCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 10 ⟨1, wide⟩, .imm 9 0, .mov 7 10, .branchLt 9 1 4 7, .add 7 7 7,
    .add 9 9 10, .goto 3, .mov 8 14, .imm 9 0, .storeData 8 2, .add 8 8 10,
    .storeData 8 1, .add 8 8 10, .storeData 8 9, .add 8 8 10, .storeData 8 7,
    .add 8 8 10, .storeData 8 0, .add 13 0 7, .halt]

def setupPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (setupCode (hi := hi) (hw := hw) wide) 19 rfl rfl rfl

private theorem Banks.firstBaseFits (T : Banks b workCap) (capacity : workCap ≤ 2 ^ bits) :
    T.base + 2 ^ b < 2 ^ bits := by
  have bound := T.tableBefore
  have after := T.heightsBefore
  have upper := T.fits
  simp only [RamMicroMinimum.payloadWords, Nat.mul_add, Nat.mul_one] at bound
  omega

/-- The very same arena bounds also preclude wrapped height updates. -/
theorem Banks.widthFits (T : Banks b workCap) (capacity : workCap ≤ 2 ^ bits) : 2 * b < 2 ^ bits := by
  have height : b ≤ T.heights := calc
    b ≤ 2 ^ b * b := Nat.le_mul_of_pos_left b (Nat.two_pow_pos b)
    _ ≤ RamMicroMinimum.payloadWords b := Nat.mul_le_mul_left _ (by omega)
    _ ≤ T.base + RamMicroMinimum.payloadWords b := Nat.le_add_left _ _
    _ ≤ T.heights := T.tableBefore
  have descriptorFits : T.descriptor < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) T.fits) capacity
  rw [Nat.two_mul]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_right height b) T.heightsBefore) descriptorFits

private structure PowerAt (b i : Nat) (s : State M) : Prop where
  pc : s.pc = 3
  width : (reg s 1).val = b
  power : (reg s 7).val = 2 ^ i
  cursor : (reg s 9).val = i
  unit : (reg s 10).val = 1

private theorem setup_add (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {d a e : Fin 15} {j x y : Nat} (pc : s.pc = j)
    (fetch : (setupCode (hi := hi) (hw := hw) wide)[j]? = some (.add d a e))
    (next : j + 1 < 20) (left : (reg s a).val = x) (right : (reg s e).val = y)
    (fit : x + y < 2 ^ bits) :
    ∃ t, step (setupCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = j + 1 ∧
      (reg t d).val = x + y ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  let code := setupCode (hi := hi) (hw := hw) wide
  have size : code.size = 20 := rfl
  obtain ⟨t, add, loc, value, keep, frame⟩ := step_add_at (input := input)
    (code := code) (s := s) (dst := d) (lhs := a) (rhs := e)
    (pc.symm ▸ fetch) (by rwa [pc, size])
  have fit' : (reg s a).val + (reg s e).val < 2 ^ bits := by rwa [left, right]
  refine ⟨t, add, pc ▸ loc, ?_, keep, frame⟩
  rw [value, add_no_wrap _ _ fit', left, right]

private def preservedRegister (r : Fin 15) : Prop := r.val < 3 ∨ r.val = 14

private theorem noScratch {r tmp : Fin 15} (p : preservedRegister r)
    (lo : 3 ≤ tmp.val) (up : tmp.val < 14) : r ≠ tmp := by
  intro eq
  subst r
  unfold preservedRegister at p
  omega

private theorem initPower (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (width : (reg s 1).val = b) :
    ∃ t, Steps (setupCode (hi := hi) (hw := hw) wide) input 3 (Phase.initial s) t ∧
      PowerAt b 0 t ∧ t.data = s.data ∧
      (∀ r : Fin 15, preservedRegister r → reg t r = reg s r) := by
  let code := setupCode (hi := hi) (hw := hw) wide
  let start := Phase.initial s
  have size : code.size = 20 := rfl
  have startPC : start.pc = 0 := rfl
  obtain ⟨a, set1, apc, one, ak, ad⟩ := step_imm_at (input := input) (code := code)
    (s := start) (d := 10) (w := ⟨1, wide⟩) rfl (by rw [startPC, size]; decide)
  obtain ⟨v, set0, vpc, zero, vk, vd⟩ := step_imm_at (input := input) (code := code)
    (s := a) (d := 9) (w := 0) (by rw [apc, startPC]; rfl) (by rw [apc, startPC, size]; decide)
  obtain ⟨t, setPower, tpc, init, tk, td⟩ := step_mov_at (input := input) (code := code)
    (s := v) (d := 7) (src := 10)
    (by rw [vpc, apc, startPC]; rfl) (by rw [vpc, apc, startPC, size]; decide)
  have stable (r : Fin 15) (saved : preservedRegister r) : reg t r = reg s r :=
    (tk r (noScratch saved (by decide) (by decide))).trans
      ((vk r (noScratch saved (by decide) (by decide))).trans (ak r (noScratch saved (by decide) (by decide))))
  refine ⟨t, .cons set1 (.cons set0 (.cons setPower (.zero t))), ⟨?_, ?_, ?_, ?_, ?_⟩,
    td.trans (vd.trans ad), stable⟩
  · rw [tpc, vpc, apc, startPC]
  · rw [stable 1 (Or.inl (by decide)), width]
  · rw [init, vk 10 (by decide), one]
  · rw [tk 9 (by decide), zero]
    rfl
  · rw [tk 10 (by decide), vk 10 (by decide), one]

private theorem powerRow {j : Nat} (wide : 1 < 2 ^ bits) (input : Input M)
    {s : State M} (P : PowerAt b j s) (inside : j < b)
    (powFits : 2 ^ b < 2 ^ bits) :
    ∃ t, Steps (setupCode (hi := hi) (hw := hw) wide) input 4 s t ∧
      PowerAt b (j + 1) t ∧ t.data = s.data ∧
      (∀ r : Fin 15, preservedRegister r → reg t r = reg s r) := by
  let code := setupCode (hi := hi) (hw := hw) wide
  have size : code.size = 20 := rfl
  obtain ⟨a, enter, apc, ak, ad⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 9) (y := 1) (yesPC := 4) (noPC := 7)
    (by rw [P.pc]; rfl) (by rwa [P.cursor, P.width]) (by rw [size]; decide)
  have apow : (reg a 7).val = 2 ^ j := by rw [ak 7, P.power]
  have doubled : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_two]
  have fit : 2 ^ j + 2 ^ j < 2 ^ bits := by
    rw [doubled]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) inside) powFits
  obtain ⟨v, twice, vpc, power, vk, vd⟩ := setup_add wide input (d := 7) (a := 7) (e := 7)
    apc rfl (by decide) apow apow fit
  have curV : (reg v 9).val = j := by rw [vk 9 (by decide), ak 9, P.cursor]
  have unitV : (reg v 10).val = 1 := by rw [vk 10 (by decide), ak 10, P.unit]
  have fitsJ : j + 1 < 2 ^ bits := Nat.lt_of_le_of_lt inside (P.width ▸ (reg s 1).isLt)
  obtain ⟨w, bump, wpc, cursor, wk, wd⟩ := setup_add wide input (d := 9) (a := 9) (e := 10)
    vpc rfl (by decide) curV unitV fitsJ
  let t : State M := { w with pc := 3 }
  have back : step code input w = some (.next t) :=
    step_goto_at (by rw [wpc]; rfl) (by rw [size]; decide)
  refine ⟨t, .cons enter (.cons twice (.cons bump (.cons back (.zero t)))),
    ⟨rfl, ?_, ?_, cursor, ?_⟩, wd.trans (vd.trans ad), ?_⟩
  · change (reg w 1).val = _
    rw [wk 1 (by decide), vk 1 (by decide), ak 1, P.width]
  · change (reg w 7).val = _
    rw [wk 7 (by decide), power, doubled]
  · change (reg w 10).val = _
    rw [wk 10 (by decide), unitV]
  · intro r stable
    change reg w r = _
    rw [wk r (noScratch stable (by decide) (by decide)),
      vk r (noScratch stable (by decide) (by decide)), ak r]

/-- Run the count loop and take the final guard, with exact fuel. -/
private theorem countPower (T : Banks b workCap) (wide : 1 < 2 ^ bits)
    (input : Input M) (s : State M) (width : (reg s 1).val = b) :
    ∃ t, Steps (setupCode (hi := hi) (hw := hw) wide) input (4 * b + 4) (Phase.initial s) t ∧
      t.pc = 7 ∧ (reg t 7).val = 2 ^ b ∧ (reg t 10).val = 1 ∧ t.data = s.data ∧
      (∀ r : Fin 15, preservedRegister r → reg t r = reg s r) := by
  let code := setupCode (hi := hi) (hw := hw) wide
  have size : code.size = 20 := rfl
  have count : 2 ^ b < 2 ^ bits :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (T.firstBaseFits hw)
  have loop : ∀ j ≤ b, ∃ t, Steps code input (3 + 4 * j) (Phase.initial s) t ∧
      PowerAt b j t ∧ t.data = s.data ∧ (∀ r : Fin 15, preservedRegister r → reg t r = reg s r) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact initPower wide input s width
    | succ j ih =>
      intro bound
      obtain ⟨u, path, inv, data, keep⟩ := ih (by omega)
      obtain ⟨v, row, next, dataV, keepV⟩ := powerRow wide input inv bound count
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ⟨v, path.append row, next, dataV.trans data, fun r saved => (keepV r saved).trans (keep r saved)⟩
  obtain ⟨u, path, inv, data, keep⟩ := loop b (Nat.le_refl _)
  obtain ⟨t, exit, pc, tk, td⟩ := step_branchLt_false (input := input) (code := code)
    (s := u) (x := 9) (y := 1) (yesPC := 4) (noPC := 7)
    (by rw [inv.pc]; rfl) (by rw [inv.width, inv.cursor]; exact Nat.le_refl _) (by rw [size]; decide)
  have completed := path.append (.cons exit (.zero t))
  rw [show 3 + 4 * b + 1 = 4 * b + 4 by omega] at completed
  exact ⟨t, completed, pc, by rw [tk 7, inv.power], by rw [tk 10, inv.unit], td.trans data,
    fun r keepReg => (tk r).trans (keep r keepReg)⟩

private theorem setup_store (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {j addr value : Nat} {src : Fin 15} (pc : s.pc = j)
    (fetch : (setupCode (hi := hi) (hw := hw) wide)[j]? = some (.storeData 8 src))
    (next : j + 1 < 20) (address : (reg s 8).val = addr) (source : (reg s src).val = value)
    (fits : addr < workCap) :
    ∃ t, step (setupCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = j + 1 ∧
      (t.data[addr]?).map Fin.val = some value ∧ (∀ r : Fin 15, reg t r = reg s r) ∧
      (∀ k, k ≠ addr → t.data[k]? = s.data[k]?) := by
  let code := setupCode (hi := hi) (hw := hw) wide
  have size : code.size = 20 := rfl
  have physical : (reg s 8).val < workCap := by rwa [address]
  obtain ⟨t, write, loc, data, keep⟩ := step_storeData_at (input := input) (code := code)
    (s := s) (addr := 8) (src := src) (pc.symm ▸ fetch) (by rwa [pc, size]) physical
  refine ⟨t, write, pc ▸ loc, ?_, keep, ?_⟩
  · rw [← address, data, Array.getElem?_set_self (by rw [s.data_size]; exact physical)]
    exact congrArg some source
  · intro k other
    rw [data, Array.getElem?_set_ne (by rw [s.data_size]; exact physical) (by rwa [address, ne_comm])]

private theorem next_field (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {j addr value : Nat} {src : Fin 15} (pc : s.pc = j)
    (fetch₀ : (setupCode (hi := hi) (hw := hw) wide)[j]? = some (.add 8 8 10))
    (fetch₁ : (setupCode (hi := hi) (hw := hw) wide)[j + 1]? = some (.storeData 8 src))
    (next : j + 2 < 20) (address : (reg s 8).val = addr) (unit : (reg s 10).val = 1)
    (source : (reg s src).val = value) (separate : src ≠ 8) (fits : addr + 1 < workCap) :
    ∃ t, Steps (setupCode (hi := hi) (hw := hw) wide) input 2 s t ∧ t.pc = j + 2 ∧
      (reg t 8).val = addr + 1 ∧ (t.data[addr + 1]?).map Fin.val = some value ∧
      (∀ r : Fin 15, r ≠ 8 → reg t r = reg s r) ∧ (∀ k, k ≠ addr + 1 → t.data[k]? = s.data[k]?) := by
  obtain ⟨a, add, loc, newAddr, keepA, dataA⟩ := setup_add wide input pc fetch₀
    (by omega) address unit (Nat.lt_of_lt_of_le fits hw)
  have sourceA : (reg a src).val = value := by rw [keepA src separate, source]
  obtain ⟨t, write, nextPC, written, keepT, dataT⟩ :=
    setup_store wide input loc fetch₁ next newAddr sourceA fits
  exact ⟨t, .cons add (.cons write (.zero t)), nextPC, by rw [keepT 8, newAddr], written,
    fun r other => (keepT r).trans (keepA r other), fun k other => by rw [dataT k other, dataA]⟩

private theorem seedFields (T : Banks b workCap) (wide : 1 < 2 ^ bits) (input : Input M)
    {s : State M} (pc : s.pc = 7)
    (base : (reg s 0).val = T.base) (width : (reg s 1).val = b) (heights : (reg s 2).val = T.heights)
    (power : (reg s 7).val = 2 ^ b) (unit : (reg s 10).val = 1) (desc : (reg s 14).val = T.descriptor) :
    ∃ t, Steps (setupCode (hi := hi) (hw := hw) wide) input 12 s t ∧ t.pc = 19 ∧
      (reg t 13).val = T.base + 2 ^ b ∧ (reg t 14).val = T.descriptor ∧ DescriptorAt T 0 t.data ∧
      (∀ k, (k < T.descriptor ∨ T.descriptor + 5 ≤ k) → t.data[k]? = s.data[k]?) := by
  let code := setupCode (hi := hi) (hw := hw) wide
  have size : code.size = 20 := rfl
  have room := T.fits
  obtain ⟨a, toDesc, apc, addr, ak, ad⟩ := step_mov_at (input := input) (code := code)
    (s := s) (d := 8) (src := 14) (by rw [pc]; rfl) (by rw [pc, size]; decide)
  obtain ⟨v, setZero, vpc, zero, vk, vd⟩ := step_imm_at (input := input) (code := code)
    (s := a) (d := 9) (w := 0) (by rw [apc, pc]; rfl) (by rw [apc, pc, size]; decide)
  have vLoc : v.pc = 9 := by rw [vpc, apc, pc]
  have vAddr : (reg v 8).val = T.descriptor := by rw [vk 8 (by decide), addr, desc]
  have vHeight : (reg v 2).val = T.heights := by rw [vk 2 (by decide), ak 2 (by decide), heights]
  obtain ⟨w, stampHeight, wpc, storedHeight, wk, wd⟩ := setup_store wide input vLoc rfl
    (by decide) vAddr vHeight (by omega)
  have wAddr : (reg w 8).val = T.descriptor := by rw [wk 8, vAddr]
  have wUnit : (reg w 10).val = 1 := by rw [wk 10, vk 10 (by decide), ak 10 (by decide), unit]
  have wWidth : (reg w 1).val = b := by rw [wk 1, vk 1 (by decide), ak 1 (by decide), width]
  obtain ⟨p, setWidth, ppc, addrP, storedWidth, pk, pd⟩ := next_field wide input wpc rfl rfl
    (by decide) wAddr wUnit wWidth (by decide : (1 : Fin 15) ≠ 8) (by omega)
  have pUnit : (reg p 10).val = 1 := by rw [pk 10 (by decide), wUnit]
  have pZero : (reg p 9).val = 0 := by rw [pk 9 (by decide), wk 9, zero]; rfl
  obtain ⟨q, setCode, qpc, addrQ, storedCode, qk, qd⟩ := next_field wide input ppc rfl rfl
    (by decide) addrP pUnit pZero (by decide : (9 : Fin 15) ≠ 8) (by omega)
  have qUnit : (reg q 10).val = 1 := by rw [qk 10 (by decide), pUnit]
  have qPower : (reg q 7).val = 2 ^ b := by
    rw [qk 7 (by decide), pk 7 (by decide), wk 7, vk 7 (by decide), ak 7 (by decide), power]
  obtain ⟨r, setCount, rpc, addrR, storedCount, rk, rd⟩ := next_field wide input qpc rfl rfl
    (by decide) addrQ qUnit qPower (by decide : (7 : Fin 15) ≠ 8) (by omega)
  have rUnit : (reg r 10).val = 1 := by rw [rk 10 (by decide), qUnit]
  have baseR : (reg r 0).val = T.base := by
    rw [rk 0 (by decide), qk 0 (by decide), pk 0 (by decide), wk 0, vk 0 (by decide), ak 0 (by decide), base]
  obtain ⟨f, setBase, fpc, _, storedBase, fk, fd⟩ := next_field wide input rpc rfl rfl
    (by decide) addrR rUnit baseR (by decide : (0 : Fin 15) ≠ 8) (by omega)
  have baseF : (reg f 0).val = T.base := by rw [fk 0 (by decide), baseR]
  have powF : (reg f 7).val = 2 ^ b := by rw [fk 7 (by decide), rk 7 (by decide), qPower]
  obtain ⟨t, plus, tpc, root, tk, td⟩ := setup_add wide input (d := 13) (a := 0) (e := 7)
    fpc rfl (by decide) baseF powF (T.firstBaseFits hw)
  have introTrace : Steps code input 3 s w := .cons toDesc (.cons setZero (.cons stampHeight (.zero w)))
  have fields := (((introTrace.append setWidth).append setCode).append setCount).append setBase
  refine ⟨t, fields.append (.cons plus (.zero t)), tpc, root, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [tk 14 (by decide), fk 14 (by decide), rk 14 (by decide), qk 14 (by decide),
      pk 14 (by decide), wk 14, vk 14 (by decide), ak 14 (by decide), desc]
  · rw [td, fd _ (by omega), rd _ (by omega), qd _ (by omega), pd _ (by omega)]
    exact storedHeight
  · rw [td, fd _ (by omega), rd _ (by omega), qd _ (by omega)]
    exact storedWidth
  · rw [td, fd _ (by omega), rd _ (by omega)]
    exact storedCode
  · rw [td, fd _ (by omega)]
    exact storedCount
  · rw [td]
    exact storedBase
  · intro k outside
    rw [td, fd _ (by omega), rd _ (by omega), qd _ (by omega), pd _ (by omega), wd _ (by omega), vd, ad]

/-- The full setup trace computes the count and all five fields in
`4 * b + 17` instructions, starting from only the width and bank bases. -/
theorem run_setupCode (T : Banks b workCap) (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (base : (reg s 0).val = T.base) (width : (reg s 1).val = b)
    (heights : (reg s 2).val = T.heights) (desc : (reg s 14).val = T.descriptor) :
    ∃ t, run (setupPhase (hi := hi) (hw := hw) wide).code input (4 * b + 17) (Phase.initial s) =
      some ⟨t, 4 * b + 17⟩ ∧ (reg t 13).val = T.base + 2 ^ b ∧
      (reg t 14).val = T.descriptor ∧ DescriptorAt T 0 t.data ∧
      (∀ k, (k < T.descriptor ∨ T.descriptor + 5 ≤ k) → t.data[k]? = s.data[k]?) := by
  obtain ⟨u, path, pc, power, unit, data, keep⟩ := countPower T wide input s width
  obtain ⟨t, seed, loc, first, descT, prepared, frame⟩ := seedFields T wide input pc
    (by rw [keep 0 (Or.inl (by decide)), base])
    (by rw [keep 1 (Or.inl (by decide)), width])
    (by rw [keep 2 (Or.inl (by decide)), heights]) power unit
    (by rw [keep 14 (Or.inr rfl), desc])
  have halt : step (setupCode (hi := hi) (hw := hw) wide) input t = some (.halted t) :=
    step_halt_at (by rw [loc]; rfl)
  exact ⟨t, (path.append seed).halts halt, first, descT, prepared,
    fun k outside => by rw [frame k outside, data]⟩

/-- The setup and complete table sweep are one fixed executable phase. -/
def buildPhase (wide : 2 < 2 ^ bits) : Phase M :=
  (setupPhase (hi := hi) (hw := hw) (by omega)).link (tablePhase wide)

/-- Build the complete packed microtable on one RAM trace, with setup and
exact peak included. The caller supplies a width and bank bases. -/
theorem run_buildPhase (T : Banks b workCap) (wide : 2 < 2 ^ bits) (input : Input M) (s : State M)
    (base : (reg s 0).val = T.base) (width : (reg s 1).val = b)
    (heights : (reg s 2).val = T.heights) (desc : (reg s 14).val = T.descriptor) :
    ∃ t states work,
      work ≤ 2 ^ b * ((24 * b + 29) * b + 29) + (4 * b + 25) ∧
      run (buildPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase (hi := hi) (hw := hw) wide).code input
        (Phase.initial s) states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Completed T (2 ^ b) t.data ∧ (reg t 14).val = T.descriptor ∧
      (∀ addr, (addr < T.base ∨ T.base + RamMicroMinimum.payloadWords b ≤ addr) →
        (addr < T.heights ∨ T.heights + b ≤ addr) →
        (addr < T.descriptor ∨ T.descriptor + 5 ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  have wide' : 1 < 2 ^ bits := by omega
  obtain ⟨u, setup, root, descriptor, initialized, setupFrame⟩ :=
    run_setupCode T wide' input s base width heights desc
  obtain ⟨v, _, work, bound, sweep, _, _, complete, _, returnPtr, sweepFrame⟩ :=
    run_tableCode T wide input u root descriptor initialized (T.widthFits hw)
  let table := tablePhase (hi := hi) (hw := hw) wide
  have nonempty : 0 < table.code.size := Nat.zero_lt_of_lt table.haltFits
  have ran : run table.code input work (Phase.initial u) = some ⟨v, work⟩ := sweep
  obtain ⟨t, states, regs, data, execution, trace, peak⟩ :=
    run_linked_pair (setupPhase (hi := hi) (hw := hw) wide') table.code nonempty setup ran
  refine ⟨t, states, 4 * b + 17 + work, by omega, execution, trace, peak, ?_, ?_, ?_⟩
  · rw [data]; exact complete
  · rw [MicroTableBuild.linked_register_eq regs, returnPtr]
  · intro addr outsideTable outsideHeights outsideDescriptor
    rw [data, sweepFrame addr outsideTable outsideHeights (by omega), setupFrame addr outsideDescriptor]

/-- The complete constructor, including its descriptor, has linear word
work in the Euler length. -/
theorem build_work_linear (n : Nat) :
    let w := blockWidth n
    2 ^ w * ((24 * w + 29) * w + 29) + (4 * w + 25) ≤ 2628 * (n + 1) + 25 := by
  intro w
  have cost := table_work_linear n
  have logBound : OracleContract.L n ≤ n + 1 := by
    unfold OracleContract.L
    have smaller : Nat.log2 (n + 1) < 2 ^ Nat.log2 (n + 1) := Nat.lt_two_pow_self
    exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le smaller (Nat.log2_self_le (by omega)))
  have bBound : w ≤ n + 1 := by
    unfold w blockWidth
    omega
  change 2 ^ w * ((24 * w + 29) * w + 29) + 8 ≤ 2624 * (n + 1) + 8 at cost
  omega

end PaperB.StaticLookup.MicroTableBuild
