module

public import PaperB.StaticMicroMinimum
public import PaperB.RamForestProgram
public import PaperB.RamForestPhaseLink

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

namespace PaperB.StaticLookup.RamMicroMinimum

open RamProgram
open RamForestProgram (layout)
open WordOps (add_no_wrap)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The shape directory is followed by one row directory and a square
answer bank per shape. The reader uses the stored addresses throughout. -/
def payloadWords (b : Nat) : Nat := 2 ^ b * (1 + b + b * b)

def shapeStart (base b c : Nat) : Nat := base + 2 ^ b + c * (b + b * b)

def rowStart (base b c lo : Nat) : Nat := shapeStart base b c + b + lo * b

def answerOffset {b : Nat} (c : Fin (2 ^ b)) (lo hi : Fin b) : Fin b :=
  microRead (microTable b) c lo hi (by simp [microTable])
    (by simp [microTable, microShape]) (by simp [microTable, microShape])

theorem payloadWords_le (n : Nat) :
    payloadWords (blockWidth n) ≤ 96 * (n + 1) := by
  let b := blockWidth n
  have pos : 0 < b := blockWidth_pos n
  have atLeast : b ≤ b * b := Nat.le_mul_of_pos_right b pos
  have one : 1 ≤ b * b := Nat.le_trans pos atLeast
  have bound := Nat.mul_le_mul_left (2 ^ b) (show 1 + b + b * b ≤ 3 * (b * b) by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ b) 3, Nat.mul_assoc] at bound
  have linear : 2 ^ b * (b * b) ≤ 32 * (n + 1) := by
    simpa only [Nat.pow_two] using micro_table_entries_bound n
  exact Nat.le_trans bound (by omega)

private theorem shapeCell_fits {b base : Nat} (c : Fin (2 ^ b)) :
    base + c.val < base + payloadWords b := by
  have fits := c.isLt
  simp only [payloadWords, Nat.mul_add, Nat.mul_one]
  omega

private theorem shape_stop_fits {b base : Nat} (c : Fin (2 ^ b)) :
    shapeStart base b c.val + (b + b * b) ≤ base + payloadWords b := by
  have cStop := Nat.mul_le_mul_right (b + b * b) (Nat.succ_le_of_lt c.isLt)
  simp only [Nat.succ_mul, Nat.mul_add] at cStop
  simp only [shapeStart, payloadWords, Nat.mul_add, Nat.mul_one]
  omega

private theorem rowCell_fits {b base : Nat} (c : Fin (2 ^ b)) (lo : Fin b) :
    shapeStart base b c.val + lo.val < base + payloadWords b := by
  have stop := shape_stop_fits (base := base) c
  have fit := lo.isLt
  omega

private theorem answerCell_fits {b base : Nat} (c : Fin (2 ^ b)) (lo hi : Fin b) :
    rowStart base b c.val lo.val + hi.val < base + payloadWords b := by
  have stop := shape_stop_fits (base := base) c
  have rowStop := Nat.mul_le_mul_right b (Nat.succ_le_of_lt lo.isLt)
  rw [Nat.succ_mul] at rowStop
  have fit := hi.isLt
  unfold rowStart
  omega

/-- The sealed input holds actual addresses. The exact answer entries
reuse the verified shared shape table specification. -/
structure Payload (input : Input M) (base b : Nat) : Prop where
  fits : base + payloadWords b ≤ inputCap
  shape : ∀ c : Fin (2 ^ b), (input.words[base + c.val]?).map Fin.val =
    some (shapeStart base b c.val)
  row : ∀ (c : Fin (2 ^ b)) (lo : Fin b),
    (input.words[shapeStart base b c.val + lo.val]?).map Fin.val =
      some (rowStart base b c.val lo.val)
  answer : ∀ (c : Fin (2 ^ b)) (lo hi : Fin b),
    (input.words[rowStart base b c.val lo.val + hi.val]?).map Fin.val =
      some (answerOffset c lo hi).val

/-- Register 0 starts at the shape directory and receives the absolute
minimum position. Registers 1 through 4 hold shape, offsets and block start. -/
def queryCode : Program M :=
  #[.add 0 0 1, .loadInput 0 0, .add 0 0 2, .loadInput 0 0,
    .add 0 0 3, .loadInput 0 0, .add 0 0 4, .halt]

/-- This is a fixed worker with a single replaceable halt. -/
def queryPhase : FixedROM.Phase M :=
  FixedROM.Phase.ofLast (queryCode (hi := hi) (hw := hw)) 7 rfl rfl rfl

private theorem readPair (input : Input M)
    {pc value : Nat} {idx : Fin 15} {s : State M}
    (fetch₀ : (queryCode (hi := hi) (hw := hw))[pc]? = some (.add 0 0 idx))
    (fetch₁ : (queryCode (hi := hi) (hw := hw))[pc + 1]? = some (.loadInput 0 0))
    (here : s.pc = pc) (next : pc + 2 < 8)
    (fit : (reg s 0).val + (reg s idx).val < inputCap)
    (cell : (input.words[(reg s 0).val + (reg s idx).val]?).map Fin.val = some value) :
    ∃ t, Steps (queryCode (hi := hi) (hw := hw)) input 2 s t ∧ t.pc = pc + 2 ∧
      (reg t 0).val = value ∧ (∀ r : Fin 15, r ≠ 0 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := queryCode (hi := hi) (hw := hw)
  have size : code.size = 8 := rfl
  have placed : Placed code pc (indexedInputRead 0 0 idx) := by
    intro j op h
    have inside : j < 2 := (List.getElem?_eq_some_iff.mp h).1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [Nat.add_zero, fetch₀, Option.some.inj h]
    · rw [fetch₁, Option.some.inj h]
  obtain ⟨t, steps, loc, read, keep, frame⟩ :=
    indexedInputRead_steps (input := input) (code := code) placed here (by rwa [size]) fit
  have decoded := congrArg (Option.map Fin.val) read
  rw [cell] at decoded
  exact ⟨t, steps, loc, Option.some.inj decoded, keep, frame⟩

/-- Three dependent reads and one addition. This exact trace is also usable
as an inserted worker, where the halt is replaced by a return. -/
theorem query_steps {base b start : Nat} (input : Input M)
    (payload : Payload input base b) (c : Fin (2 ^ b)) (lo hiOff : Fin b)
    {s : State M} (pc : s.pc = 0) (r0 : (reg s 0).val = base)
    (r1 : (reg s 1).val = c.val) (r2 : (reg s 2).val = lo.val)
    (r3 : (reg s 3).val = hiOff.val) (r4 : (reg s 4).val = start)
    (fits : start + (answerOffset c lo hiOff).val < 2 ^ bits) :
    ∃ t, Steps (queryCode (hi := hi) (hw := hw)) input 7 s t ∧ t.pc = 7 ∧
      (reg t 0).val = start + (answerOffset c lo hiOff).val ∧
      (∀ r : Fin 15, r ≠ 0 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := queryCode (hi := hi) (hw := hw)
  have size : code.size = 8 := rfl
  obtain ⟨a, shape, apc, sa, ka, da⟩ := readPair input
    (pc := 0) (idx := 1) rfl rfl pc (by decide)
    (by rw [r0, r1]; exact Nat.lt_of_lt_of_le (shapeCell_fits c) payload.fits)
    (by rw [r0, r1]; exact payload.shape c)
  have addrA : (reg a 0).val + (reg a 2).val = shapeStart base b c.val + lo.val := by
    rw [sa, ka 2 (by decide), r2]
  obtain ⟨v, row, vpc, vb, kv, dv⟩ := readPair input
    (pc := 2) (idx := 2) rfl rfl apc (by decide)
    (by rw [addrA]; exact Nat.lt_of_lt_of_le (rowCell_fits c lo) payload.fits)
    (by rw [addrA]; exact payload.row c lo)
  have addrV : (reg v 0).val + (reg v 3).val = rowStart base b c.val lo.val + hiOff.val := by
    rw [vb, kv 3 (by decide), ka 3 (by decide), r3]
  obtain ⟨u, cell, upc, offset, ku, du⟩ := readPair input
    (pc := 4) (idx := 3) rfl rfl vpc (by decide)
    (by rw [addrV]; exact Nat.lt_of_lt_of_le (answerCell_fits c lo hiOff) payload.fits)
    (by rw [addrV]; exact payload.answer c lo hiOff)
  have startU : (reg u 4).val = start := by
    rw [ku 4 (by decide), kv 4 (by decide), ka 4 (by decide), r4]
  obtain ⟨t, add, loc, value, keep, data⟩ := step_add_at
    (code := code) (input := input) (s := u) (dst := 0) (lhs := 0) (rhs := 4)
    (by rw [upc]; rfl) (by rw [upc, size]; exact (by decide : 7 < 8))
  have unsigned : (reg u 0).val + (reg u 4).val < 2 ^ bits := by
    rw [offset, startU, Nat.add_comm]
    exact fits
  refine ⟨t, ((shape.append row).append cell).append (.cons add (.zero t)), by rw [loc, upc],
    ?_, fun r ne => (keep r ne).trans ((ku r ne).trans ((kv r ne).trans (ka r ne))),
    data.trans (du.trans (dv.trans da))⟩
  rw [value, add_no_wrap _ _ unsigned, offset, startU, Nat.add_comm]

/-- For a real block, including a short final block, the absolute position
returned by the physical reader minimizes the original depth values. -/
theorem query_block_minimum {base n b start length : Nat} (input : Input M)
    (payload : Payload input base b) (values : Fin n → Nat) (fits : n ≤ 2 ^ bits)
    (firstFits : start < n) (blockFits : start + length ≤ n) (small : length ≤ b)
    (changes : ∀ i (_ : i + 1 < length),
      let u := values ⟨start + i, by omega⟩
      let v := values ⟨start + i + 1, by omega⟩
      v = u + 1 ∨ u = v + 1)
    (lo hiOff : Fin b) (ord : lo.val ≤ hiOff.val) (inside : hiOff.val + 1 ≤ length)
    {s : State M} (pc : s.pc = 0) (r0 : (reg s 0).val = base)
    (r1 : (reg s 1).val = (blockShape values start length blockFits small).val)
    (r2 : (reg s 2).val = lo.val) (r3 : (reg s 3).val = hiOff.val)
    (r4 : (reg s 4).val = start) :
    ∃ (t : State M) (p : Fin n),
      Steps (queryCode (hi := hi) (hw := hw)) input 7 s t ∧ t.pc = 7 ∧
      (reg t 0).val = p.val ∧ IsMinimum values (start + lo.val) (start + (hiOff.val + 1)) p ∧
      (∀ r : Fin 15, r ≠ 0 → reg t r = reg s r) ∧ t.data = s.data := by
  let c := blockShape values start length blockFits small
  have localMin : IsMinimum (fun i => shapeHeight b c.val i.val)
      lo.val (hiOff.val + 1) (answerOffset c lo hiOff) := microRead_exact c lo hiOff ord
  have bounds : start + (answerOffset c lo hiOff).val < n := by
    have := localMin.2.1
    omega
  have actual := lift_microMinimum values firstFits blockFits small inside
    (blockShape_matches values start length blockFits small changes) localMin
  obtain ⟨t, steps, haltPC, found, regs, data⟩ := query_steps input payload c lo hiOff
    pc r0 r1 r2 r3 r4 (Nat.lt_of_lt_of_le bounds fits)
  exact ⟨t, ⟨_, bounds⟩, steps, haltPC, found, actual, regs, data⟩

end PaperB.StaticLookup.RamMicroMinimum
