module

public import PaperB.RamLadderPacked

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerDepthGather

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Gather vertex depths in Euler order. Registers 0–3 are the visit
    base, vertex-depth base, output base and number of visits. -/
def code (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 5 ⟨1, wide⟩, .imm 6 0, .branchLt 6 3 3 11,
    .add 7 0 6, .loadData 7 7, .add 7 1 7, .loadData 7 7,
    .add 8 2 6, .storeData 8 7, .add 6 6 5, .goto 2, .halt]

def phase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (code (hi := hi) (hw := hw) wide) 11 rfl rfl rfl

private theorem add_at (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {p x y : Nat} {d a b : Fin 15} (pc : s.pc = p)
    (fetch : (code (hi := hi) (hw := hw) wide)[p]? = some (.add d a b))
    (next : p + 1 < 12) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (fit : x + y < 2 ^ bits) :
    ∃ t, step (code (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = p + 1 ∧ (reg t d).val = x + y ∧
      (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, st, loc, out, keep, frame⟩ := step_add15_at (input := input)
    (pc.symm ▸ fetch) (by rwa [pc])
  have size : (reg s a).val + (reg s b).val < 2 ^ bits := by rwa [left, right]
  exact ⟨t, st, pc ▸ loc, by rw [out, WordOps.add_no_wrap _ _ size, left, right], keep, frame⟩

private theorem read_at (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {p address value : Nat} (pc : s.pc = p)
    (fetch : (code (hi := hi) (hw := hw) wide)[p]? = some (.loadData 7 7))
    (next : p + 1 < 12) (atAddr : (reg s 7).val = address) (fit : address < workCap)
    (cell : atCell s.data address value) :
    ∃ t, step (code (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = p + 1 ∧ (reg t 7).val = value ∧
      (∀ r : Fin 15, r ≠ 7 → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, st, loc, out, keep, frame⟩ := step_loadData_reg (input := input)
    (pc.symm ▸ fetch) (by rwa [pc]) (by rwa [atAddr]) (by rwa [atAddr])
  exact ⟨t, st, pc ▸ loc, out, keep, frame⟩

private theorem row (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {visits depths output length i v value : Nat}
    (pc : s.pc = 2) (one : (reg s 5).val = 1) (cursor : (reg s 6).val = i)
    (src : (reg s 0).val = visits) (col : (reg s 1).val = depths)
    (dst : (reg s 2).val = output) (count : (reg s 3).val = length) (more : i < length)
    (lengthFit : length < 2 ^ bits)
    (visitFit : visits + i < workCap) (depthFit : depths + v < workCap)
    (outFit : output + i < workCap)
    (visitCell : atCell s.data (visits + i) v)
    (depthCell : atCell s.data (depths + v) value) :
    ∃ t, Steps (code (hi := hi) (hw := hw) wide) input 9 s t ∧ t.pc = 2 ∧
      (reg t 6).val = i + 1 ∧ atCell t.data (output + i) value ∧
      (∀ j, j ≠ output + i → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, r ≠ 6 → r ≠ 7 → r ≠ 8 → reg t r = reg s r) := by
  let rom := code (hi := hi) (hw := hw) wide
  obtain ⟨a, branch, apc, ka, da⟩ := step_branchLt_true (input := input) (code := rom)
    (x := 6) (y := 3) (yesPC := 3) (noPC := 11)
    (by rw [pc]; rfl) (by rwa [cursor, count]) (by change 3 < 12; decide)
  obtain ⟨b, addr, bpc, visit, kb, db⟩ := add_at wide input apc rfl (by decide)
    (by rw [ka, src]) (by rw [ka, cursor]) (Nat.lt_of_lt_of_le visitFit hw)
  obtain ⟨c, read, cpc, vertex, kc, dc⟩ := read_at wide input bpc rfl (by decide) visit visitFit
    (by rwa [db, da])
  obtain ⟨d, idx, dpc, depth, kd, dd⟩ := add_at wide input cpc rfl (by decide)
    (by rw [kc 1 (by decide), kb 1 (by change (1 : Fin 15) ≠ 7; decide), ka, col]) vertex (Nat.lt_of_lt_of_le depthFit hw)
  obtain ⟨e, get, epc, result, ke, de⟩ := read_at wide input dpc rfl (by decide) depth depthFit
    (by rwa [dd, dc, db, da])
  have beforeOut (r : Fin 15) (ne : r ≠ 7) : reg e r = reg s r := by
    rw [ke r ne, kd r ne, kc r ne, kb r ne, ka]
  obtain ⟨f, outAddr, fpc, slot, kf, df⟩ := add_at wide input epc rfl (by decide)
    (by rw [beforeOut 2 (by decide), dst]) (by rw [beforeOut 6 (by decide), cursor])
    (Nat.lt_of_lt_of_le outFit hw)
  obtain ⟨g, store, gpc, wrote, dg, kg⟩ := step_storeData_val (input := input) (code := rom)
    (addrReg := 8) (src := 7) (by rw [fpc]; rfl) (by rw [fpc]; change 9 < 12; decide) (by rwa [slot])
  have gAt : g.pc = 9 := by rw [gpc, fpc]
  obtain ⟨h, advance, hpc, next, kh, dh⟩ := add_at wide input gAt rfl (by decide)
    (by rw [kg, kf 6 (by change (6 : Fin 15) ≠ 8; decide), beforeOut 6 (by decide), cursor])
    (by rw [kg, kf 5 (by change (5 : Fin 15) ≠ 8; decide), beforeOut 5 (by decide), one])
    (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt more) lengthFit)
  let t := {h with pc := 2}
  have jump : step rom input h = some (.next t) :=
    step_goto_at (by rw [hpc]; rfl) (by change 2 < 12; decide)
  refine ⟨t, .cons branch (.cons addr (.cons read (.cons idx (.cons get (.cons outAddr
    (.cons store (.cons advance (.cons jump (.zero t))))))))), rfl, next, ?_, ?_, ?_⟩
  · change atCell h.data (output + i) value
    rw [dh]
    rwa [slot, kf 7 (by change (7 : Fin 15) ≠ 8; decide), result] at wrote
  · intro j ne
    change h.data[j]? = s.data[j]?
    rw [dh, dg j (by rwa [slot]), df, de, dd, dc, db, da]
  · intro r n₆ n₇ n₈
    change reg h r = reg s r
    rw [kh r n₆, kg, kf r n₈, beforeOut r n₇]

/-- The visit and vertex-depth banks can alias each other. Both lie
    before the output, so the scan preserves every source read. -/
theorem run_gather (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    {N length visits depths output : Nat} (vertices : Fin length → Fin N) (depth : Fin N → Nat)
    (visitBefore : visits + length ≤ output) (depthBefore : depths + N ≤ output)
    (room : output + length ≤ workCap)
    (src : (reg s 0).val = visits) (col : (reg s 1).val = depths)
    (dst : (reg s 2).val = output) (count : (reg s 3).val = length)
    (visit : ∀ i : Fin length, atCell s.data (visits + i.val) (vertices i).val)
    (depthsAt : ∀ v : Fin N, atCell s.data (depths + v.val) (depth v)) :
    ∃ t states,
      run (phase (hi := hi) (hw := hw) wide).code input (9 * length + 4) (Phase.initial s) =
        some ⟨t, 9 * length + 4⟩ ∧
      SuccessfulTrace (phase (hi := hi) (hw := hw) wide).code input (Phase.initial s) states
        ⟨t, 9 * length + 4⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ i : Fin length, atCell t.data (output + i.val) (depth (vertices i))) ∧
      (∀ j, j < output ∨ output + length ≤ j → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → reg t r = reg s r) := by
  let rom := code (hi := hi) (hw := hw) wide
  obtain ⟨a, initOne, apc, aOne, ka, da⟩ := step_imm_at (input := input)
    (code := rom) (s := Phase.initial s) (d := 5) (w := ⟨1, wide⟩) rfl (by change 1 < 12; decide)
  obtain ⟨b, initZero, bpc, bZero, kb, db⟩ := step_imm_at (input := input)
    (code := rom) (s := a) (d := 6) (w := 0) (by rw [apc]; rfl) (by rw [apc]; change 2 < 12; decide)
  have lengthFit : length < 2 ^ bits := by rw [← count]; exact (reg s 3).isLt
  have sweep : ∀ i ≤ length, ∃ u, Steps rom input (9 * i) b u ∧ u.pc = 2 ∧
      (reg u 6).val = i ∧ (reg u 5).val = 1 ∧
      (∀ j : Fin length, j.val < i → atCell u.data (output + j.val) (depth (vertices j))) ∧
      (∀ j, j < output ∨ output + i ≤ j → u.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → reg u r = reg s r) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨b, .zero b, by rw [bpc, apc]; rfl, congrArg Fin.val bZero,
        by rw [kb 5 (by decide), aOne], fun j old => by omega,
        fun _ _ => by rw [db, da]; rfl, fun r n₅ n₆ _ _ => by rw [kb r n₆, ka r n₅]; rfl⟩
    | succ i ih =>
      intro inside
      have more : i < length := by omega
      let j : Fin length := ⟨i, more⟩
      let v := vertices j
      obtain ⟨u, past, loc, cursor, one, assembled, frame, keep⟩ := ih (Nat.le_of_lt more)
      have rowVisits : atCell u.data (visits + i) v.val := by
        unfold atCell
        rw [frame _ (Or.inl (by omega))]
        exact visit j
      have rowDepth : atCell u.data (depths + v.val) (depth v) := by
        unfold atCell
        rw [frame _ (Or.inl (by have := v.isLt; omega))]
        exact depthsAt v
      obtain ⟨t, stepRow, tpc, next, result, preserved, stable⟩ := row wide input loc one cursor
        (by rw [keep 0 (by decide) (by decide) (by decide) (by decide), src])
        (by rw [keep 1 (by decide) (by decide) (by decide) (by decide), col])
        (by rw [keep 2 (by decide) (by decide) (by decide) (by decide), dst])
        (by rw [keep 3 (by decide) (by decide) (by decide) (by decide), count])
        more lengthFit (by omega) (by have := v.isLt; omega) (by omega) rowVisits rowDepth
      refine ⟨t, by rw [Nat.mul_succ]; exact past.append stepRow, tpc, next,
        by rw [stable 5 (by decide) (by decide) (by decide), one], ?_, ?_, ?_⟩
      · intro k age
        by_cases eq : k.val = i
        · have same : k = j := Fin.ext eq
          subst k
          exact result
        · unfold atCell
          rw [preserved _ (by omega)]
          exact assembled k (by omega)
      · intro addr outside
        rw [preserved _ (by omega), frame _ (by omega)]
      · intro r n₅ n₆ n₇ n₈
        rw [stable r n₆ n₇ n₈, keep r n₅ n₆ n₇ n₈]
  obtain ⟨u, visitsDone, loc, cursor, _, done, frame, keep⟩ := sweep length (Nat.le_refl _)
  obtain ⟨t, stop, tpc, stable, same⟩ := step_branchLt_false (input := input) (code := rom)
    (x := 6) (y := 3) (yesPC := 3) (noPC := 11) (by rw [loc]; rfl)
    (by rw [cursor, keep 3 (by decide) (by decide) (by decide) (by decide), count]; exact Nat.le_refl _)
    (by change 11 < 12; decide)
  have halt := step_halt_at (code := rom) (input := input) (s := t) (by rw [tpc]; rfl)
  have init : Steps rom input 2 (Phase.initial s) b := .cons initOne (.cons initZero (.zero b))
  have ran := (init.append (visitsDone.append (.cons stop (.zero t)))).halts halt
  have execution : run rom input (9 * length + 4) (Phase.initial s) = some ⟨t, 9 * length + 4⟩ := by
    simpa only [show 2 + (9 * length + 1) + 1 = 9 * length + 4 by omega] using ran
  obtain ⟨states, trace⟩ := run_has_successfulTrace execution
  exact ⟨t, states, execution, trace, trace.peak_eq,
    fun i => by rw [same]; exact done i i.isLt, fun j h => by rw [same]; exact frame j h,
    fun r n₅ n₆ n₇ n₈ => by rw [stable, keep r n₅ n₆ n₇ n₈]⟩

end PaperB.StaticLookup.RamEulerDepthGather
