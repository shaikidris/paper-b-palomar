module

public import PaperB.RamSampledJumpCell

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace PaperB.StaticLookup.SampledJumpRow

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout registers tinBase toutBase offsetBase cmd)
open RamForestProgram.DepthSeek
open RamForestProgram.Sweep
  (step_imm_at step_mov_at step_add15_at step_sub15_at step_storeData_val
    step_branchLt_true step_branchLt_false sub_val_exact mapHaltToGoto linked_return_of_halt_map)
open SampledJumpCell (jumpCellPhase run_jumpCell jumpCell_register_frame)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- An unavailable power is encoded by zero. Queries only use powers
    at most the sampled vertex's depth, so the root ID may also be zero. -/
def cell (F : JumpForest) (sample k : Nat) : Nat :=
  if 2 ^ k ≤ F.depthOf sample then F.ancestorAtDepth sample (F.depthOf sample - 2 ^ k) else 0

private def prefixCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.add 1 14 14, .add 1 1 14, .add 1 12 1, .loadData 1 1,
    .imm 9 ⟨1, wide⟩, .branchLt 6 5 6 46, .branchLt 1 9 41 7, .sub 8 1 9, .mov 0 14]

private def suffixCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.goto 42, .storeData 6 7, .imm 10 ⟨1, wide⟩, .add 6 6 10, .add 9 9 9, .goto 5, .halt]

/-- For every power, write one answer by seeking from the original
    sampled vertex. The loop does not use the previous answer as a source. -/
def rowCode (wide : 1 < 2 ^ bits) : Program M :=
  prefixCode (hi := hi) (hw := hw) wide ++
    (jumpCellPhase (hi := hi) (hw := hw)).code.map (mapHaltToGoto 9 40) ++
    suffixCode (hi := hi) (hw := hw) wide

private theorem cell_rom_size : (jumpCellPhase (hi := hi) (hw := hw)).code.size = 31 := by
  rfl'

private theorem body_size (wide : 1 < 2 ^ bits) :
    (prefixCode (hi := hi) (hw := hw) wide ++
      (jumpCellPhase (hi := hi) (hw := hw)).code.map (mapHaltToGoto 9 40)).size = 40 := by
  rw [Array.size_append, Array.size_map, cell_rom_size]
  rfl

theorem row_size (wide : 1 < 2 ^ bits) : (rowCode (hi := hi) (hw := hw) wide).size = 47 := by
  unfold rowCode
  rw [Array.size_append, body_size]
  rfl

private theorem fetchHead (wide : 1 < 2 ^ bits) (j : Nat) (inside : j < 9) :
    (rowCode (hi := hi) (hw := hw) wide)[j]? = (prefixCode (hi := hi) (hw := hw) wide)[j]? := by
  unfold rowCode
  rw [Array.getElem?_append_left (by rw [body_size]; omega), Array.getElem?_append_left inside]

private theorem fetchTail (wide : 1 < 2 ^ bits) (j : Nat) :
    (rowCode (hi := hi) (hw := hw) wide)[40 + j]? = (suffixCode (hi := hi) (hw := hw) wide)[j]? := by
  unfold rowCode
  rw [Array.getElem?_append_right (by rw [body_size]; omega), body_size,
    show 40 + j - 40 = j by omega]

private theorem fetchCell (wide : 1 < 2 ^ bits) (j : Nat) (op : Instr bits 15)
    (found : (jumpCellPhase (hi := hi) (hw := hw)).code[j]? = some op) :
    (rowCode (hi := hi) (hw := hw) wide)[9 + j]? = some (mapHaltToGoto 9 40 op) := by
  have fit := (Array.getElem?_eq_some_iff.mp found).1
  rw [cell_rom_size] at fit
  unfold rowCode
  rw [Array.getElem?_append_left (by rw [body_size]; omega),
    Array.getElem?_append_right (by change 9 ≤ 9 + j; omega)]
  rw [show 9 + j - (prefixCode (hi := hi) (hw := hw) wide).size = j by
    change 9 + j - 9 = j
    omega]
  rw [Array.getElem?_map, found]
  rfl

def rowPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (rowCode (hi := hi) (hw := hw) wide) 46 (row_size wide)
    ((fetchTail wide 6).trans rfl) (by
      let head := prefixCode (hi := hi) (hw := hw) wide
      let worker := (jumpCellPhase (hi := hi) (hw := hw)).code.map (mapHaltToGoto 9 40)
      let tail := suffixCode (hi := hi) (hw := hw) wide
      have room : (head ++ worker).toList.length = 40 := by
        rw [Array.length_toList]
        exact body_size wide
      have takeAll : (head ++ worker).toList.take 46 = (head ++ worker).toList :=
        List.take_of_length_le (by rw [room]; decide)
      have calls : worker.toList.all (@nonHalt bits M) = true := by
        apply List.all_eq_true.mpr
        intro op memory
        change op ∈ ((jumpCellPhase (hi := hi) (hw := hw)).code.map (mapHaltToGoto 9 40)).toList at memory
        rw [Array.toList_map] at memory
        obtain ⟨old, _, rfl⟩ := List.mem_map.mp memory
        cases old <;> rfl
      have early : head.toList.all (@nonHalt bits M) = true := rfl
      have last : (tail.toList.take 6).all (@nonHalt bits M) = true := rfl
      change (((head ++ worker) ++ tail).toList.take 46).all (@nonHalt bits M) = true
      rw [Array.toList_append, List.take_append, room, takeAll, Array.toList_append]
      simp only [List.all_append, early, calls]
      exact last)

/-- Record addresses remain fixed. The row's exclusive end is a word,
    even when none of the row cells will be written. -/
structure Args (base rowEnd sample : Nat) (s : State M) : Prop where
  parent : (reg s tinBase).val = base
  depth : (reg s toutBase).val = base + 1
  jump : (reg s offsetBase).val = base + 2
  zero : (reg s registers.zero).val = 0
  outEnd : (reg s 5).val = rowEnd
  sampleReg : (reg s 14).val = sample

private abbrev Stable (r : Fin 15) : Prop :=
  r ∈ ([5, 7, 11, 12, 13, 14] : List (Fin 15))

private theorem Args.keep {base rowEnd sample : Nat} {s t : State M}
    (a : Args base rowEnd sample s) (frame : ∀ r, Stable r → reg t r = reg s r) :
    Args base rowEnd sample t :=
  ⟨by rw [frame _ (by decide), a.parent], by rw [frame _ (by decide), a.depth],
    by rw [frame _ (by decide), a.jump], by rw [frame _ (by decide), a.zero],
    by rw [frame 5 (by decide), a.outEnd], by rw [frame 14 (by decide), a.sampleReg]⟩

private structure Cursor (F : JumpForest) (base row slots sample k : Nat) (s : State M) : Prop where
  pc : s.pc = 5
  args : Args base (row + slots) sample s
  out : (reg s 6).val = row + k
  sampleDepth : (reg s 1).val = F.depthOf sample
  power : k < slots → (reg s 9).val = 2 ^ k

private theorem prepare (wide : 1 < 2 ^ bits) (input : Input M) {F : JumpForest}
    {base row slots sample : Nat} (s : State M) (A : Args base (row + slots) sample s)
    (out : (reg s 6).val = row) (records : Records base F s.data) (sampleFit : sample < F.size) :
    ∃ t, Steps (rowCode (hi := hi) (hw := hw) wide) input 5 (Phase.initial s) t ∧
      Cursor F base row slots sample 0 t ∧ t.data = s.data := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have placed : Placed code 0 (recordField 1 toutBase 14) := by
    intro j op hit
    have inside : j < 4 := (List.getElem?_eq_some_iff.mp hit).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact (fetchHead wide 0 (by decide)).trans hit
    · exact (fetchHead wide 1 (by decide)).trans hit
    · exact (fetchHead wide 2 (by decide)).trans hit
    · exact (fetchHead wide 3 (by decide)).trans hit
  have fit : (reg (Phase.initial s) toutBase).val + 3 * (reg (Phase.initial s) 14).val < workCap := by
    change (reg s toutBase).val + 3 * (reg s 14).val < workCap
    have cap := records.fit
    rw [s.data_size] at cap
    change base + 3 * F.size ≤ workCap at cap
    rw [A.depth, A.sampleReg]
    omega
  obtain ⟨a, read, apc, da, cell, ka⟩ := recordField_steps input (c := code) (pc := 0)
    (dst := 1) (base := toutBase) (node := 14) (s := Phase.initial s) placed rfl
    (by rw [row_size]; decide) (by change (12 : Fin 15) ≠ 1; decide)
    (by change (14 : Fin 15) ≠ 1; decide) fit
  change a.pc = 4 at apc
  change ∀ r : Fin 15, r ≠ 1 → reg a r = reg s r at ka
  have depthCell : (s.data[base + 1 + 3 * sample]?).map Fin.val = some (reg a 1).val := by
    change s.data[(reg s toutBase).val + 3 * (reg s 14).val]? = _ at cell
    rw [A.depth, A.sampleReg] at cell
    exact congrArg (Option.map Fin.val) cell
  have depthA : (reg a 1).val = F.depthOf sample :=
    Option.some.inj (depthCell.symm.trans (records.depth sample sampleFit))
  obtain ⟨t, seed, tpc, value, kt, dt⟩ := step_imm_at (input := input)
    (code := code) (s := a) (d := 9) (w := ⟨1, wide⟩)
    (by rw [apc]; exact (fetchHead wide 4 (by decide)).trans rfl)
    (by rw [apc, row_size]; decide)
  have kept (r : Fin 15) (saved : Stable r) : reg t r = reg s r := by
    rcases (show r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 from by
      simpa only [Stable, List.mem_cons, List.not_mem_nil, or_false] using saved) with
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [kt _ (by decide), ka _ (by decide)]
  exact ⟨t, read.append (.cons seed (.zero t)),
    ⟨by rw [tpc, apc], A.keep kept,
      by rw [kt 6 (by decide), ka 6 (by decide), out, Nat.add_zero],
      by rw [kt 1 (by decide), depthA], fun _ => by rw [value]⟩,
    dt.trans da⟩

private theorem advance (wide : 1 < 2 ^ bits) (input : Input M) {F : JumpForest}
    {base row slots sample k : Nat} {s : State M} (atTail : s.pc = 42)
    (args : Args base (row + slots) sample s) (out : (reg s 6).val = row + k)
    (sampleDepth : (reg s 1).val = F.depthOf sample) (power : (reg s 9).val = 2 ^ k)
    (inside : k < slots) (wordWidth : slots ≤ bits) :
    ∃ t, Steps (rowCode (hi := hi) (hw := hw) wide) input 4 s t ∧
      Cursor F base row slots sample (k + 1) t ∧ t.data = s.data := by
  let code := rowCode (hi := hi) (hw := hw) wide
  obtain ⟨a, stamp, apc, one, ka, da⟩ := step_imm_at (input := input)
    (code := code) (s := s) (d := 10) (w := ⟨1, wide⟩)
    (by rw [atTail]; exact (fetchTail wide 2).trans rfl) (by rw [atTail, row_size]; decide)
  have stepFit : (reg a 6).val + (reg a 10).val < 2 ^ bits := by
    rw [ka 6 (by decide), out, one]
    have bound : row + slots < 2 ^ bits := args.outEnd ▸ (reg s 5).isLt
    change row + k + 1 < 2 ^ bits
    omega
  obtain ⟨v, inc, vpc, write, kv, dv⟩ := step_add15_at (input := input)
    (code := code) (s := a) (d := 6) (lhs := 6) (rhs := 10)
    (by rw [apc, atTail]; exact (fetchTail wide 3).trans rfl) (by rw [apc, atTail, row_size]; decide)
  obtain ⟨u, dbl, upc, doubled, ku, du⟩ := step_add15_at (input := input)
    (code := code) (s := v) (d := 9) (lhs := 9) (rhs := 9)
    (by rw [vpc, apc, atTail]; exact (fetchTail wide 4).trans rfl)
    (by rw [vpc, apc, atTail, row_size]; decide)
  let t : State M := {u with pc := 5}
  have back : step code input u = some (.next t) :=
    step_goto_at (by rw [upc, vpc, apc, atTail]; exact (fetchTail wide 5).trans rfl)
      (by rw [row_size]; decide)
  have keep (r : Fin 15) (a : r ≠ 10) (b : r ≠ 6) (c : r ≠ 9) : reg t r = reg s r :=
    (ku r c).trans ((kv r b).trans (ka r a))
  refine ⟨t, .cons stamp (.cons inc (.cons dbl (.cons back (.zero t)))),
    ⟨rfl, args.keep ?_, ?_, by rw [keep 1 (by decide) (by decide) (by decide), sampleDepth], ?_⟩,
    du.trans (dv.trans da)⟩
  · intro r preserved
    simp only [Stable, List.mem_cons, List.not_mem_nil, or_false] at preserved
    rcases preserved with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact keep _ (by decide) (by decide) (by decide)
  · change (reg u 6).val = _
    rw [ku 6 (by decide), write, WordOps.add_no_wrap _ _ stepFit, ka 6 (by decide), out, one]
    exact Nat.add_assoc _ _ _
  · intro more
    have old : (reg v 9).val = 2 ^ k := by rw [kv 9 (by decide), ka 9 (by decide), power]
    have powerSum : (reg v 9).val + (reg v 9).val = 2 ^ (k + 1) := by
      rw [old, Nat.pow_succ, Nat.mul_two]
    have stays : (reg v 9).val + (reg v 9).val < 2 ^ bits := by
      rw [powerSum]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    change (reg u 9).val = _
    rw [doubled, WordOps.add_no_wrap _ _ stays, powerSum]

private theorem iteration (wide : 1 < 2 ^ bits) (input : Input M)
    {F : JumpForest} {base row slots sample k : Nat} {s : State M}
    (C : Cursor F base row slots sample k s) (records : Records base F s.data)
    (inside : k < slots) (wordWidth : slots ≤ bits) (endFit : row + slots ≤ workCap)
    (nodeFit : sample < F.size) (nodes exponent : Nat) (sizeBound : F.numInserted ≤ nodes)
    (wordBound : nodes + 2 ≤ 2 ^ exponent) :
    ∃ t work, work ≤ 60 * exponent + 18 ∧ Steps (rowCode (hi := hi) (hw := hw) wide) input work s t ∧
      Cursor F base row slots sample (k + 1) t ∧
      (t.data[row + k]?).map Fin.val = some (cell F sample k) ∧
      (∀ j, j ≠ row + k → t.data[j]? = s.data[j]?) := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have power := C.power inside
  have writable : row + k < workCap := by omega
  obtain ⟨a, enter, apc, ka, da⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 6) (y := 5) (yesPC := 6) (noPC := 46)
    (by rw [C.pc]; exact (fetchHead wide 5 (by decide)).trans rfl)
    (by rw [C.out, C.args.outEnd]; omega) (by rw [row_size]; decide)
  by_cases eligible : 2 ^ k ≤ F.depthOf sample
  · obtain ⟨b, okay, bpc, kb, db⟩ := step_branchLt_false (input := input) (code := code)
      (s := a) (x := 1) (y := 9) (yesPC := 41) (noPC := 7)
      (by rw [apc]; exact (fetchHead wide 6 (by decide)).trans rfl)
      (by rw [ka 9, ka 1, power, C.sampleDepth]; exact eligible) (by rw [row_size]; decide)
    obtain ⟨c, subtract, cpc, depthVal, kc, dc⟩ := step_sub15_at (input := input)
      (code := code) (s := b) (d := 8) (lhs := 1) (rhs := 9)
      (by rw [bpc]; exact (fetchHead wide 7 (by decide)).trans rfl) (by rw [bpc, row_size]; decide)
    obtain ⟨d, restore, dpc, start, kd, dd⟩ := step_mov_at (input := input)
      (code := code) (s := c) (d := 0) (src := 14)
      (by rw [cpc, bpc]; exact (fetchHead wide 8 (by decide)).trans rfl)
      (by rw [cpc, bpc, row_size]; decide)
    have dKeep (r : Fin 15) (no₀ : r ≠ 0) (no₈ : r ≠ 8) : reg d r = reg s r :=
      (kd r no₀).trans ((kc r no₈).trans ((kb r).trans (ka r)))
    have dData := dd.trans (dc.trans (db.trans da))
    have frameD : Args base (row + slots) sample d := C.args.keep (by
      intro r saved
      simp only [Stable, List.mem_cons, List.not_mem_nil, or_false] at saved
      rcases saved with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact dKeep _ (by decide) (by decide))
    have loc : (reg d cmd).val = F.depthOf sample - 2 ^ k := by
      have le : (reg b 9).val ≤ (reg b 1).val := by rw [kb 9, kb 1, ka 9, ka 1, power, C.sampleDepth]; exact eligible
      rw [show cmd = 8 from rfl, kd 8 (by decide), depthVal, sub_val_exact le, kb 1, kb 9,
        ka 1, ka 9, C.sampleDepth, power]
    have fixed : Fixed base (F.depthOf sample - 2 ^ k) d :=
      ⟨frameD.parent, frameD.depth, frameD.jump, loc, frameD.zero⟩
    have ready : (reg d registers.ptr).val = sample := by
      rw [show registers.ptr = 0 from rfl, start, kc 14 (by decide), kb 14, ka 14, C.args.sampleReg]
    have output : (reg d 6).val = row + k := by rw [dKeep 6 (by decide) (by decide), C.out]
    obtain ⟨u, _, seekWork, value, cap, within, ancestor, atDepth, ran, _, _, read, frame⟩ :=
      run_jumpCell input F d (by rw [dData]; exact records) nodeFit eligible fixed ready output writable
        nodes exponent sizeBound wordBound
    have answerEq : value = cell F sample k := by
      rw [cell, ite_eq_left eligible]
      exact (records.valid.ancestorAtDepth_unique nodeFit
        (Nat.sub_le (F.depthOf sample) (2 ^ k))).mp ⟨ancestor, by omega⟩
    have worker : Steps code input seekWork (relocateStatePC 9 (Phase.initial d)) {u with pc := 40} :=
      linked_return_of_halt_map (entry := 9) (ret := 40) ran (fetchCell wide) (by rw [row_size]; decide)
    have startWorker : relocateStatePC 9 (Phase.initial d) = d := by
      change {d with pc := 9} = d
      have pc : d.pc = 9 := by rw [dpc, cpc, bpc]
      rw [← pc]
    rw [startWorker] at worker
    let outState : State M := {u with pc := 42}
    have skip : step code input {u with pc := 40} = some (.next outState) :=
      step_goto_at ((fetchTail wide 0).trans rfl) (by rw [row_size]; decide)
    have same (r : Fin 15) (saved : r ∈ ([1, 5, 6, 7, 9, 11, 12, 13, 14] : List (Fin 15))) :
        reg outState r = reg d r := jumpCell_register_frame input ran r saved
    have argsU : Args base (row + slots) sample outState := frameD.keep (by
      intro r saved
      simp only [Stable, List.mem_cons, List.not_mem_nil, or_false] at saved
      rcases saved with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact same _ (by decide))
    obtain ⟨t, finish, next, data⟩ := advance (F := F) (slots := slots) wide input (s := outState) rfl
      argsU (by rw [same 6 (by decide), output])
      (by rw [same 1 (by decide), dKeep 1 (by decide) (by decide), C.sampleDepth])
      (by rw [same 9 (by decide), dKeep 9 (by decide) (by decide), power]) inside wordWidth
    have head : Steps code input 4 s d := .cons enter (.cons okay (.cons subtract (.cons restore (.zero d))))
    refine ⟨t, 4 + seekWork + 5, by omega, (head.append worker).append (.cons skip finish), next, ?_, ?_⟩
    · rw [data]
      exact read.trans (congrArg some answerEq)
    · intro j other
      rw [data]
      exact (frame j other).trans (congrArg (fun words => words[j]?) dData)
  · obtain ⟨b, reject, bpc, kb, db⟩ := step_branchLt_true (input := input) (code := code)
      (s := a) (x := 1) (y := 9) (yesPC := 41) (noPC := 7)
      (by rw [apc]; exact (fetchHead wide 6 (by decide)).trans rfl)
      (by rw [ka 9, ka 1, power, C.sampleDepth]; exact Nat.lt_of_not_ge eligible)
      (by rw [row_size]; decide)
    have outB : (reg b 6).val = row + k := by rw [kb 6, ka 6, C.out]
    obtain ⟨c, write, cpc, stamp, frame, kc⟩ := step_storeData_val (input := input) (code := code)
      (s := b) (addrReg := 6) (src := 7)
      (by rw [bpc]; exact (fetchTail wide 1).trans rfl)
      (by rw [bpc, row_size]; decide) (by rwa [outB])
    have keep (r : Fin 15) : reg c r = reg s r := (kc r).trans ((kb r).trans (ka r))
    obtain ⟨t, finish, next, data⟩ := advance (F := F) (slots := slots) wide input
      (s := c) (by rw [cpc, bpc]) (C.args.keep (fun r _ => keep r))
      (by rw [keep 6, C.out]) (by rw [keep 1, C.sampleDepth]) (by rw [keep 9, power]) inside wordWidth
    refine ⟨t, 7, by omega, .cons enter (.cons reject (.cons write finish)), next, ?_, ?_⟩
    · rw [data, ← outB, stamp, kb 7, ka 7]
      change some (reg s registers.zero).val = _
      rw [C.args.zero, cell, ite_eq_right eligible]
    · intro j other
      rw [data, frame j (by rwa [outB]), db, da]

/-- Fill a sampled vertex's entire row, from its packed tree records
    and the row bounds. The final unused power is never consulted. -/
theorem run_rowPhase (wide : 1 < 2 ^ bits) (input : Input M) (s : State M) (F : JumpForest)
    {base row slots sample : Nat} (A : Args base (row + slots) sample s) (out : (reg s 6).val = row)
    (records : Records base F s.data) (nodeFit : sample < F.size)
    (wordWidth : slots ≤ bits) (endFit : row + slots ≤ workCap)
    (separate : row + slots ≤ base ∨ base + 3 * F.size ≤ row)
    (nodes exponent : Nat) (sizeBound : F.numInserted ≤ nodes) (wordBound : nodes + 2 ≤ 2 ^ exponent) :
    ∃ t states work, work ≤ slots * (60 * exponent + 18) + 7 ∧
      run (rowPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (rowPhase (hi := hi) (hw := hw) wide).code input
        (Phase.initial s) states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (∀ k < slots, (t.data[row + k]?).map Fin.val = some (cell F sample k)) ∧
      (∀ j, j < row ∨ row + slots ≤ j → t.data[j]? = s.data[j]?) ∧
      Args base (row + slots) sample t ∧ (reg t 6).val = row + slots := by
  let code := rowCode (hi := hi) (hw := hw) wide
  have scan : ∀ k ≤ slots, ∃ t work, work ≤ k * (60 * exponent + 18) + 5 ∧
      Steps code input work (Phase.initial s) t ∧ Cursor F base row slots sample k t ∧
      (∀ j < k, (t.data[row + j]?).map Fin.val = some (cell F sample j)) ∧
      (∀ j, j < row ∨ row + k ≤ j → t.data[j]? = s.data[j]?) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨t, load, cursor, data⟩ := prepare wide input s A out records nodeFit
      exact ⟨t, 5, by simp, load, cursor, fun j impossible => (Nat.not_lt_zero j impossible).elim,
        fun j _ => by rw [data]⟩
    | succ k ih =>
      intro enough
      obtain ⟨u, work, cost, path, C, previous, frame⟩ := ih (by omega)
      have keepRecord (j : Nat) (lo : base ≤ j) (upper : j < base + 3 * F.size) :
          u.data[j]? = s.data[j]? := by
        apply frame
        rcases separate with before | after <;> omega
      have live : Records base F u.data := by
        refine ⟨records.valid, ?_, ?_, ?_, ?_⟩
        · rw [u.data_size, ← s.data_size]
          exact records.fit
        · intro j accessible
          rw [keepRecord _ (by omega) (by omega)]
          exact records.parent j accessible
        · intro j accessible
          rw [keepRecord _ (by omega) (by omega)]
          exact records.depth j accessible
        · intro j accessible
          rw [keepRecord _ (by omega) (by omega)]
          exact records.jump j accessible
      obtain ⟨v, stepWork, stepBound, step, next, word, untouched⟩ :=
        iteration wide input C live (by omega) wordWidth endFit nodeFit nodes exponent sizeBound wordBound
      have settle : work + stepWork ≤ (k + 1) * (60 * exponent + 18) + 5 := by
        rw [Nat.succ_mul]
        omega
      refine ⟨v, work + stepWork, settle, path.append step, next, ?_, ?_⟩
      · intro j inside
        by_cases same : j = k
        · subst j
          exact word
        · rw [untouched _ (by omega)]
          exact previous j (by omega)
      · intro j outside
        rw [untouched _ (by omega), frame j (by omega)]
  obtain ⟨u, work, bound, path, C, filled, frame⟩ := scan slots (Nat.le_refl _)
  obtain ⟨t, done, loc, keep, data⟩ := step_branchLt_false (input := input) (code := code)
    (s := u) (x := 6) (y := 5) (yesPC := 6) (noPC := 46)
    (by rw [C.pc]; exact (fetchHead wide 5 (by decide)).trans rfl)
    (by rw [C.out, C.args.outEnd]; exact Nat.le_refl _) (by rw [row_size]; decide)
  have halt := step_halt_at (input := input) (code := code) (s := t)
    (by rw [loc]; exact (fetchTail wide 6).trans rfl)
  have ran := (path.append (.cons done (.zero t))).halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  exact ⟨t, states, work + 1 + 1, by omega, ran, trace, trace.peak_eq,
    fun k available => by rw [data]; exact filled k available,
    fun j outside => by rw [data]; exact frame j outside,
    C.args.keep (fun r _ => keep r), by rw [keep 6, C.out]⟩

/-- All canonical sampled rows fit in the single-log construction
    budget. The parameter also charges a fixed dispatch cost per row. -/
theorem rows_work_bound (n exponent dispatch : Nat) :
    let samples := blockCount n (blockWidth n)
    samples * (OracleContract.L n * (60 * exponent + 18) + (7 + dispatch)) ≤
      (9 * (n + 1)) * (60 * exponent + 25 + dispatch) := by
  intro samples
  have cells : samples * OracleContract.L n ≤ 9 * (n + 1) := boundaryJumpCells_le n
  have one : 0 < OracleContract.L n := OracleContract.one_le_L n
  have count : samples ≤ 9 * (n + 1) :=
    Nat.le_trans (Nat.le_mul_of_pos_right samples one) cells
  have fill := Nat.mul_le_mul_right (60 * exponent + 18) cells
  have overhead := Nat.mul_le_mul_right (7 + dispatch) count
  rw [Nat.mul_add samples _ (7 + dispatch), ← Nat.mul_assoc samples (OracleContract.L n),
    show 60 * exponent + 25 + dispatch = (60 * exponent + 18) + (7 + dispatch) by omega,
    Nat.mul_add (9 * (n + 1)) (60 * exponent + 18) (7 + dispatch)]
  exact Nat.add_le_add fill overhead

end PaperB.StaticLookup.SampledJumpRow
