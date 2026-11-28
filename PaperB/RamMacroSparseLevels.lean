module

public import PaperB.RamMacroSparseSeed
public import PaperB.RamMacroDoubleCell

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

namespace PaperB.StaticLookup.MacroSparseBuild

open RamProgram RamProgram.FixedROM RamMacroMinimum
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (step_imm_at step_mov_at step_storeData_at step_branchLt_true
    step_branchLt_false mapHaltToGoto linked_return_of_halt_map)
open WordOps (add_no_wrap)
open Machine (Word)

variable {bits inputCap workCap blocks extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def levelsHead : Program M := #[.branchLt 12 13 1 31, .add 2 1 5]
private def levelsTail (wide : 1 < 2 ^ bits) : Program M :=
  #[.mov 1 2, .add 4 4 4, .storeData 11 4, .storeData 12 1, .imm 14 ⟨1, wide⟩,
    .add 11 11 14, .add 12 12 14, .goto 0, .halt]

/-- Advance the complete-block table one row at a time. The row
constructor returns to the two metadata writes and cursor updates. -/
def levelsCode (wide : 1 < 2 ^ bits) : Program M :=
  levelsHead (hi := hi) (hw := hw) ++
    (MacroDoubleCell.rowPhase (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 2 23) ++
    levelsTail (hi := hi) (hw := hw) wide

private theorem worker_size (wide : 1 < 2 ^ bits) :
    (MacroDoubleCell.rowPhase (hi := hi) (hw := hw) wide).code.size = 21 := by
  change (MacroDoubleCell.rowCode (hi := hi) (hw := hw) wide).size = 21
  simp only [MacroDoubleCell.rowCode, Array.size_append, Array.size_map]
  rfl

private theorem levelsMid (wide : 1 < 2 ^ bits) :
    (levelsHead (hi := hi) (hw := hw) ++
      (MacroDoubleCell.rowPhase (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 2 23)).size = 23 := by
  simp only [Array.size_append, Array.size_map]
  rw [worker_size (hi := hi) (hw := hw) wide]
  rfl

private theorem levelsSize (wide : 1 < 2 ^ bits) :
    (levelsCode (hi := hi) (hw := hw) wide).size = 32 := by
  unfold levelsCode
  rw [Array.size_append, levelsMid]
  rfl

private theorem fetchHead (wide : 1 < 2 ^ bits) (j : Nat) (fit : j < 2) :
    (levelsCode (hi := hi) (hw := hw) wide)[j]? = (levelsHead (hi := hi) (hw := hw))[j]? := by
  unfold levelsCode
  rw [Array.getElem?_append_left (by rw [levelsMid]; omega), Array.getElem?_append_left fit]

private theorem fetchTail (wide : 1 < 2 ^ bits) (j : Nat) :
    (levelsCode (hi := hi) (hw := hw) wide)[23 + j]? = (levelsTail (hi := hi) (hw := hw) wide)[j]? := by
  unfold levelsCode
  rw [Array.getElem?_append_right (by rw [levelsMid]; omega), levelsMid, show 23 + j - 23 = j by omega]

private theorem fetchWorker (wide : 1 < 2 ^ bits) (j : Nat) (op : Instr bits 15)
    (fetch : (MacroDoubleCell.rowPhase (hi := hi) (hw := hw) wide).code[j]? = some op) :
    (levelsCode (hi := hi) (hw := hw) wide)[2 + j]? = some (mapHaltToGoto 2 23 op) := by
  have fit := (Array.getElem?_eq_some_iff.mp fetch).1
  rw [worker_size wide] at fit
  unfold levelsCode
  rw [Array.getElem?_append_left (by rw [levelsMid]; omega),
    Array.getElem?_append_right (by change 2 ≤ 2 + j; omega)]
  rw [show 2 + j - (levelsHead (hi := hi) (hw := hw) : Program M).size = j by
    change 2 + j - 2 = j
    omega]
  rw [Array.getElem?_map, fetch]
  rfl

def levelsPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (levelsCode (hi := hi) (hw := hw) wide) 31 (levelsSize wide)
    ((fetchTail wide 8).trans rfl) (by
      let first := levelsHead (hi := hi) (hw := hw)
      let worker := (MacroDoubleCell.rowPhase (hi := hi) (hw := hw) wide).code.map
        (mapHaltToGoto 2 23)
      let last := levelsTail (hi := hi) (hw := hw) wide
      have room : (first ++ worker).toList.length = 23 := by
        rw [Array.length_toList]
        exact levelsMid wide
      have takeAll : (first ++ worker).toList.take 31 = (first ++ worker).toList :=
        List.take_of_length_le (by rw [room]; decide)
      have calls : worker.toList.all (@nonHalt bits M) = true := by
        apply List.all_eq_true.mpr
        intro op membership
        change op ∈ ((MacroDoubleCell.rowPhase (hi := hi) (hw := hw) wide).code.map
          (mapHaltToGoto 2 23)).toList at membership
        rw [Array.toList_map] at membership
        obtain ⟨old, _, rfl⟩ := List.mem_map.mp membership
        cases old <;> rfl
      have early : first.toList.all (@nonHalt bits M) = true := rfl
      have suffix : (last.toList.take 8).all (@nonHalt bits M) = true := rfl
      change (((first ++ worker) ++ last).toList.take 31).all (@nonHalt bits M) = true
      rw [Array.toList_append, List.take_append, room, takeAll, Array.toList_append]
      simp only [List.all_append, early, calls]
      exact suffix)

private structure AtLevel (B : Banks blocks (extra + 1) workCap)
    (k : Fin (extra + 1)) (s : State M) : Prop where
  pc : s.pc = 0
  depth : (reg s 0).val = B.depthBase
  src : (reg s 1).val = B.rowBase k
  span : (reg s 4).val = 2 ^ k.val
  count : (reg s 5).val = blocks
  power : (reg s 11).val = B.powerBase + (k.val + 1)
  dir : (reg s 12).val = B.directoryBase + (k.val + 1)
  endDir : (reg s 13).val = B.directoryBase + (extra + 1)

/-- A doubled level publishes one width, one row pointer, and one row. -/
def LevelFrame (B : Banks blocks (extra + 1) workCap) (l : Fin (extra + 1)) (addr : Nat) : Prop :=
  addr ≠ B.powerBase + l.val ∧ addr ≠ B.directoryBase + l.val ∧
  (addr < B.rowBase l ∨ B.rowBase l + blocks ≤ addr)

private theorem row_stop (B : Banks blocks (extra + 1) workCap) (l : Fin (extra + 1)) :
    B.rowBase l + blocks ≤ B.base + payloadWords blocks (extra + 1) := by
  have step := Nat.mul_le_mul_right blocks (Nat.succ_le_of_lt l.isLt)
  rw [Nat.succ_mul] at step
  unfold Banks.rowBase Banks.rowsBase Banks.positionBase Banks.depthBase Banks.directoryBase Banks.powerBase
    payloadWords
  omega

private theorem nextRowAddr (B : Banks blocks (extra + 1) workCap)
    (l k : Fin (extra + 1)) (step : k.val = l.val + 1) :
    B.rowBase k = B.rowBase l + blocks := by
  unfold Banks.rowBase
  rw [step, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

private theorem add_level (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {d a e : Fin 15} {p x y : Nat} (pc : s.pc = p)
    (fetch : (levelsCode (hi := hi) (hw := hw) wide)[p]? = some (.add d a e))
    (next : p + 1 < 32) (left : (reg s a).val = x) (right : (reg s e).val = y)
    (fit : x + y < 2 ^ bits) :
    ∃ t, step (levelsCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = p + 1 ∧
      (reg t d).val = x + y ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  let code := levelsCode (hi := hi) (hw := hw) wide
  obtain ⟨t, add, loc, value, keep, frame⟩ := step_add_at (input := input)
    (code := code) (s := s) (dst := d) (lhs := a) (rhs := e)
    (pc.symm ▸ fetch) (by rwa [pc, levelsSize])
  have fit' : (reg s a).val + (reg s e).val < 2 ^ bits := by rwa [left, right]
  refine ⟨t, add, pc ▸ loc, ?_, keep, frame⟩
  rw [value, add_no_wrap _ _ fit', left, right]

private theorem store_level (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {p addr value : Nat} {regAddr src : Fin 15} (pc : s.pc = p)
    (fetch : (levelsCode (hi := hi) (hw := hw) wide)[p]? = some (.storeData regAddr src))
    (next : p + 1 < 32) (address : (reg s regAddr).val = addr) (source : (reg s src).val = value)
    (fits : addr < workCap) :
    ∃ t, step (levelsCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = p + 1 ∧
      (t.data[addr]?).map Fin.val = some value ∧ (∀ r : Fin 15, reg t r = reg s r) ∧
      (∀ k, k ≠ addr → t.data[k]? = s.data[k]?) := by
  let code := levelsCode (hi := hi) (hw := hw) wide
  have physical : (reg s regAddr).val < workCap := by rwa [address]
  obtain ⟨t, write, loc, data, keep⟩ := step_storeData_at (input := input) (code := code)
    (s := s) (addr := regAddr) (src := src) (pc.symm ▸ fetch) (by rwa [pc, levelsSize]) physical
  refine ⟨t, write, pc ▸ loc, ?_, keep, ?_⟩
  · rw [← address, data, Array.getElem?_set_self (by rw [s.data_size]; exact physical)]
    exact congrArg some source
  · intro k other
    rw [data, Array.getElem?_set_ne (by rw [s.data_size]; exact physical) (by rwa [address, ne_comm])]

/-- After the row worker, write the width and row pointer and advance
both metadata cursors. -/
private theorem publishLevel (B : Banks blocks (extra + 1) workCap)
    (k : Fin (extra + 1)) (widthFits : 2 ^ k.val < 2 ^ bits)
    (wide : 1 < 2 ^ bits) (input : Input M) {s : State M} (pc : s.pc = 23)
    (depth : (reg s 0).val = B.depthBase) (new : (reg s 2).val = B.rowBase k)
    (oldWidth : (reg s 4).val + (reg s 4).val = 2 ^ k.val)
    (count : (reg s 5).val = blocks) (pow : (reg s 11).val = B.powerBase + k.val)
    (dir : (reg s 12).val = B.directoryBase + k.val) (endP : (reg s 13).val = B.directoryBase + (extra + 1))
    (capacity : B.base + payloadWords blocks (extra + 1) < 2 ^ bits) :
    ∃ t, Steps (levelsCode (hi := hi) (hw := hw) wide) input 8 s t ∧ AtLevel B k t ∧
      (t.data[B.powerBase + k.val]?).map Fin.val = some (2 ^ k.val) ∧
      (t.data[B.directoryBase + k.val]?).map Fin.val = some (B.rowBase k) ∧
      (∀ j, j ≠ B.powerBase + k.val → j ≠ B.directoryBase + k.val → t.data[j]? = s.data[j]?) := by
  let code := levelsCode (hi := hi) (hw := hw) wide
  have size : code.size = 32 := levelsSize wide
  obtain ⟨a, prev, apc, old, ak, ad⟩ := step_mov_at (input := input) (code := code)
    (s := s) (d := 1) (src := 2)
    (by rw [pc]; exact (fetchTail wide 0).trans rfl) (by rw [pc, size]; decide)
  have aPC : a.pc = 24 := by rw [apc, pc]
  have oldA (x : Nat) (eq : (reg s 4).val = x) : (reg a 4).val = x := by rw [ak 4 (by decide), eq]
  obtain ⟨v, double, vpc, width, vk, vd⟩ := add_level wide input (d := 4) (a := 4) (e := 4)
    aPC ((fetchTail wide 1).trans rfl) (by decide) (oldA _ rfl) (oldA _ rfl) (by rwa [oldWidth])
  have widthV : (reg v 4).val = 2 ^ k.val := width.trans oldWidth
  have powV : (reg v 11).val = B.powerBase + k.val := by rw [vk 11 (by decide), ak 11 (by decide), pow]
  obtain ⟨p, stampP, ppc, powerCell, pk, pd⟩ := store_level wide input (regAddr := 11) (src := 4)
    vpc ((fetchTail wide 2).trans rfl) (by decide) powV widthV (B.power_fits k)
  have dirP : (reg p 12).val = B.directoryBase + k.val := by
    rw [pk 12, vk 12 (by decide), ak 12 (by decide), dir]
  have rowP : (reg p 1).val = B.rowBase k := by rw [pk 1, vk 1 (by decide), old, new]
  obtain ⟨q, stampD, qpc, directoryCell, qk, qd⟩ := store_level wide input (regAddr := 12) (src := 1)
    ppc ((fetchTail wide 3).trans rfl) (by decide) dirP rowP (B.directory_fits k)
  obtain ⟨u, set1, upc, one, uk, ud⟩ := step_imm_at (input := input) (code := code)
    (s := q) (d := 14) (w := ⟨1, wide⟩)
    (by rw [qpc]; exact (fetchTail wide 4).trans rfl) (by rw [qpc, size]; decide)
  have uPC : u.pc = 28 := by rw [upc, qpc]
  have uPow : (reg u 11).val = B.powerBase + k.val := by rw [uk 11 (by decide), qk 11, pk 11, powV]
  have uOne : (reg u 14).val = 1 := by rw [one]
  have indexFit := k.isLt
  have powFit : B.powerBase + k.val + 1 < 2 ^ bits := by
    unfold Banks.powerBase payloadWords at *
    omega
  have dirFit : B.directoryBase + k.val + 1 < 2 ^ bits := by
    unfold Banks.directoryBase Banks.powerBase payloadWords at *
    omega
  obtain ⟨w, stepPow, wpc, powerNext, wk, wd⟩ := add_level wide input (d := 11) (a := 11) (e := 14)
    uPC ((fetchTail wide 5).trans rfl) (by decide) uPow uOne powFit
  have wDir : (reg w 12).val = B.directoryBase + k.val := by
    rw [wk 12 (by decide), uk 12 (by decide), qk 12, dirP]
  have wOne : (reg w 14).val = 1 := by rw [wk 14 (by decide), uOne]
  obtain ⟨f, stepDir, fpc, dirNext, fk, fd⟩ := add_level wide input (d := 12) (a := 12) (e := 14)
    wpc ((fetchTail wide 6).trans rfl) (by decide) wDir wOne dirFit
  let t := {f with pc := 0}
  have back : step code input f = some (.next t) :=
    step_goto_at (by rw [fpc]; exact (fetchTail wide 7).trans rfl) (by rw [size]; decide)
  have saved (r : Fin 15) (low : r.val < 11 ∨ r.val = 13) : reg t r = reg q r := by
    have away (d : Fin 15) (scratch : d.val = 11 ∨ d.val = 12 ∨ d.val = 14) : r ≠ d := by
      intro eq; subst r; omega
    exact (fk r (away 12 (Or.inr (Or.inl rfl)))).trans ((wk r (away 11 (Or.inl rfl))).trans
      (uk r (away 14 (Or.inr (Or.inr rfl)))))
  have dataT : t.data = q.data := fd.trans (wd.trans ud)
  have separate : B.powerBase + k.val ≠ B.directoryBase + k.val := by
    unfold Banks.directoryBase
    omega
  refine ⟨t, .cons prev (.cons double (.cons stampP (.cons stampD (.cons set1
    (.cons stepPow (.cons stepDir (.cons back (.zero t)))))))),
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [saved 0 (Or.inl (by decide)), qk 0, pk 0, vk 0 (by decide), ak 0 (by decide), depth]
  · rw [saved 1 (Or.inl (by decide)), qk 1, rowP]
  · rw [saved 4 (Or.inl (by decide)), qk 4, pk 4, widthV]
  · rw [saved 5 (Or.inl (by decide)), qk 5, pk 5, vk 5 (by decide), ak 5 (by decide), count]
  · change (reg f 11).val = _
    rw [fk 11 (by decide), powerNext, Nat.add_assoc]
  · change (reg f 12).val = _
    rw [dirNext, Nat.add_assoc]
  · rw [saved 13 (Or.inr rfl), qk 13, pk 13, vk 13 (by decide), ak 13 (by decide), endP]
  · rw [dataT, qd _ separate]; exact powerCell
  · rw [dataT]; exact directoryCell
  · intro j otherPow otherDir
    rw [dataT, qd _ otherDir, pd _ otherPow, vd, ad]

private theorem power_before_dir (B : Banks blocks (extra + 1) workCap)
    (l k : Fin (extra + 1)) : B.powerBase + l.val < B.directoryBase + k.val := by
  have := l.isLt
  unfold Banks.directoryBase
  omega

private theorem dir_before_row (B : Banks blocks (extra + 1) workCap)
    (l k : Fin (extra + 1)) : B.directoryBase + l.val < B.rowBase k := by
  have := l.isLt
  unfold Banks.rowBase Banks.rowsBase Banks.positionBase Banks.depthBase
  omega

private theorem earlier_row (B : Banks blocks (extra + 1) workCap)
    (l k : Fin (extra + 1)) (earlier : l.val < k.val) :
    B.rowBase l + blocks ≤ B.rowBase k := by
  have ordered := Nat.mul_le_mul_right blocks (Nat.succ_le_of_lt earlier)
  rw [Nat.succ_mul] at ordered
  unfold Banks.rowBase
  omega

private theorem frame_before_level (B : Banks blocks (extra + 1) workCap)
    (l : Fin (extra + 1)) {j : Nat}
    (afterMeta : B.depthBase ≤ j) (beforeRow : j < B.rowBase l) :
    LevelFrame B l j := by
  have room := l.isLt
  have skip : B.powerBase + l.val < B.depthBase := by
    unfold Banks.depthBase Banks.directoryBase
    omega
  have skipDir : B.directoryBase + l.val < B.depthBase := by
    unfold Banks.depthBase
    omega
  exact ⟨by omega, by omega, Or.inl beforeRow⟩

theorem Written.publish {values : Fin blocks → Nat}
    {B : Banks blocks (extra + 1) workCap} {T : SparseMinimumTable values (extra + 1)}
    {l : Fin (extra + 1)} {data next : Array (Word bits)} (old : Written B T l.val data)
    (power : (next[B.powerBase + l.val]?).map Fin.val = some (T.atLevel l).1)
    (directory : (next[B.directoryBase + l.val]?).map Fin.val = some (B.rowBase l))
    (row : ∀ j : Fin blocks, (next[B.rowBase l + j.val]?).map Fin.val =
      some ((T.atLevel l).2.atStart j).val)
    (frame : ∀ addr, LevelFrame B l addr → next[addr]? = data[addr]?) :
    Written B T (l.val + 1) next := by
  constructor
  · intro k seen
    by_cases eq : k = l
    · subst k
      exact power
    · have ne : k.val ≠ l.val := fun h => eq (Fin.ext h)
      have powDir := power_before_dir B k l
      have dirRow := dir_before_row B l l
      rw [frame _ ⟨by omega, by omega, Or.inl (by omega)⟩]
      exact old.power k (by omega)
  · intro k seen
    by_cases eq : k = l
    · subst k
      exact directory
    · have ne : k.val ≠ l.val := fun h => eq (Fin.ext h)
      have powDir := power_before_dir B l k
      have dirRow := dir_before_row B k l
      rw [frame _ ⟨by omega, by omega, Or.inl (by omega)⟩]
      exact old.directory k (by omega)
  · intro k j seen
    by_cases eq : k = l
    · subst k
      exact row j
    · have ne : k.val ≠ l.val := fun h => eq (Fin.ext h)
      have earlier : k.val < l.val := by omega
      have before := earlier_row B k l earlier
      have powerBelow := power_before_dir B l l
      have dirBelow := dir_before_row B l k
      have fits := j.isLt
      rw [frame _ ⟨by omega, by omega, Or.inl (by omega)⟩]
      exact old.row k j earlier

omit hi hw in
private def rowBanks (B : Banks blocks (extra + 1) workCap) (l k : Fin (extra + 1)) :
    MacroDoubleCell.Banks blocks workCap where
  depths := B.depthBase
  oldRow := B.rowBase l
  newRow := B.rowBase k
  depthsFit := by
    have depthEnd : B.depthBase + blocks ≤ B.base + payloadWords blocks (extra + 1) := by
      unfold Banks.depthBase Banks.directoryBase Banks.powerBase payloadWords
      omega
    exact Nat.le_trans depthEnd B.fits
  oldFit := Nat.le_trans (row_stop B l) B.fits
  newFit := Nat.le_trans (row_stop B k) B.fits

private theorem advanceLevel (B : Banks blocks (extra + 1) workCap) (values : Fin blocks → Nat)
    (wide : 1 < 2 ^ bits) (input : Input M)
    (l : Fin (extra + 1)) (more : l.val + 1 < extra + 1)
    {s : State M} (A : AtLevel B l s) (W : Written B (SparseMinimumTable.build values extra) (l.val + 1) s.data)
    (depths : ∀ j : Fin blocks, (s.data[B.depthBase + j.val]?).map Fin.val = some (values j))
    (capacity : B.base + payloadWords blocks (extra + 1) < 2 ^ bits)
    (maxWidth : 2 ^ extra ≤ blocks + 1) :
    let k : Fin (extra + 1) := ⟨l.val + 1, more⟩
    ∃ t work, work ≤ 18 * blocks + 14 ∧
      Steps (levelsCode (hi := hi) (hw := hw) wide) input work s t ∧ AtLevel B k t ∧
      Written B (SparseMinimumTable.build values extra) (k.val + 1) t.data ∧
      (∀ addr, LevelFrame B k addr → t.data[addr]? = s.data[addr]?) := by
  intro k
  let code := levelsCode (hi := hi) (hw := hw) wide
  have size : code.size = 32 := levelsSize wide
  let T := SparseMinimumTable.build values extra
  let old := T.atLevel l
  have rowWidth : old.1 = 2 ^ l.val := T.width_eq l
  have pos : 0 < old.1 := by rw [rowWidth]; exact Nat.two_pow_pos _
  have kVal : k.val = l.val + 1 := rfl
  have nextRow : B.rowBase k = B.rowBase l + blocks := nextRowAddr B l k kVal
  have widthK : 2 ^ k.val < 2 ^ bits := by
    have expo : k.val ≤ extra := by have := k.isLt; omega
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) expo
    have cap := capacity
    unfold payloadWords at cap
    omega
  have word : blocks + old.1 ≤ 2 ^ bits := by
    have lLe : l.val ≤ extra := by have := l.isLt; omega
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) lLe
    have cap := capacity
    rw [rowWidth]
    unfold payloadWords at cap
    omega
  obtain ⟨a, guard, apc, ak, ad⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 12) (y := 13) (yesPC := 1) (noPC := 31)
    (by rw [A.pc]; exact (fetchHead wide 0 (by decide)).trans rfl)
    (by rw [A.dir, A.endDir]; omega) (by rw [size]; decide)
  have addrFit : B.rowBase l + blocks < 2 ^ bits := by
    rw [← nextRow]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (row_stop B k)) capacity
  obtain ⟨v, toRow, vpc, addr, vk, vd⟩ := add_level wide input (d := 2) (a := 1) (e := 5)
    apc ((fetchHead wide 1 (by decide)).trans rfl) (by decide) (by rw [ak 1, A.src])
    (by rw [ak 5, A.count]) addrFit
  let R := rowBanks (bits := bits) (inputCap := inputCap) B l k
  have oldData : v.data = s.data := vd.trans ad
  have src : MacroDoubleCell.Sources R values old.2 v.data :=
    ⟨fun j => by rw [oldData]; exact depths j, fun j => by rw [oldData]; exact W.row l j (by omega)⟩
  have depthsV : (reg v 0).val = R.depths := by rw [vk 0 (by decide), ak 0, A.depth]; rfl
  have sourceV : (reg v 1).val = R.oldRow := by rw [vk 1 (by decide), ak 1, A.src]; rfl
  have destV : (reg v 2).val = R.newRow := addr.trans nextRow.symm
  have spanV : (reg v 4).val = old.1 := by rw [vk 4 (by decide), ak 4, A.span, rowWidth]
  have countV : (reg v 5).val = blocks := by rw [vk 5 (by decide), ak 5, A.count]
  have depthBefore : R.depths + blocks ≤ R.newRow := by
    change B.depthBase + blocks ≤ B.rowBase k
    unfold Banks.rowBase Banks.rowsBase Banks.positionBase
    omega
  have sourceBefore : R.oldRow + blocks ≤ R.newRow := Nat.le_of_eq nextRow.symm
  obtain ⟨u, _, work, cost, built, _, _, cells, frameRow, keep⟩ :=
    MacroDoubleCell.run_rowPhase R values old.2 pos wide input v src depthsV
      sourceV destV spanV countV depthBefore sourceBefore word
  have linked : Steps code input work (relocateStatePC 2 (Phase.initial v)) {u with pc := 23} :=
    linked_return_of_halt_map (entry := 2) (ret := 23) built (fetchWorker wide) (by rw [size]; decide)
  have origin : relocateStatePC 2 (Phase.initial v) = v := by
    change {v with pc := 2} = v
    have at2 : v.pc = 2 := vpc
    rw [← at2]
  rw [origin] at linked
  let returned : State M := {u with pc := 23}
  have rDepth : (reg returned 0).val = B.depthBase :=
    (congrArg Fin.val (keep 0 (by unfold MacroDoubleCell.rowCallerRegister; decide))).trans depthsV
  have rRow : (reg returned 2).val = B.rowBase k :=
    (congrArg Fin.val (keep 2 (by unfold MacroDoubleCell.rowCallerRegister; decide))).trans destV
  have rCount : (reg returned 5).val = blocks :=
    (congrArg Fin.val (keep 5 (by unfold MacroDoubleCell.rowCallerRegister; decide))).trans countV
  have rWidth : (reg returned 4).val + (reg returned 4).val = 2 ^ k.val := by
    change (reg u 4).val + (reg u 4).val = _
    rw [keep 4 (by unfold MacroDoubleCell.rowCallerRegister; decide), spanV, rowWidth, kVal,
      Nat.pow_succ, Nat.mul_two]
  have rPow : (reg returned 11).val = B.powerBase + k.val := by
    change (reg u 11).val = _
    rw [keep 11 (by unfold MacroDoubleCell.rowCallerRegister; decide), vk 11 (by decide), ak 11, A.power, kVal]
  have rDir : (reg returned 12).val = B.directoryBase + k.val := by
    change (reg u 12).val = _
    rw [keep 12 (by unfold MacroDoubleCell.rowCallerRegister; decide), vk 12 (by decide), ak 12, A.dir, kVal]
  have rEnd : (reg returned 13).val = B.directoryBase + (extra + 1) := by
    change (reg u 13).val = _
    rw [keep 13 (by unfold MacroDoubleCell.rowCallerRegister; decide), vk 13 (by decide), ak 13, A.endDir]
  obtain ⟨t, publish, level, pWord, dWord, frameMeta⟩ :=
    publishLevel B k widthK wide input (s := returned) rfl rDepth rRow rWidth rCount rPow rDir rEnd capacity
  have frame (addr : Nat) (F : LevelFrame B k addr) : t.data[addr]? = s.data[addr]? := by
    rw [frameMeta addr F.1 F.2.1]
    exact (frameRow addr F.2.2).trans (congrArg (fun data : Array (Word bits) => data[addr]?) oldData)
  have newRowEq : T.atLevel k = ⟨old.1 + old.1, old.2.double pos⟩ :=
    SparseMinimumTable.build_next (values := values) extra l.val more
  refine ⟨t, 2 + work + 8, by omega, (((Steps.cons guard (.cons toRow (.zero v))).append linked).append publish),
    level, W.publish ?_ dWord ?_ frame, frame⟩
  · exact pWord.trans (congrArg some (T.width_eq k).symm)
  · intro j
    have dirRow := dir_before_row B k k
    have powDir := power_before_dir B k k
    rw [frameMeta _ (by omega) (by omega)]
    have exactRow := congrArg (fun packed : Σ w, SparseMinimumRow values w =>
      (packed.2.atStart j).val) newRowEq
    exact (cells j).trans (congrArg some exactRow.symm)

/-- Words outside all three sparse-table output banks survive the build. -/
def SparseFrame (B : Banks blocks (extra + 1) workCap) (addr : Nat) : Prop :=
  (addr < B.powerBase ∨ B.powerBase + (extra + 1) ≤ addr) ∧
  (addr < B.directoryBase ∨ B.directoryBase + (extra + 1) ≤ addr) ∧
  (addr < B.rowsBase ∨ B.rowsBase + (extra + 1) * blocks ≤ addr)

private theorem SparseFrame.level {B : Banks blocks (extra + 1) workCap} {addr : Nat}
    (outside : SparseFrame B addr) (k : Fin (extra + 1)) : LevelFrame B k addr := by
  have kFit := k.isLt
  refine ⟨by have := outside.1; omega, by have := outside.2.1; omega, ?_⟩
  rcases outside.2.2 with before | after
  · exact Or.inl (Nat.lt_of_lt_of_le before (Nat.le_add_right _ _))
  · apply Or.inr
    have width := Nat.mul_le_mul_right blocks (Nat.succ_le_of_lt kFit)
    rw [Nat.succ_mul] at width
    unfold Banks.rowBase
    omega

private theorem depth_levelFrame (B : Banks blocks (extra + 1) workCap)
    (l : Fin (extra + 1)) (j : Fin blocks) : LevelFrame B l (B.depthBase + j.val) := by
  apply frame_before_level B l (Nat.le_add_right _ _)
  have fit := j.isLt
  unfold Banks.rowBase Banks.rowsBase Banks.positionBase
  omega

/-- The final count and two bank cursors determine the macro base
without an external pointer or a memory scan. -/
structure ResultPointers (B : Banks blocks (extra + 1) workCap) (s : State M) : Prop where
  count : (reg s 5).val = blocks
  directory : (reg s 11).val = B.directoryBase
  depths : (reg s 13).val = B.depthBase

theorem ResultPointers.ofRegsEq {B : Banks blocks (extra + 1) workCap} {s t : State M}
    (P : ResultPointers B s) (same : t.regs = s.regs) : ResultPointers B t := by
  have read (r : Fin 15) : reg t r = reg s r := by
    change t.regs[r.val]'(by rw [t.regs_size]; exact r.isLt) =
      s.regs[r.val]'(by rw [s.regs_size]; exact r.isLt)
    simp only [same]
  exact ⟨by rw [read 5, P.count], by rw [read 11, P.directory], by rw [read 13, P.depths]⟩

/-- Complete the sparse table from a verified width-one row, charging
every subsequent row, both metadata writes and the final guard. -/
theorem run_levelsPhase (B : Banks blocks (extra + 1) workCap) (values : Fin blocks → Nat)
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (zero : Written B (SparseMinimumTable.build values extra) 1 s.data)
    (depths : ∀ j : Fin blocks, (s.data[B.depthBase + j.val]?).map Fin.val = some (values j))
    (depth : (reg s 0).val = B.depthBase) (row : (reg s 1).val = B.rowsBase)
    (span : (reg s 4).val = 1) (count : (reg s 5).val = blocks)
    (power : (reg s 11).val = B.powerBase + 1) (dir : (reg s 12).val = B.directoryBase + 1)
    (endDir : (reg s 13).val = B.directoryBase + (extra + 1))
    (capacity : B.base + payloadWords blocks (extra + 1) < 2 ^ bits)
    (maxWidth : 2 ^ extra ≤ blocks + 1) :
    ∃ t states work, work ≤ extra * (18 * blocks + 14) + 2 ∧
      run (levelsPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (levelsPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Written B (SparseMinimumTable.build values extra) (extra + 1) t.data ∧
      (∀ addr, SparseFrame B addr → t.data[addr]? = s.data[addr]?) ∧ ResultPointers B t := by
  let code := levelsCode (hi := hi) (hw := hw) wide
  let start := Phase.initial s
  let T := SparseMinimumTable.build values extra
  have size : code.size = 32 := levelsSize wide
  have loop : ∀ k (fit : k ≤ extra), ∃ t work, work ≤ k * (18 * blocks + 14) ∧
      Steps code input work start t ∧ AtLevel B ⟨k, by omega⟩ t ∧ Written B T (k + 1) t.data ∧
      (∀ addr, SparseFrame B addr → t.data[addr]? = s.data[addr]?) ∧
      (∀ j : Fin blocks, (t.data[B.depthBase + j.val]?).map Fin.val = some (values j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have initRowBase : B.rowBase ⟨0, by omega⟩ = B.rowsBase := by
        simp only [Banks.rowBase, Nat.zero_mul, Nat.add_zero]
      exact ⟨start, 0, Nat.zero_le _, .zero start,
        ⟨rfl, depth, row.trans initRowBase.symm, span, count, power, dir, endDir⟩,
        zero, fun _ _ => rfl, depths⟩
    | succ k ih =>
      intro fit
      obtain ⟨t, work, bound, path, inv, written, frame, keptDepths⟩ := ih (by omega)
      let l : Fin (extra + 1) := ⟨k, by omega⟩
      let next : Fin (extra + 1) := ⟨k + 1, by omega⟩
      obtain ⟨u, moreWork, moreBound, oneLevel, nextInv, nextWritten, kept⟩ :=
        advanceLevel B values wide input l (Nat.lt_succ_of_le fit) inv written keptDepths capacity maxWidth
      have budget : work + moreWork ≤ (k + 1) * (18 * blocks + 14) := by rw [Nat.succ_mul]; omega
      exact ⟨u, work + moreWork, budget, path.append oneLevel, nextInv, nextWritten,
        fun addr outside => (kept addr (outside.level next)).trans (frame addr outside),
        fun j => by rw [kept _ (depth_levelFrame B next j)]; exact keptDepths j⟩
  obtain ⟨u, work, bound, path, inv, done, unchanged, _⟩ := loop extra (Nat.le_refl _)
  obtain ⟨t, stop, atHalt, keep, data⟩ := step_branchLt_false (input := input) (code := code)
    (s := u) (x := 12) (y := 13) (yesPC := 1) (noPC := 31)
    (by rw [inv.pc]; exact (fetchHead wide 0 (by decide)).trans rfl)
    (by rw [inv.dir, inv.endDir]; exact Nat.le_refl _) (by rw [size]; decide)
  have halted : step code input t = some (.halted t) :=
    step_halt_at (by rw [atHalt]; exact (fetchTail wide 8).trans rfl)
  have ran := (path.append (.cons stop (.zero t))).halts halted
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  exact ⟨t, states, work + 1 + 1, by omega, ran, trace, trace.peak_eq,
    by rw [data]; exact done, fun addr outside => by rw [data, unchanged addr outside],
    ⟨by rw [keep 5, inv.count], by rw [keep 11, inv.power]; rfl,
      by rw [keep 13, inv.endDir]; rfl⟩⟩

/-- The packed sparse table builder runs seed and level sweep on the
same fixed arena. Block-minimum depths are its source bank. -/
def buildPhase (wide : 1 < 2 ^ bits) : Phase M :=
  (seedPhase (hi := hi) (hw := hw) wide).link (levelsPhase wide)

theorem run_buildPhase (B : Banks blocks (extra + 1) workCap) (values : Fin blocks → Nat)
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (depths : ∀ j : Fin blocks, (s.data[B.depthBase + j.val]?).map Fin.val = some (values j))
    (depth : (reg s 0).val = B.depthBase) (row : (reg s 1).val = B.rowsBase)
    (count : (reg s 5).val = blocks) (power : (reg s 11).val = B.powerBase)
    (dir : (reg s 12).val = B.directoryBase) (endDir : (reg s 13).val = B.directoryBase + (extra + 1))
    (capacity : B.base + payloadWords blocks (extra + 1) < 2 ^ bits)
    (maxWidth : 2 ^ extra ≤ blocks + 1) :
    ∃ t states work, work ≤ extra * (18 * blocks + 14) + (5 * blocks + 10) ∧
      run (buildPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Written B (SparseMinimumTable.build values extra) (extra + 1) t.data ∧
      (∀ addr, SparseFrame B addr → t.data[addr]? = s.data[addr]?) ∧ ResultPointers B t := by
  obtain ⟨u, _, seed, _, _, first, rowU, one, powU, dirU, keep, regs⟩ :=
    run_seedPhase B values wide input s row count power dir capacity
  have depthU : (reg u 0).val = B.depthBase :=
    (congrArg Fin.val (regs 0 (Or.inl rfl))).trans depth
  have countU : (reg u 5).val = blocks :=
    (congrArg Fin.val (regs 5 (Or.inr (Or.inl rfl)))).trans count
  have endU : (reg u 13).val = B.directoryBase + (extra + 1) :=
    (congrArg Fin.val (regs 13 (Or.inr (Or.inr rfl)))).trans endDir
  have heightsU : ∀ j : Fin blocks, (u.data[B.depthBase + j.val]?).map Fin.val = some (values j) := by
    intro j
    have address := j.isLt
    have before : B.depthBase + j.val < B.rowsBase := by
      unfold Banks.rowsBase Banks.positionBase
      omega
    have afterPow : B.powerBase < B.depthBase := by
      unfold Banks.depthBase Banks.directoryBase
      omega
    have afterDir : B.directoryBase < B.depthBase := by unfold Banks.depthBase; omega
    rw [keep _ ⟨by omega, by omega, Or.inl before⟩]
    exact depths j
  obtain ⟨v, _, work, bound, levels, _, _, built, levelsFrame, pointers⟩ :=
    run_levelsPhase B values wide input u first heightsU depthU rowU one countU powU dirU endU capacity maxWidth
  let right := levelsPhase (hi := hi) (hw := hw) wide
  have nonempty : 0 < right.code.size := Nat.zero_lt_of_lt right.haltFits
  obtain ⟨t, states, resultRegs, same, ran, trace, peak⟩ :=
    run_linked_pair (seedPhase (hi := hi) (hw := hw) wide) right.code nonempty seed levels
  refine ⟨t, states, 5 * blocks + 8 + work, by omega, ran, trace, peak, ?_, ?_, pointers.ofRegsEq resultRegs⟩
  · rw [same]; exact built
  · intro addr outside
    have inSeedFrame : SeedFrame B addr := by
      have beforePow := outside.1
      have beforeDir := outside.2.1
      have beforeRows := outside.2.2
      have ample : blocks ≤ (extra + 1) * blocks := Nat.le_mul_of_pos_left blocks (by omega)
      exact ⟨by omega, by omega, by omega⟩
    rw [same, levelsFrame addr outside, keep addr inSeedFrame]

/-- Budget the seed, all doubled rows, metadata and guard. -/
theorem build_work_linear (values : Fin blocks → Nat) (n : Nat)
    (countFit : blocks ≤ n / blockWidth n + 1) (levelsFit : extra + 1 ≤ OracleContract.L n) :
    extra * (18 * blocks + 14) + (5 * blocks + 10) ≤ 324 * (n + 1) := by
  have packed := (SparseMinimumTable.build values extra).macro_payload_bound n countFit levelsFit
  rw [(SparseMinimumTable.build values extra).size_eq] at packed
  have perLevel : 18 * blocks + 14 ≤ 18 * (blocks + 1) := by omega
  have seed : 5 * blocks + 10 ≤ 18 * (blocks + 1) := by omega
  calc
    _ ≤ extra * (18 * (blocks + 1)) + 18 * (blocks + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ perLevel) seed
    _ = 18 * ((extra + 1) * (blocks + 1)) := by rw [← Nat.succ_mul, Nat.succ_eq_add_one]; ac_rfl
    _ ≤ 324 * (n + 1) := by
      change 18 * ((extra + 1) * (blocks + 1)) ≤ (18 * 18) * (n + 1)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 18 packed

section Payload

variable {n : Nat}

/-- Bind the constructed sparse words and the supplied block metadata
to the exact read-only query interface after sealing. -/
theorem Written.sealed_payload {arenaCap : Nat} (input : Input M) (B : Banks blocks (extra + 1) arenaCap)
    (Q : Banks blocks (extra + 1) inputCap) (sameBase : B.base = Q.base)
    (values : Fin n → Nat) (minAt : Fin blocks → Fin n)
    (rows : Written B (SparseMinimumTable.build (fun u => values (minAt u)) extra) (extra + 1) input.words)
    (log : ∀ span ≤ blocks, (input.words[Q.base + span]?).map Fin.val = some span.log2)
    (levelsFit : ∀ span, 0 < span → span ≤ blocks → span.log2 < extra + 1)
    (depths : ∀ j : Fin blocks, (input.words[Q.depthBase + j.val]?).map Fin.val = some (values (minAt j)))
    (positions : ∀ j : Fin blocks, (input.words[Q.positionBase + j.val]?).map Fin.val = some (minAt j).val) :
    Payload input Q values minAt (SparseMinimumTable.build (fun u => values (minAt u)) extra) where
  log := log
  levelsFit := levelsFit
  power := fun l => by simpa only [Banks.powerBase, sameBase] using rows.power l l.isLt
  directory := fun l => by
    simpa only [Banks.rowBase, Banks.rowsBase, Banks.positionBase, Banks.depthBase, Banks.directoryBase,
      Banks.powerBase, sameBase] using rows.directory l l.isLt
  entries := fun l j => by
    simpa only [Banks.rowBase, Banks.rowsBase, Banks.positionBase, Banks.depthBase, Banks.directoryBase,
      Banks.powerBase, sameBase] using rows.row l j l.isLt
  depths := depths
  positions := positions

end Payload
end PaperB.StaticLookup.MacroSparseBuild
