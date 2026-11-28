module

public import PaperB.RamPackedMacroMinimum

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.SparseMinimumTable

variable {blocks : Nat} {values : Fin blocks → Nat}

private theorem power_pos {h : Nat} (T : SparseMinimumTable values h) (i : Fin h) :
    0 < (T.atLevel i).1 :=
  (T.width_eq i).symm ▸ Nat.two_pow_pos i.val

private theorem build_old (extra : Nat) (l : Fin (extra + 1)) :
    (build values (extra + 1)).atLevel (Fin.castLT l (by omega)) =
      (build values extra).atLevel l := by
  let T := build values extra
  let prev := T.atLevel ⟨extra, Nat.lt_succ_self _⟩
  let new : Σ w, SparseMinimumRow values w := ⟨prev.1 + prev.1,
    prev.2.double (power_pos T ⟨extra, Nat.lt_succ_self _⟩)⟩
  have bound : l.val < T.rows.size := by rw [T.size_eq]; exact l.isLt
  exact Array.getElem_push_lt (xs := T.rows) (x := new) bound

private theorem build_top (extra : Nat) :
    let T := build values extra
    let prev := T.atLevel ⟨extra, Nat.lt_succ_self _⟩
    (build values (extra + 1)).atLevel ⟨extra + 1, by omega⟩ =
      ⟨prev.1 + prev.1, prev.2.double (power_pos T ⟨extra, Nat.lt_succ_self _⟩)⟩ := by
  intro T prev
  let new : Σ w, SparseMinimumRow values w := ⟨prev.1 + prev.1,
    prev.2.double (power_pos T ⟨extra, Nat.lt_succ_self _⟩)⟩
  have fit : extra + 1 < (T.rows.push new).size := by rw [Array.size_push, T.size_eq]; omega
  have after : ¬ extra + 1 < T.rows.size := by rw [T.size_eq]; omega
  exact (Array.getElem_push fit).trans (dite_eq_right after)

/-- Adding later rows leaves the first row's entries unchanged. -/
theorem build_first (extra : Nat) :
    (build values extra).atLevel ⟨0, by omega⟩ = ⟨1, SparseMinimumRow.singleton values⟩ := by
  induction extra with
  | zero => rfl
  | succ k ih =>
    rw [show (⟨0, by omega⟩ : Fin (k + 1 + 1)) = Fin.castLT
      (⟨0, by omega⟩ : Fin (k + 1)) (by omega) from rfl, build_old, ih]

private theorem double_congr {a b : Σ w, SparseMinimumRow values w} (eq : a = b)
    {posA : 0 < a.1} {posB : 0 < b.1} :
    (⟨a.1 + a.1, a.2.double posA⟩ : Σ w, SparseMinimumRow values w) =
      ⟨b.1 + b.1, b.2.double posB⟩ := by
  subst b
  rfl

/-- The logical table read by the query advances by exactly the row
operation implemented by the RAM worker. -/
theorem build_next (extra i : Nat) (fits : i + 1 < extra + 1) :
    let T := build values extra
    let prev := T.atLevel ⟨i, by omega⟩
    T.atLevel ⟨i + 1, fits⟩ =
      ⟨prev.1 + prev.1, prev.2.double (power_pos T ⟨i, by omega⟩)⟩ := by
  induction extra with
  | zero => omega
  | succ k ih =>
    intro T prev
    have old : i < k + 1 := by omega
    have samePrev : prev = (build values k).atLevel ⟨i, old⟩ := build_old k ⟨i, old⟩
    by_cases last : i = k
    · subst i
      change (build values (k + 1)).atLevel ⟨k + 1, _⟩ = _
      exact (build_top k).trans (double_congr samePrev.symm)
    · have low : i + 1 < k + 1 := by omega
      change (build values (k + 1)).atLevel
        (Fin.castLT (⟨i + 1, low⟩ : Fin (k + 1)) (by omega)) = _
      exact (build_old k ⟨i + 1, low⟩).trans ((ih low).trans (double_congr samePrev.symm))

end PaperB.StaticLookup.SparseMinimumTable

namespace PaperB.StaticLookup.MacroSparseBuild

open RamProgram RamProgram.FixedROM RamMacroMinimum
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_imm_at step_storeData_at step_branchLt_true step_branchLt_false)
open WordOps (add_no_wrap)
open Machine (Word)

variable {bits inputCap workCap blocks extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Width-one row, its power and parent directory pointer. On return
the two metadata pointers are at level one. -/
def seedCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 4 ⟨1, wide⟩, .storeData 11 4, .storeData 12 1, .imm 3 0,
    .branchLt 3 5 5 9, .add 8 1 3, .storeData 8 3, .add 3 3 4, .goto 4,
    .add 11 11 4, .add 12 12 4, .halt]

def seedPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (seedCode (hi := hi) (hw := hw) wide) 11 rfl rfl rfl

/-- The same addresses that the immutable query will read after sealing. -/
structure Written {values : Fin blocks → Nat}
    (B : Banks blocks (extra + 1) workCap) (T : SparseMinimumTable values (extra + 1))
    (count : Nat) (data : Array (Word bits)) : Prop where
  power : ∀ l : Fin (extra + 1), l.val < count →
    (data[B.powerBase + l.val]?).map Fin.val = some (T.atLevel l).1
  directory : ∀ l : Fin (extra + 1), l.val < count →
    (data[B.directoryBase + l.val]?).map Fin.val = some (B.rowBase l)
  row : ∀ (l : Fin (extra + 1)) (j : Fin blocks), l.val < count →
    (data[B.rowBase l + j.val]?).map Fin.val = some ((T.atLevel l).2.atStart j).val

def SeedFrame (B : Banks blocks (extra + 1) workCap) (addr : Nat) : Prop :=
  addr ≠ B.powerBase ∧ addr ≠ B.directoryBase ∧
  (addr < B.rowsBase ∨ B.rowsBase + blocks ≤ addr)

private theorem seed_add (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {d a e : Fin 15} {p x y : Nat} (pc : s.pc = p)
    (fetch : (seedCode (hi := hi) (hw := hw) wide)[p]? = some (.add d a e))
    (next : p + 1 < 12) (left : (reg s a).val = x) (right : (reg s e).val = y)
    (fit : x + y < 2 ^ bits) :
    ∃ t, step (seedCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = p + 1 ∧
      (reg t d).val = x + y ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  let code := seedCode (hi := hi) (hw := hw) wide
  have size : code.size = 12 := rfl
  obtain ⟨t, add, loc, value, keep, frame⟩ := step_add_at (input := input)
    (code := code) (s := s) (dst := d) (lhs := a) (rhs := e)
    (pc.symm ▸ fetch) (by rwa [pc, size])
  have fit' : (reg s a).val + (reg s e).val < 2 ^ bits := by rwa [left, right]
  refine ⟨t, add, pc ▸ loc, ?_, keep, frame⟩
  rw [value, add_no_wrap _ _ fit', left, right]

private theorem seed_store (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {p addr value : Nat} {regAddr src : Fin 15} (pc : s.pc = p)
    (fetch : (seedCode (hi := hi) (hw := hw) wide)[p]? = some (.storeData regAddr src))
    (next : p + 1 < 12) (address : (reg s regAddr).val = addr) (source : (reg s src).val = value)
    (fits : addr < workCap) :
    ∃ t, step (seedCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = p + 1 ∧
      (t.data[addr]?).map Fin.val = some value ∧ (∀ r : Fin 15, reg t r = reg s r) ∧
      (∀ k, k ≠ addr → t.data[k]? = s.data[k]?) := by
  let code := seedCode (hi := hi) (hw := hw) wide
  have size : code.size = 12 := rfl
  have physical : (reg s regAddr).val < workCap := by rwa [address]
  obtain ⟨t, write, loc, data, keep⟩ := step_storeData_at (input := input) (code := code)
    (s := s) (addr := regAddr) (src := src) (pc.symm ▸ fetch) (by rwa [pc, size]) physical
  refine ⟨t, write, pc ▸ loc, ?_, keep, ?_⟩
  · rw [← address, data, Array.getElem?_set_self (by rw [s.data_size]; exact physical)]
    exact congrArg some source
  · intro k other
    rw [data, Array.getElem?_set_ne (by rw [s.data_size]; exact physical) (by rwa [address, ne_comm])]

private structure AtSeed (B : Banks blocks (extra + 1) workCap) (i : Nat) (s : State M) : Prop where
  pc : s.pc = 4
  row : (reg s 1).val = B.rowsBase
  cursor : (reg s 3).val = i
  unit : (reg s 4).val = 1
  count : (reg s 5).val = blocks
  power : (reg s 11).val = B.powerBase
  dir : (reg s 12).val = B.directoryBase

def callerRegister (r : Fin 15) : Prop := r.val = 0 ∨ r.val = 5 ∨ r.val = 13

private theorem nextSeed (B : Banks blocks (extra + 1) workCap) (wide : 1 < 2 ^ bits)
    (input : Input M) (i : Fin blocks) {s : State M} (A : AtSeed B i.val s) :
    ∃ t, Steps (seedCode (hi := hi) (hw := hw) wide) input 5 s t ∧ AtSeed B (i.val + 1) t ∧
      (t.data[B.rowsBase + i.val]?).map Fin.val = some i.val ∧
      (∀ k, k ≠ B.rowsBase + i.val → t.data[k]? = s.data[k]?) ∧
      (∀ r : Fin 15, callerRegister r → reg t r = reg s r) := by
  let code := seedCode (hi := hi) (hw := hw) wide
  have size : code.size = 12 := rfl
  obtain ⟨a, guard, apc, ak, ad⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 3) (y := 5) (yesPC := 5) (noPC := 9)
    (by rw [A.pc]; rfl) (by rw [A.cursor, A.count]; exact i.isLt) (by rw [size]; decide)
  have fit : B.rowsBase + i.val < workCap := by
    have first : B.rowBase ⟨0, by omega⟩ = B.rowsBase := by simp [Banks.rowBase]
    exact first ▸ B.cell_fits ⟨0, by omega⟩ i
  obtain ⟨v, toCell, vpc, address, vk, vd⟩ := seed_add wide input (d := 8) (a := 1) (e := 3)
    apc rfl (by decide) (by rw [ak 1, A.row]) (by rw [ak 3, A.cursor]) (Nat.lt_of_lt_of_le fit hw)
  have vIndex : (reg v 3).val = i.val := by rw [vk 3 (by decide), ak 3, A.cursor]
  obtain ⟨w, write, wpc, saved, wk, wd⟩ := seed_store wide input (src := 3)
    vpc rfl (by decide) address vIndex fit
  have wIndex : (reg w 3).val = i.val := by rw [wk 3, vIndex]
  have wUnit : (reg w 4).val = 1 := by rw [wk 4, vk 4 (by decide), ak 4, A.unit]
  have word : i.val + 1 < 2 ^ bits := Nat.lt_of_le_of_lt i.isLt (A.count ▸ (reg s 5).isLt)
  obtain ⟨f, bump, fpc, cursor, fk, fd⟩ := seed_add wide input (d := 3) (a := 3) (e := 4)
    wpc rfl (by decide) wIndex wUnit word
  let t : State M := {f with pc := 4}
  have back : step code input f = some (.next t) :=
    step_goto_at (by rw [fpc]; rfl) (by rw [size]; decide)
  have frame (r : Fin 15) (no3 : r ≠ 3) (no8 : r ≠ 8) : reg t r = reg s r :=
    (fk r no3).trans ((wk r).trans ((vk r no8).trans (ak r)))
  have lastData : t.data = w.data := fd
  refine ⟨t, .cons guard (.cons toCell (.cons write (.cons bump (.cons back (.zero t))))),
    ⟨rfl, ?_, cursor, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [frame 1 (by decide) (by decide), A.row]
  · rw [frame 4 (by decide) (by decide), A.unit]
  · rw [frame 5 (by decide) (by decide), A.count]
  · rw [frame 11 (by decide) (by decide), A.power]
  · rw [frame 12 (by decide) (by decide), A.dir]
  · rw [lastData]; exact saved
  · intro k away
    rw [lastData, wd k away, vd, ad]
  · intro r held
    unfold callerRegister at held
    exact frame r (fun eq => by subst r; omega) (fun eq => by subst r; omega)

private theorem seedInit (B : Banks blocks (extra + 1) workCap) (wide : 1 < 2 ^ bits)
    (input : Input M) (s : State M)
    (row : (reg s 1).val = B.rowsBase) (count : (reg s 5).val = blocks)
    (power : (reg s 11).val = B.powerBase) (dir : (reg s 12).val = B.directoryBase) :
    ∃ t, Steps (seedCode (hi := hi) (hw := hw) wide) input 4 (Phase.initial s) t ∧ AtSeed B 0 t ∧
      (t.data[B.powerBase]?).map Fin.val = some 1 ∧
      (t.data[B.directoryBase]?).map Fin.val = some B.rowsBase ∧
      (∀ addr, addr ≠ B.powerBase → addr ≠ B.directoryBase → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, callerRegister r → reg t r = reg s r) := by
  let code := seedCode (hi := hi) (hw := hw) wide
  let start := Phase.initial s
  have size : code.size = 12 := rfl
  have pc : start.pc = 0 := rfl
  obtain ⟨a, unit, apc, one, ak, ad⟩ := step_imm_at (input := input) (code := code)
    (s := start) (d := 4) (w := ⟨1, wide⟩) rfl (by rw [pc, size]; decide)
  let zero : Fin (extra + 1) := ⟨0, by omega⟩
  have powFit : B.powerBase < workCap := by
    have win := B.power_fits zero
    simpa only [zero, Nat.add_zero] using win
  have dirFit : B.directoryBase < workCap := by
    have win := B.directory_fits zero
    simpa only [zero, Nat.add_zero] using win
  have aPC : a.pc = 1 := by rw [apc, pc]
  obtain ⟨v, setPower, vpc, powCell, vk, vd⟩ := seed_store wide input (regAddr := 11) (src := 4)
    aPC rfl (by decide) (by rw [ak 11 (by decide)]; exact power) (by rw [one]) powFit
  obtain ⟨w, setDir, wpc, dirCell, wk, wd⟩ := seed_store wide input (regAddr := 12) (src := 1)
     (value := B.rowsBase) vpc rfl (by decide) (by rw [vk 12, ak 12 (by decide)]; exact dir)
    (by rw [vk 1, ak 1 (by decide)]; exact row) dirFit
  obtain ⟨t, cursor, tpc, cursorWord, tk, td⟩ := step_imm_at (input := input) (code := code)
    (s := w) (d := 3) (w := 0) (by rw [wpc]; rfl) (by rw [wpc, size]; decide)
  have keep (r : Fin 15) (no3 : r ≠ 3) (no4 : r ≠ 4) : reg t r = reg s r :=
    (tk r no3).trans ((wk r).trans ((vk r).trans (ak r no4)))
  have separate : B.powerBase ≠ B.directoryBase := by unfold Banks.directoryBase; omega
  refine ⟨t, .cons unit (.cons setPower (.cons setDir (.cons cursor (.zero t)))),
    ⟨by rw [tpc, wpc], ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [keep 1 (by decide) (by decide), row]
  · rw [cursorWord]; rfl
  · rw [tk 4 (by decide), wk 4, vk 4, one]
  · rw [keep 5 (by decide) (by decide), count]
  · rw [keep 11 (by decide) (by decide), power]
  · rw [keep 12 (by decide) (by decide), dir]
  · rw [td, wd _ separate]; exact powCell
  · rw [td]; exact dirCell
  · intro addr outsideP outsideD
    rw [td, wd _ outsideD, vd _ outsideP, ad]
    rfl
  · intro r held
    unfold callerRegister at held
    exact keep r (fun eq => by subst r; omega) (fun eq => by subst r; omega)

/-- Construct the initial row of the sparse table, with power and
directory metadata and the two next-level pointers ready to use. -/
theorem run_seedPhase (B : Banks blocks (extra + 1) workCap) (values : Fin blocks → Nat)
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (row : (reg s 1).val = B.rowsBase) (count : (reg s 5).val = blocks)
    (power : (reg s 11).val = B.powerBase) (dir : (reg s 12).val = B.directoryBase)
    (_capacity : B.base + payloadWords blocks (extra + 1) < 2 ^ bits) :
    ∃ t states, run (seedPhase (hi := hi) (hw := hw) wide).code input (5 * blocks + 8) (Phase.initial s) =
      some ⟨t, 5 * blocks + 8⟩ ∧
      SuccessfulTrace (seedPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s) states
        ⟨t, 5 * blocks + 8⟩ ∧ tracePeakWords input states = footprint M ∧
      Written B (SparseMinimumTable.build values extra) 1 t.data ∧
      (reg t 1).val = B.rowsBase ∧ (reg t 4).val = 1 ∧
      (reg t 11).val = B.powerBase + 1 ∧ (reg t 12).val = B.directoryBase + 1 ∧
      (∀ addr, SeedFrame B addr → t.data[addr]? = s.data[addr]?) ∧
      (∀ r : Fin 15, callerRegister r → reg t r = reg s r) := by
  let code := seedCode (hi := hi) (hw := hw) wide
  have size : code.size = 12 := rfl
  have beforePower : B.powerBase < B.rowsBase := by
    unfold Banks.rowsBase Banks.positionBase Banks.depthBase Banks.directoryBase
    omega
  have beforeDir : B.directoryBase < B.rowsBase := by
    unfold Banks.rowsBase Banks.positionBase Banks.depthBase
    omega
  obtain ⟨u, setup, inv, p0, d0, initFrame, kept0⟩ := seedInit B wide input s row count power dir
  have loop : ∀ k ≤ blocks, ∃ t, Steps code input (4 + 5 * k) (Phase.initial s) t ∧ AtSeed B k t ∧
      (∀ j : Fin blocks, j.val < k → (t.data[B.rowsBase + j.val]?).map Fin.val = some j.val) ∧
      (∀ addr, (addr < B.rowsBase ∨ B.rowsBase + k ≤ addr) → t.data[addr]? = u.data[addr]?) ∧
      (∀ r : Fin 15, callerRegister r → reg t r = reg s r) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨u, setup, inv, fun j no => False.elim (Nat.not_lt_zero j.val no), fun _ _ => rfl, kept0⟩
    | succ k ih =>
      intro bound
      obtain ⟨v, path, atRow, written, frame, kept⟩ := ih (by omega)
      let j : Fin blocks := ⟨k, bound⟩
      obtain ⟨t, advance, next, stamp, noOther, keeps⟩ := nextSeed B wide input j atRow
      rw [Nat.mul_succ, ← Nat.add_assoc]
      refine ⟨t, path.append advance, next, ?_, ?_, fun r held => (keeps r held).trans (kept r held)⟩
      · intro l past
        have index : j.val = k := rfl
        by_cases eq : l = j
        · subst l
          exact stamp
        · have different : l.val ≠ j.val := fun same => eq (Fin.ext same)
          rw [noOther _ (by omega)]
          exact written l (by omega)
      · intro addr outside
        have jIndex : j.val = k := rfl
        rw [noOther _ (by omega), frame addr (by omega)]
  obtain ⟨v, written, invLast, cells, frame, kept⟩ := loop blocks (Nat.le_refl _)
  obtain ⟨f, stop, fpc, fk, fd⟩ := step_branchLt_false (input := input) (code := code)
    (s := v) (x := 3) (y := 5) (yesPC := 5) (noPC := 9)
    (by rw [invLast.pc]; rfl) (by rw [invLast.cursor, invLast.count]; exact Nat.le_refl _) (by rw [size]; decide)
  have powFits : B.powerBase + 1 < 2 ^ bits := by
    unfold Banks.powerBase RamMacroMinimum.payloadWords at *
    omega
  have dirFits : B.directoryBase + 1 < 2 ^ bits := by
    unfold Banks.directoryBase Banks.powerBase RamMacroMinimum.payloadWords at *
    omega
  obtain ⟨a, bumpPow, apc, powerNext, ak, ad⟩ := seed_add wide input (d := 11) (a := 11) (e := 4)
    fpc rfl (by decide) (by rw [fk 11, invLast.power]) (by rw [fk 4, invLast.unit]) powFits
  obtain ⟨t, bumpDir, tpc, dirNext, tk, td⟩ := seed_add wide input (d := 12) (a := 12) (e := 4)
    apc rfl (by decide) (by rw [ak 12 (by decide), fk 12, invLast.dir])
    (by rw [ak 4 (by decide), fk 4, invLast.unit]) dirFits
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  have path := written.append (.cons stop (.cons bumpPow (.cons bumpDir (.zero t))))
  have ran := path.halts halt
  have time : 4 + 5 * blocks + 3 + 1 = 5 * blocks + 8 := by omega
  rw [time] at ran
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  have data := td.trans (ad.trans fd)
  refine ⟨t, states, ran, trace, trace.peak_eq, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, dirNext, ?_, ?_⟩
  · intro l first
    have eq : l = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (show l.val = 0 by omega)
    subst l
    rw [Nat.add_zero, data, frame _ (Or.inl beforePower), SparseMinimumTable.build_first]
    exact p0
  · intro l first
    have eq : l = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (show l.val = 0 by omega)
    subst l
    rw [Nat.add_zero, data, frame _ (Or.inl beforeDir)]
    simp only [Banks.rowBase, Nat.zero_mul, Nat.add_zero]
    exact d0
  · intro l j first
    have eq : l = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (show l.val = 0 by omega)
    subst l
    rw [data, SparseMinimumTable.build_first]
    simp only [Banks.rowBase, Nat.zero_mul, Nat.add_zero, SparseMinimumRow.singleton,
      SparseMinimumRow.atStart, Array.getElem_ofFn, id_eq]
    exact cells j j.isLt
  · rw [tk 1 (by decide), ak 1 (by decide), fk 1, invLast.row]
  · rw [tk 4 (by decide), ak 4 (by decide), fk 4, invLast.unit]
  · rw [tk 11 (by decide), powerNext]
  · intro addr outside
    rw [data, frame addr outside.2.2, initFrame addr outside.1 outside.2.1]
  · intro r live
    have no11 : r ≠ 11 := fun eq => by subst r; exact (by unfold callerRegister; decide : ¬ callerRegister 11) live
    have no12 : r ≠ 12 := fun eq => by subst r; exact (by unfold callerRegister; decide : ¬ callerRegister 12) live
    rw [tk r no12, ak r no11, fk r, kept r live]

end PaperB.StaticLookup.MacroSparseBuild
