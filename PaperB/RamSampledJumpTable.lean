module

public import PaperB.RamSampledJumpRow
public import PaperB.RamStaticEulerSeal

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace PaperB.StaticLookup.SampledJumpTable

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout tinBase toutBase offsetBase registers)
open RamForestProgram.DepthSeek (Records)
open RamForestProgram.Sweep
  (step_imm_at step_mov_at step_add15_at step_loadData_reg step_storeData_val
    step_branchLt_true step_branchLt_false mapHaltToGoto linked_return_of_halt_map)
open Machine (Word)

variable {bits inputCap workCap length width slots nodes : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw
local notation "blocks" => blockCount length width

/-- The extra cell at the end of the row bank is a return slot.
    Earlier calls use the first cell of the next, unwritten row. -/
structure Banks (length width slots nodes capacity : Nat) where
  records : Nat
  visits : Nat
  directory : Nat
  rows : Nat
  control : Nat
  recordsBefore : records + 3 * nodes ≤ directory
  visitsBefore : visits + blockCount length width * width ≤ directory
  directoryBefore : directory + blockCount length width ≤ rows
  rowsBefore : rows + blockCount length width * slots + 1 ≤ control
  controlFits : control + 5 ≤ capacity

variable (B : Banks length width slots nodes workCap)

def Banks.samplePos (_ : Banks length width slots nodes workCap) (k : Nat) : Nat := k * width
def Banks.visitAt (B : Banks length width slots nodes workCap) (k : Nat) : Nat := B.visits + k * width
def Banks.rowAt (B : Banks length width slots nodes workCap) (k : Nat) : Nat := B.rows + k * slots

private theorem block_start_lt (nonempty : 0 < length) (positive : 0 < width)
    (k : Fin blocks) : k.val * width < length := by
  have cap : k.val ≤ (length - 1) / width := Nat.le_of_lt_succ k.isLt
  have bound := (Nat.le_div_iff_mul_le positive).mp cap
  omega

private theorem block_end_ge (nonempty : 0 < length) (positive : 0 < width) :
    length ≤ blocks * width := by
  have cap : (length - 1) / width < blocks := Nat.lt_succ_self _
  have bound := (Nat.div_lt_iff_lt_mul positive).mp cap
  omega

private theorem Banks.rowAt_succ (B : Banks length width slots nodes workCap) (k : Nat) :
    B.rowAt (k + 1) = B.rowAt k + slots := by simp only [rowAt, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

private theorem Banks.visitAt_succ (B : Banks length width slots nodes workCap) (k : Nat) :
    B.visitAt (k + 1) = B.visitAt k + width := by simp only [visitAt, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

private theorem Banks.rowAt_le (B : Banks length width slots nodes workCap) {i j : Nat}
    (ordered : i ≤ j) : B.rowAt i ≤ B.rowAt j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right slots ordered) _

private theorem Banks.rowAt_before (B : Banks length width slots nodes workCap) {i : Nat}
    (inside : i ≤ blocks) : B.rowAt i < B.control := by
  have bound := B.rowAt_le inside
  have stop := B.rowsBefore
  change B.rowAt blocks + 1 ≤ B.control at stop
  omega

private theorem Banks.visitAt_before (B : Banks length width slots nodes workCap) {i : Nat}
    (inside : i ≤ blocks) : B.visitAt i ≤ B.directory := by
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right width inside) _) B.visitsBefore

variable {B}

structure Descriptor (B : Banks length width slots nodes workCap) (k : Nat)
    (data : Array (Word bits)) : Prop where
  visit : (data[B.control]?).map Fin.val = some (B.visitAt k)
  visitEnd : (data[B.control + 1]?).map Fin.val = some (B.visits + length)
  stride : (data[B.control + 2]?).map Fin.val = some width
  slotCount : (data[B.control + 3]?).map Fin.val = some slots
  directory : (data[B.control + 4]?).map Fin.val = some (B.directory + k)

def TourCells (B : Banks length width slots nodes workCap) (vertices : Fin length → Fin nodes)
    (data : Array (Word bits)) : Prop :=
  ∀ i : Fin length, (data[B.visits + i.val]?).map Fin.val = some (vertices i).val

private structure TreeRegisters (B : Banks length width slots nodes workCap) (s : State M) : Prop where
  parent : (reg s tinBase).val = B.records
  depth : (reg s toutBase).val = B.records + 1
  jump : (reg s offsetBase).val = B.records + 2
  zero : (reg s registers.zero).val = 0

private abbrev TreeLive (r : Fin 15) := r ∈ ([7, 11, 12, 13] : List (Fin 15))

private theorem TreeRegisters.keep {s t : State M} (old : TreeRegisters B s)
    (same : ∀ r, TreeLive r → reg t r = reg s r) : TreeRegisters B t :=
  ⟨by rw [same _ (by decide), old.parent], by rw [same _ (by decide), old.depth],
    by rw [same _ (by decide), old.jump], by rw [same _ (by decide), old.zero]⟩

private structure AtSample (B : Banks length width slots nodes workCap) (k : Nat) (s : State M) : Prop where
  pc : s.pc = 0
  tree : TreeRegisters B s
  control : (reg s 4).val = B.control
  output : (reg s 6).val = B.rowAt k

private def headCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 9 ⟨1, wide⟩, .loadData 0 4, .add 1 4 9, .loadData 2 1, .branchLt 0 2 5 68,
    .loadData 14 0, .add 1 1 9, .loadData 2 1, .add 0 0 2, .storeData 4 0,
    .add 1 1 9, .loadData 2 1, .add 5 6 2, .storeData 5 4,
    .add 1 1 9, .loadData 3 1, .storeData 3 6, .add 3 3 9, .storeData 1 3]

private def tailCode : Program M := #[.loadData 4 6, .goto 0, .halt]

/-- Scan the Euler visits with stride equal to block width, emitting
    one jump row and one row pointer at each block's first position. -/
def tableCode (wide : 1 < 2 ^ bits) : Program M :=
  headCode (hi := hi) (hw := hw) wide ++
    (SampledJumpRow.rowPhase (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 19 66) ++
    tailCode

private theorem middle_size (wide : 1 < 2 ^ bits) :
    (headCode (hi := hi) (hw := hw) wide ++
      (SampledJumpRow.rowPhase (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 19 66)).size = 66 := by
  simp only [Array.size_append, Array.size_map]
  change 19 + (SampledJumpRow.rowCode (hi := hi) (hw := hw) wide).size = 66
  rw [SampledJumpRow.row_size]

theorem table_size (wide : 1 < 2 ^ bits) : (tableCode (hi := hi) (hw := hw) wide).size = 69 := by
  unfold tableCode
  rw [Array.size_append, middle_size]
  rfl

private theorem fetchHead (wide : 1 < 2 ^ bits) (j : Nat) (fit : j < 19) :
    (tableCode (hi := hi) (hw := hw) wide)[j]? = (headCode (hi := hi) (hw := hw) wide)[j]? := by
  unfold tableCode
  rw [Array.getElem?_append_left (by rw [middle_size]; omega), Array.getElem?_append_left fit]

private theorem fetchTail (wide : 1 < 2 ^ bits) (j : Nat) :
    (tableCode (hi := hi) (hw := hw) wide)[66 + j]? = (tailCode (hi := hi) (hw := hw))[j]? := by
  unfold tableCode
  rw [Array.getElem?_append_right (by rw [middle_size]; omega), middle_size,
    show 66 + j - 66 = j by omega]

private theorem fetchWorker (wide : 1 < 2 ^ bits) (j : Nat) (op : Instr bits 15)
    (got : (SampledJumpRow.rowPhase (hi := hi) (hw := hw) wide).code[j]? = some op) :
    (tableCode (hi := hi) (hw := hw) wide)[19 + j]? = some (mapHaltToGoto 19 66 op) := by
  have fit := (Array.getElem?_eq_some_iff.mp got).1
  change j < (SampledJumpRow.rowCode (hi := hi) (hw := hw) wide).size at fit
  rw [SampledJumpRow.row_size] at fit
  unfold tableCode
  rw [Array.getElem?_append_left (by rw [middle_size]; omega),
    Array.getElem?_append_right (by change 19 ≤ 19 + j; omega)]
  rw [show 19 + j - (headCode (hi := hi) (hw := hw) wide).size = j by
    change 19 + j - 19 = j
    omega]
  rw [Array.getElem?_map, got]
  rfl

def tablePhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (tableCode (hi := hi) (hw := hw) wide) 68 (table_size wide)
    ((fetchTail wide 2).trans rfl) (by
      let head := headCode (hi := hi) (hw := hw) wide
      let worker := (SampledJumpRow.rowPhase (hi := hi) (hw := hw) wide).code.map (mapHaltToGoto 19 66)
      let tail := tailCode (hi := hi) (hw := hw)
      have room : (head ++ worker).toList.length = 66 := by
        rw [Array.length_toList]
        exact middle_size wide
      have allHead : (head ++ worker).toList.take 68 = (head ++ worker).toList :=
        List.take_of_length_le (by rw [room]; decide)
      have calls : worker.toList.all (@nonHalt bits M) = true := by
        apply List.all_eq_true.mpr
        intro op mem
        change op ∈ ((SampledJumpRow.rowPhase (hi := hi) (hw := hw) wide).code.map
          (mapHaltToGoto 19 66)).toList at mem
        rw [Array.toList_map] at mem
        obtain ⟨inst, _, rfl⟩ := List.mem_map.mp mem
        cases inst <;> rfl
      have early : head.toList.all (@nonHalt bits M) = true := rfl
      have late : (tail.toList.take 2).all (@nonHalt bits M) = true := rfl
      change (((head ++ worker) ++ tail).toList.take 68).all (@nonHalt bits M) = true
      rw [Array.toList_append, List.take_append, room, allHead, Array.toList_append]
      simp only [List.all_append, early, calls]
      exact late)

private theorem read (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {d a : Fin 15} {j address value : Nat} (pc : s.pc = j)
    (fetch : (tableCode (hi := hi) (hw := hw) wide)[j]? = some (.loadData d a))
    (next : j + 1 < 69) (pointer : (reg s a).val = address) (fit : address < workCap)
    (cell : (s.data[address]?).map Fin.val = some value) :
    ∃ t, step (tableCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = j + 1 ∧ (reg t d).val = value ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧
      t.data = s.data := by
  obtain ⟨t, op, loc, value, stable, data⟩ := step_loadData_reg (input := input)
    (code := tableCode (hi := hi) (hw := hw) wide) (dst := d) (addrReg := a) (pc.symm ▸ fetch)
    (by rw [pc, table_size]; exact next) (by rwa [pointer]) (by rwa [pointer])
  exact ⟨t, op, by rw [loc, pc], value, stable, data⟩

private theorem add (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {d a b : Fin 15} {j x y : Nat} (pc : s.pc = j)
    (fetch : (tableCode (hi := hi) (hw := hw) wide)[j]? = some (.add d a b))
    (next : j + 1 < 69) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (fits : x + y < 2 ^ bits) :
    ∃ t, step (tableCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = j + 1 ∧ (reg t d).val = x + y ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧
      t.data = s.data := by
  obtain ⟨t, op, loc, value, stable, data⟩ := step_add15_at (input := input)
    (code := tableCode (hi := hi) (hw := hw) wide) (pc.symm ▸ fetch)
    (by rw [pc, table_size]; exact next)
  have size : (reg s a).val + (reg s b).val < 2 ^ bits := by rwa [left, right]
  exact ⟨t, op, by rw [loc, pc], by rw [value, WordOps.add_no_wrap _ _ size, left, right], stable, data⟩

private theorem store (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {a v : Fin 15} {j address word : Nat} (pc : s.pc = j)
    (fetch : (tableCode (hi := hi) (hw := hw) wide)[j]? = some (.storeData a v))
    (next : j + 1 < 69) (pointer : (reg s a).val = address) (fit : address < workCap)
    (value : (reg s v).val = word) :
    ∃ t, step (tableCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = j + 1 ∧ (t.data[address]?).map Fin.val = some word ∧
      (∀ x, x ≠ address → t.data[x]? = s.data[x]?) ∧ (∀ r, reg t r = reg s r) := by
  obtain ⟨t, op, loc, wrote, frame, unchanged⟩ := step_storeData_val (input := input)
    (code := tableCode (hi := hi) (hw := hw) wide) (pc.symm ▸ fetch)
    (by rw [pc, table_size]; exact next) (by rwa [pointer])
  exact ⟨t, op, by rw [loc, pc], by rwa [pointer, value] at wrote,
    fun x ne => frame x (by rwa [pointer]), unchanged⟩

private structure GuardAt (B : Banks length width slots nodes workCap) (k : Nat)
    (s : State M) : Prop where
  pc : s.pc = 4
  tree : TreeRegisters B s
  control : (reg s 4).val = B.control
  output : (reg s 6).val = B.rowAt k
  visit : (reg s 0).val = B.visitAt k
  endVisit : (reg s 2).val = B.visits + length
  field : (reg s 1).val = B.control + 1
  unit : (reg s 9).val = 1

private theorem guard (wide : 1 < 2 ^ bits) (input : Input M) {k : Nat} {s : State M}
    (C : AtSample B k s) (D : Descriptor B k s.data) :
    ∃ t, Steps (tableCode (hi := hi) (hw := hw) wide) input 4 s t ∧ GuardAt B k t ∧ t.data = s.data := by
  let code := tableCode (hi := hi) (hw := hw) wide
  have room := B.controlFits
  obtain ⟨a, seed, apc, one, ka, da⟩ := step_imm_at (input := input) (code := code)
    (s := s) (d := 9) (w := ⟨1, wide⟩)
    (by rw [C.pc]; exact (fetchHead wide 0 (by decide)).trans rfl) (by rw [C.pc, table_size]; decide)
  have pA : a.pc = 1 := apc.trans (congrArg (· + 1) C.pc)
  have ctlA : (reg a 4).val = B.control := by rw [ka 4 (by decide), C.control]
  obtain ⟨b, got, bpc, visit, kb, db⟩ := read wide input (d := 0) (a := 4)
    pA ((fetchHead wide 1 (by decide)).trans rfl) (by decide) ctlA (by omega)
    (by rw [da]; exact D.visit)
  have ctlB : (reg b 4).val = B.control := by rw [kb 4 (by decide), ctlA]
  have unitB : (reg b 9).val = 1 := by rw [kb 9 (by decide), one]
  obtain ⟨c, toEnd, cpc, field, kc, dc⟩ := add wide input (d := 1) (a := 4) (b := 9)
    bpc ((fetchHead wide 2 (by decide)).trans rfl) (by decide) ctlB unitB (by omega)
  obtain ⟨t, loadEnd, tpc, stop, kt, dt⟩ := read wide input (d := 2) (a := 1)
    cpc ((fetchHead wide 3 (by decide)).trans rfl) (by decide) field (by omega)
    (by rw [dc, db, da]; exact D.visitEnd)
  have keeps (r : Fin 15) (n₀ : r ≠ 0) (n₁ : r ≠ 1) (n₂ : r ≠ 2) (n₉ : r ≠ 9) :
      reg t r = reg s r := (kt r n₂).trans ((kc r n₁).trans ((kb r n₀).trans (ka r n₉)))
  refine ⟨t, .cons seed (.cons got (.cons toEnd (.cons loadEnd (.zero t)))),
    ⟨tpc, C.tree.keep ?_, by rw [keeps 4 (by decide) (by decide) (by decide) (by decide), C.control],
      by rw [keeps 6 (by decide) (by decide) (by decide) (by decide), C.output],
      by rw [kt 0 (by decide), kc 0 (by decide), visit], stop,
      by rw [kt 1 (by decide), field],
      by rw [kt 9 (by decide), kc 9 (by decide), unitB]⟩, dt.trans (dc.trans (db.trans da))⟩
  intro r saved
  simp only [TreeLive, List.mem_cons, List.not_mem_nil, or_false] at saved
  rcases saved with rfl | rfl | rfl | rfl
  all_goals exact keeps _ (by decide) (by decide) (by decide) (by decide)

private theorem prepareWorker (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (nonempty : 0 < length) (positive : 0 < width) (k : Fin blocks)
    (vertices : Fin length → Fin nodes) (C : GuardAt B k.val s)
    (D : Descriptor B k.val s.data) (source : TourCells B vertices s.data) :
    let sample := vertices ⟨B.samplePos k.val, block_start_lt nonempty positive k⟩
    ∃ t, Steps (tableCode (hi := hi) (hw := hw) wide) input 15 s t ∧ t.pc = 19 ∧
      SampledJumpRow.Args B.records (B.rowAt (k.val + 1)) sample.val t ∧
      (reg t 6).val = B.rowAt k.val ∧ Descriptor B (k.val + 1) t.data ∧
      (t.data[B.rowAt (k.val + 1)]?).map Fin.val = some B.control ∧
      (t.data[B.directory + k.val]?).map Fin.val = some (B.rowAt k.val) ∧
      (∀ j, j ≠ B.control → j ≠ B.control + 4 → j ≠ B.rowAt (k.val + 1) →
        j ≠ B.directory + k.val → t.data[j]? = s.data[j]?) := by
  intro sample
  let code := tableCode (hi := hi) (hw := hw) wide
  have room := B.controlFits
  have kFit := k.isLt
  have before := B.visitAt_before (Nat.le_of_lt kFit)
  have nextVisit := B.visitAt_before (show k.val + 1 ≤ blocks by omega)
  have endRow := B.rowAt_before (show k.val + 1 ≤ blocks by omega)
  have rowBefore := B.rowAt_le (show k.val ≤ k.val + 1 by omega)
  have rowStart : B.rows ≤ B.rowAt k.val := Nat.le_add_right _ _
  have beforeDir := B.directoryBefore
  have dirFit : B.directory + k.val < B.rows := by omega
  have ordered : B.visitAt k.val < B.visits + length := by
    have fit := block_start_lt nonempty positive k
    unfold Banks.visitAt
    omega
  obtain ⟨a, enter, apc, ka, da⟩ := step_branchLt_true (input := input) (code := code)
    (s := s) (x := 0) (y := 2) (yesPC := 5) (noPC := 68)
    (by rw [C.pc]; exact (fetchHead wide 4 (by decide)).trans rfl)
    (by rw [C.visit, C.endVisit]; exact ordered) (by rw [table_size]; decide)
  obtain ⟨b, loadVertex, bpc, vertex, kb, db⟩ := read wide input (d := 14) (a := 0)
    apc ((fetchHead wide 5 (by decide)).trans rfl) (by decide)
    (by rw [ka 0, C.visit]) (by omega)
    (by rw [da]; exact source ⟨B.samplePos k.val, block_start_lt nonempty positive k⟩)
  have fieldB : (reg b 1).val = B.control + 1 := by rw [kb 1 (by decide), ka 1, C.field]
  have oneB : (reg b 9).val = 1 := by rw [kb 9 (by decide), ka 9, C.unit]
  obtain ⟨c, toStride, cpc, strideAddr, kc, dc⟩ := add wide input (d := 1) (a := 1) (b := 9)
    bpc ((fetchHead wide 6 (by decide)).trans rfl) (by decide) fieldB oneB (by omega)
  have addrC : (reg c 1).val = B.control + 2 := by rw [strideAddr]
  obtain ⟨d, readStride, dpc, stride, kd, dd⟩ := read wide input (d := 2) (a := 1)
    cpc ((fetchHead wide 7 (by decide)).trans rfl) (by decide) addrC (by omega)
    (by rw [dc, db, da]; exact D.stride)
  have visitD : (reg d 0).val = B.visitAt k.val := by
    rw [kd 0 (by decide), kc 0 (by decide), kb 0 (by decide), ka 0, C.visit]
  have addVisit : B.visitAt k.val + width < 2 ^ bits := by rw [← B.visitAt_succ]; omega
  obtain ⟨e, strideStep, epc, nextAddr, ke, de⟩ := add wide input (d := 0) (a := 0) (b := 2)
    dpc ((fetchHead wide 8 (by decide)).trans rfl) (by decide) visitD stride addVisit
  have controlE : (reg e 4).val = B.control := by
    rw [ke 4 (by decide), kd 4 (by decide), kc 4 (by decide), kb 4 (by decide), ka 4, C.control]
  obtain ⟨f, updateVisit, fpc, visitWord, oldVisitFrame, kf⟩ := store wide input (a := 4) (v := 0) (word := B.visitAt (k.val + 1))
    epc ((fetchHead wide 9 (by decide)).trans rfl) (by decide) controlE (by omega)
    (by rw [nextAddr, B.visitAt_succ])
  have eData := de.trans (dd.trans (dc.trans (db.trans da)))
  have fFrame (x : Nat) (other : x ≠ B.control) : f.data[x]? = s.data[x]? := by
    rw [oldVisitFrame x other, eData]
  have addrF : (reg f 1).val = B.control + 2 := by rw [kf 1, ke 1 (by decide), kd 1 (by decide), addrC]
  have oneF : (reg f 9).val = 1 := by rw [kf 9, ke 9 (by decide), kd 9 (by decide), kc 9 (by decide), oneB]
  obtain ⟨g, toWidth, gpc, widthAddr, kg, dg⟩ := add wide input (d := 1) (a := 1) (b := 9)
    fpc ((fetchHead wide 10 (by decide)).trans rfl) (by decide) addrF oneF (by omega)
  have addrG : (reg g 1).val = B.control + 3 := by rw [widthAddr]
  obtain ⟨h, readWidth, hpc, slotCount, kh, dh⟩ := read wide input (d := 2) (a := 1)
    gpc ((fetchHead wide 11 (by decide)).trans rfl) (by decide) addrG (by omega)
    (by rw [dg, fFrame _ (by omega)]; exact D.slotCount)
  have outH : (reg h 6).val = B.rowAt k.val := by
    rw [kh 6 (by decide), kg 6 (by decide), kf 6, ke 6 (by decide), kd 6 (by decide),
      kc 6 (by decide), kb 6 (by decide), ka 6, C.output]
  obtain ⟨i, makeEnd, ipc, rowEnd, ki, di⟩ := add wide input (d := 5) (a := 6) (b := 2)
    hpc ((fetchHead wide 12 (by decide)).trans rfl) (by decide) outH slotCount
    (by rw [← B.rowAt_succ]; omega)
  have rowEndI : (reg i 5).val = B.rowAt (k.val + 1) := by rw [rowEnd, B.rowAt_succ]
  have ctlI : (reg i 4).val = B.control := by
    rw [ki 4 (by decide), kh 4 (by decide), kg 4 (by decide), kf 4, controlE]
  obtain ⟨l, saveReturn, lpc, marker, mFrame, kl⟩ := store wide input (a := 5) (v := 4)
    ipc ((fetchHead wide 13 (by decide)).trans rfl) (by decide) rowEndI (by omega) ctlI
  have oneL : (reg l 9).val = 1 := by
    rw [kl 9, ki 9 (by decide), kh 9 (by decide), kg 9 (by decide), oneF]
  have addrL : (reg l 1).val = B.control + 3 := by rw [kl 1, ki 1 (by decide), kh 1 (by decide), addrG]
  have lFrame (x : Nat) (old : x ≠ B.control) (outside : x ≠ B.rowAt (k.val + 1)) :
      l.data[x]? = s.data[x]? := by rw [mFrame x outside, di, dh, dg, fFrame x old]
  obtain ⟨m, toDir, mpc, dirField, km, dm⟩ := add wide input (d := 1) (a := 1) (b := 9)
    lpc ((fetchHead wide 14 (by decide)).trans rfl) (by decide) addrL oneL (by omega)
  have addrM : (reg m 1).val = B.control + 4 := by rw [dirField]
  obtain ⟨n, readDir, npc, dir, kn, dn⟩ := read wide input (d := 3) (a := 1)
    mpc ((fetchHead wide 15 (by decide)).trans rfl) (by decide) addrM (by omega)
    (by rw [dm, lFrame _ (by omega) (by omega)]; exact D.directory)
  have outN : (reg n 6).val = B.rowAt k.val := by
    rw [kn 6 (by decide), km 6 (by decide), kl 6, ki 6 (by decide), outH]
  obtain ⟨o, putDir, opc, pointer, pointerFrame, ko⟩ := store wide input (a := 3) (v := 6)
    npc ((fetchHead wide 16 (by decide)).trans rfl) (by decide) dir (by omega) outN
  have daO : (reg o 3).val = B.directory + k.val := by rw [ko 3, dir]
  have unitO : (reg o 9).val = 1 := by rw [ko 9, kn 9 (by decide), km 9 (by decide), oneL]
  obtain ⟨p, incDir, ppc, dirNext, kp, dp⟩ := add wide input (d := 3) (a := 3) (b := 9)
    opc ((fetchHead wide 17 (by decide)).trans rfl) (by decide) daO unitO (by omega)
  have indexP : (reg p 1).val = B.control + 4 := by rw [kp 1 (by decide), ko 1, kn 1 (by decide), addrM]
  obtain ⟨t, putNext, tpc, nextDirectory, dirFrame, kt⟩ := store wide input (a := 1) (v := 3) (word := B.directory + (k.val + 1))
    ppc ((fetchHead wide 18 (by decide)).trans rfl) (by decide) indexP (by omega)
    (by rw [dirNext, Nat.add_assoc])
  have remains (r : Fin 15) (no₀ : r ≠ 0) (no₁ : r ≠ 1) (no₂ : r ≠ 2) (no₃ : r ≠ 3) (no₅ : r ≠ 5) :
      reg t r = reg b r :=
    (kt r).trans ((kp r no₃).trans ((ko r).trans ((kn r no₃).trans ((km r no₁).trans
      ((kl r).trans ((ki r no₅).trans ((kh r no₂).trans ((kg r no₁).trans ((kf r).trans
        ((ke r no₀).trans ((kd r no₂).trans (kc r no₁))))))))))))
  have args : SampledJumpRow.Args B.records (B.rowAt (k.val + 1)) sample.val t := by
    have fieldKeep (r : Fin 15) (saved : TreeLive r) : reg t r = reg s r := by
      simp only [TreeLive, List.mem_cons, List.not_mem_nil, or_false] at saved
      rcases saved with rfl | rfl | rfl | rfl
      all_goals rw [remains _ (by decide) (by decide) (by decide) (by decide) (by decide), kb _ (by decide), ka _]
    have frame := C.tree.keep fieldKeep
    exact ⟨frame.parent, frame.depth, frame.jump, frame.zero,
      by rw [kt 5, kp 5 (by decide), ko 5, kn 5 (by decide), km 5 (by decide), kl 5, rowEndI],
      by rw [remains 14 (by decide) (by decide) (by decide) (by decide) (by decide), vertex]⟩
  have endFrame (x : Nat) (skipDir : x ≠ B.control + 4) (skipPointer : x ≠ B.directory + k.val) :
      t.data[x]? = l.data[x]? := by
    rw [dirFrame x skipDir, dp, pointerFrame x skipPointer, dn, dm]
  have allFrame (x : Nat) (old : x ≠ B.control) (skipDir : x ≠ B.control + 4)
      (outside : x ≠ B.rowAt (k.val + 1)) (skipPointer : x ≠ B.directory + k.val) :
      t.data[x]? = s.data[x]? := (endFrame x skipDir skipPointer).trans (lFrame x old outside)
  have next : Descriptor B (k.val + 1) t.data := by
    refine ⟨?_, ?_, ?_, ?_, nextDirectory⟩
    · rw [endFrame _ (by omega) (by omega), mFrame _ (by omega), di, dh, dg]
      exact visitWord
    · rw [allFrame _ (by omega) (by omega) (by omega) (by omega)]
      exact D.visitEnd
    · rw [allFrame _ (by omega) (by omega) (by omega) (by omega)]
      exact D.stride
    · rw [allFrame _ (by omega) (by omega) (by omega) (by omega)]
      exact D.slotCount
  have sampleRun : Steps code input 6 s f :=
    .cons enter (.cons loadVertex (.cons toStride (.cons readStride (.cons strideStep (.cons updateVisit (.zero f))))))
  have rowRun : Steps code input 4 f l :=
    .cons toWidth (.cons readWidth (.cons makeEnd (.cons saveReturn (.zero l))))
  have dirRun : Steps code input 5 l t :=
    .cons toDir (.cons readDir (.cons putDir (.cons incDir (.cons putNext (.zero t)))))
  refine ⟨t, (sampleRun.append rowRun).append dirRun, tpc, args, ?_, next, ?_, ?_, allFrame⟩
  · rw [kt 6, kp 6 (by decide), ko 6, outN]
  · rw [endFrame _ (by omega) (by have mono := B.rowAt_le (show k.val ≤ k.val + 1 by omega); omega)]
    exact marker
  · rw [dirFrame _ (by omega), dp]
    exact pointer

/-- Dispatch one Euler sample and resume from its successor row.
    The row-end marker is outside the writes of the nested row worker. -/
private theorem iteration (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (F : JumpForest) (size : F.size = nodes) (nonempty : 0 < length) (positive : 0 < width)
    (k : Fin blocks) (vertices : Fin length → Fin nodes) (C : AtSample B k.val s)
    (D : Descriptor B k.val s.data) (source : TourCells B vertices s.data)
    (packed : Records B.records F s.data) (wordWidth : slots ≤ bits)
    (exponent : Nat) (numInserted : F.numInserted ≤ nodes) (wordBound : nodes + 2 ≤ 2 ^ exponent) :
    let sample := vertices ⟨B.samplePos k.val, block_start_lt nonempty positive k⟩
    ∃ t work, work ≤ slots * (60 * exponent + 18) + 28 ∧
      Steps (tableCode (hi := hi) (hw := hw) wide) input work s t ∧ AtSample B (k.val + 1) t ∧
      Descriptor B (k.val + 1) t.data ∧
      (t.data[B.directory + k.val]?).map Fin.val = some (B.rowAt k.val) ∧
      (∀ j < slots, (t.data[B.rowAt k.val + j]?).map Fin.val = some (SampledJumpRow.cell F sample.val j)) ∧
      (∀ j, j ≠ B.control → j ≠ B.control + 4 → j ≠ B.directory + k.val →
        (j < B.rowAt k.val ∨ B.rowAt (k.val + 1) < j) → t.data[j]? = s.data[j]?) := by
  intro sample
  let code := tableCode (hi := hi) (hw := hw) wide
  obtain ⟨a, get, guardAt, da⟩ := guard wide input C D
  obtain ⟨h, setup, atNineteen, args, out, next, marker, directory, frame⟩ :=
    prepareWorker wide input a nonempty positive k vertices guardAt
      (by rw [da]; exact D) (by rw [da]; exact source)
  have before : B.records + 3 * F.size ≤ B.directory := calc
    _ = B.records + 3 * nodes := congrArg (fun n => B.records + 3 * n) size
    _ ≤ _ := B.recordsBefore
  have dir := B.directoryBefore
  have bound := B.controlFits
  have rowStart : B.rows ≤ B.rowAt k.val := Nat.le_add_right _ _
  have rowBefore := B.rowAt_le (show k.val ≤ k.val + 1 by omega)
  have endBefore := B.rowAt_before (show k.val + 1 ≤ blocks by have := k.isLt; omega)
  have nextAddress : B.rowAt k.val + slots = B.rowAt (k.val + 1) := (B.rowAt_succ k.val).symm
  have unchanged (j : Nat) (lo : B.records ≤ j) (upper : j < B.records + 3 * F.size) :
      h.data[j]? = s.data[j]? := by
    rw [frame j (by omega) (by omega) (by omega) (by omega), da]
  have live : Records B.records F h.data := by
    refine ⟨packed.valid, ?_, ?_, ?_, ?_⟩
    · rw [h.data_size, ← s.data_size]
      exact packed.fit
    · intro j ok
      rw [unchanged _ (by omega) (by omega)]
      exact packed.parent j ok
    · intro j ok
      rw [unchanged _ (by omega) (by omega)]
      exact packed.depth j ok
    · intro j ok
      rw [unchanged _ (by omega) (by omega)]
      exact packed.jump j ok
  have sampleFit : sample.val < F.size := Nat.lt_of_lt_of_le sample.isLt (Nat.le_of_eq size.symm)
  have rowArgs : SampledJumpRow.Args B.records (B.rowAt k.val + slots) sample.val h := by
    rw [nextAddress]
    exact args
  obtain ⟨u, _, rowWork, amount, ran, _, _, values, keep, finalArgs, endOut⟩ :=
    SampledJumpRow.run_rowPhase wide input h F rowArgs out live sampleFit wordWidth
      (by rw [nextAddress]; omega) (Or.inr (by omega)) nodes exponent numInserted wordBound
  have rowPath : Steps code input rowWork (relocateStatePC 19 (Phase.initial h)) {u with pc := 66} :=
    linked_return_of_halt_map (entry := 19) (ret := 66) ran (fetchWorker wide) (by rw [table_size]; decide)
  have sameHead : relocateStatePC 19 (Phase.initial h) = h := by
    change {h with pc := 19} = h
    rw [← atNineteen]
  rw [sameHead] at rowPath
  have saved : (u.data[B.rowAt (k.val + 1)]?).map Fin.val = some B.control := by
    rw [keep _ (Or.inr (by rw [nextAddress]; exact Nat.le_refl _)), marker]
  let v : State M := {u with pc := 66}
  obtain ⟨w, restore, wpc, descriptor, kw, dw⟩ := read wide input (s := v) (d := 4) (a := 6)
    rfl ((fetchTail wide 0).trans rfl) (by change 67 < 69; decide)
    (by change (reg u 6).val = _; rw [endOut, nextAddress]) (by omega) saved
  change ∀ r : Fin 15, r ≠ 4 → reg w r = reg u r at kw
  let t : State M := {w with pc := 0}
  have back : step code input w = some (.next t) :=
    step_goto_at (by rw [wpc]; exact (fetchTail wide 1).trans rfl) (by rw [table_size]; decide)
  have combined : Steps code input (4 + 15 + rowWork + 2) s t :=
    ((get.append setup).append rowPath).append (.cons restore (.cons back (.zero t)))
  have dataT : t.data = u.data := dw
  have tree : TreeRegisters B t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (reg w tinBase).val = _
      rw [kw _ (by decide), finalArgs.parent]
    · change (reg w toutBase).val = _
      rw [kw _ (by decide), finalArgs.depth]
    · change (reg w offsetBase).val = _
      rw [kw _ (by decide), finalArgs.jump]
    · change (reg w registers.zero).val = _
      rw [kw _ (by decide), finalArgs.zero]
  refine ⟨t, _, by omega, combined, ⟨rfl, tree, descriptor, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change (reg w 6).val = _
    rw [kw 6 (by decide), endOut, nextAddress]
  · constructor
    · rw [dataT, keep _ (Or.inr (by omega))]; exact next.visit
    · rw [dataT, keep _ (Or.inr (by omega))]; exact next.visitEnd
    · rw [dataT, keep _ (Or.inr (by omega))]; exact next.stride
    · rw [dataT, keep _ (Or.inr (by omega))]; exact next.slotCount
    · rw [dataT, keep _ (Or.inr (by omega))]; exact next.directory
  · rw [dataT, keep _ (Or.inl (by have := k.isLt; omega))]
    exact directory
  · intro j inside
    rw [dataT]
    exact values j inside
  · intro j c₀ c₄ dirCell outside
    have fromRow : j < B.rowAt k.val ∨ B.rowAt k.val + slots ≤ j := by rw [nextAddress]; omega
    rw [dataT, keep j fromRow, frame j c₀ c₄ (by omega) dirCell, da]

structure Completed {arenaCap : Nat} (B : Banks length width slots nodes arenaCap) (nonempty : 0 < length)
    (positive : 0 < width) (F : JumpForest) (vertices : Fin length → Fin nodes)
    (count : Nat) (data : Array (Word bits)) : Prop where
  directory : ∀ j : Fin blocks, j.val < count →
    (data[B.directory + j.val]?).map Fin.val = some (B.rowAt j.val)
  rows : ∀ (j : Fin blocks) (k : Nat), j.val < count → k < slots →
    let sample := vertices ⟨B.samplePos j.val, block_start_lt nonempty positive j⟩
    (data[B.rowAt j.val + k]?).map Fin.val = some (SampledJumpRow.cell F sample.val k)

/-- The sweep writes only its directory, row bank including the one
    return slot, and the two mutable descriptor words. -/
def Outside (B : Banks length width slots nodes workCap) (j : Nat) : Prop :=
  (j < B.directory ∨ B.directory + blocks ≤ j) ∧
  (j < B.rows ∨ B.rows + blocks * slots + 1 ≤ j) ∧ j ≠ B.control ∧ j ≠ B.control + 4

theorem run_tablePhase (wide : 1 < 2 ^ bits) (input : Input M) (s : State M) (F : JumpForest)
    (size : F.size = nodes) (nonempty : 0 < length) (positive : 0 < width)
    (vertices : Fin length → Fin nodes) (base : (reg s tinBase).val = B.records)
    (depth : (reg s toutBase).val = B.records + 1) (jump : (reg s offsetBase).val = B.records + 2)
    (zero : (reg s registers.zero).val = 0) (ctl : (reg s 4).val = B.control)
    (output : (reg s 6).val = B.rows) (descriptor : Descriptor B 0 s.data)
    (source : TourCells B vertices s.data) (records : Records B.records F s.data)
    (wordWidth : slots ≤ bits) (exponent : Nat) (numInserted : F.numInserted ≤ nodes)
    (wordBound : nodes + 2 ≤ 2 ^ exponent) :
    ∃ t states work, work ≤ blocks * (slots * (60 * exponent + 18) + 28) + 6 ∧
      run (tablePhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (tablePhase (hi := hi) (hw := hw) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ Completed B nonempty positive F vertices blocks t.data ∧
      (reg t 4).val = B.control ∧
      (∀ j, Outside B j → t.data[j]? = s.data[j]?) := by
  let code := tableCode (hi := hi) (hw := hw) wide
  let start := Phase.initial s
  let perRow := slots * (60 * exponent + 18) + 28
  have initial : AtSample B 0 start := ⟨rfl, ⟨base, depth, jump, zero⟩, ctl, by
    change (reg s 6).val = B.rowAt 0
    simpa only [Banks.rowAt, Nat.zero_mul, Nat.add_zero] using output⟩
  have beforeRecords : B.records + 3 * F.size ≤ B.directory := calc
    _ = B.records + 3 * nodes := congrArg (fun n => B.records + 3 * n) size
    _ ≤ _ := B.recordsBefore
  have beforeVisits := B.visitsBefore
  have fullVisits := block_end_ge nonempty positive
  have beforeDir := B.directoryBefore
  have beforeRows := B.rowsBefore
  have scan : ∀ k ≤ blocks, ∃ u work, work ≤ k * perRow ∧ Steps code input work start u ∧
      AtSample B k u ∧ Descriptor B k u.data ∧ Completed B nonempty positive F vertices k u.data ∧
      (∀ j, Outside B j → u.data[j]? = s.data[j]?) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨start, 0, Nat.zero_le _, .zero start, initial, descriptor,
        ⟨fun j no => (Nat.not_lt_zero j.val no).elim, fun j _ no _ => (Nat.not_lt_zero j.val no).elim⟩,
        fun _ _ => rfl⟩
    | succ k ih =>
      intro within
      obtain ⟨u, work, bound, path, C, D, done, keep⟩ := ih (by omega)
      let i : Fin blocks := ⟨k, within⟩
      have live (j : Nat) (below : j < B.directory) : u.data[j]? = s.data[j]? := by
        apply keep
        exact ⟨Or.inl below, Or.inl (by omega), by omega, by omega⟩
      have packed : Records B.records F u.data := by
        refine ⟨records.valid, ?_, ?_, ?_, ?_⟩
        · rw [u.data_size, ← s.data_size]
          exact records.fit
        · intro j fit
          rw [live _ (by omega)]
          exact records.parent j fit
        · intro j fit
          rw [live _ (by omega)]
          exact records.depth j fit
        · intro j fit
          rw [live _ (by omega)]
          exact records.jump j fit
      have tour : TourCells B vertices u.data := by
        intro j
        have fit := j.isLt
        rw [live _ (by omega)]
        exact source j
      obtain ⟨t, cost, costBound, step, next, nextD, pointer, row, untouched⟩ :=
        iteration wide input u F size nonempty positive i vertices C D tour packed
          wordWidth exponent numInserted wordBound
      have charged : work + cost ≤ (k + 1) * perRow := by
        rw [Nat.succ_mul]
        exact Nat.add_le_add bound costBound
      have iVal : i.val = k := rfl
      have cur := B.rowAt_le (show 0 ≤ k from Nat.zero_le _)
      have startRow : B.rows ≤ B.rowAt k := by
        simpa only [Banks.rowAt, Nat.zero_mul, Nat.add_zero] using cur
      have endRow := B.rowAt_before within
      have rowMono := B.rowAt_le (show k ≤ k + 1 by omega)
      simp only [iVal] at untouched
      refine ⟨t, work + cost, charged, path.append step, next, nextD, ⟨?_, ?_⟩, ?_⟩
      · intro j available
        by_cases eq : j = i
        · subst j
          exact pointer
        · have diff : j.val ≠ k := fun eqVal => eq (Fin.ext eqVal)
          have older : j.val < k := by omega
          rw [untouched _ (by omega) (by omega) (by omega) (Or.inl (by omega))]
          exact done.directory j older
      · intro j h available inside
        by_cases eq : j = i
        · subst j
          exact row h inside
        · have diff : j.val ≠ k := fun eqVal => eq (Fin.ext eqVal)
          have older : j.val < k := by omega
          have nextStart := B.rowAt_le (show j.val + 1 ≤ k by omega)
          rw [B.rowAt_succ] at nextStart
          have rowJ : B.rows ≤ B.rowAt j.val := Nat.le_add_right _ _
          have cellLt : B.rowAt j.val + h < B.rowAt k := by omega
          rw [untouched _ (by omega) (by omega) (by omega) (Or.inl (by omega))]
          exact done.rows j h older inside
      · intro j outside
        obtain ⟨outDir, outRows, c₀, c₄⟩ := outside
        have nextLe := B.rowAt_le (show k + 1 ≤ blocks by omega)
        change B.rowAt (k + 1) ≤ _ at nextLe
        rw [untouched _ c₀ c₄ (by omega) (by
          change j < B.rowAt k ∨ B.rowAt (k + 1) < j
          rcases outRows with left | right
          · exact Or.inl (by omega)
          · change B.rowAt blocks + 1 ≤ j at right
            exact Or.inr (by omega)), keep j ⟨outDir, outRows, c₀, c₄⟩]
  obtain ⟨u, work, bound, path, C, D, done, frame⟩ := scan blocks (Nat.le_refl _)
  obtain ⟨w, refresh, guardAt, dw⟩ := guard wide input C D
  have terminal : B.visits + length ≤ B.visitAt blocks := by unfold Banks.visitAt; omega
  obtain ⟨t, stop, tpc, regs, data⟩ := step_branchLt_false (input := input) (code := code)
    (s := w) (x := 0) (y := 2) (yesPC := 5) (noPC := 68)
    (by rw [guardAt.pc]; exact (fetchHead wide 4 (by decide)).trans rfl)
    (by rw [guardAt.visit, guardAt.endVisit]; exact terminal) (by rw [table_size]; decide)
  have halt : step code input t = some (.halted t) :=
    step_halt_at (by rw [tpc]; exact (fetchTail wide 2).trans rfl)
  have ran := ((path.append refresh).append (.cons stop (.zero t))).halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  exact ⟨t, states, work + 4 + 1 + 1, by dsimp only [perRow] at bound; omega, ran, trace, trace.peak_eq,
    by rw [data, dw]; exact done, (congrArg Fin.val (regs 4)).trans guardAt.control,
    fun j outside => by rw [data, dw, frame j outside]⟩

/-- The canonical rows, their dispatch and final guard have a single
    logarithm in the construction work. -/
theorem table_work_bound (n exponent : Nat) :
    blockCount n (blockWidth n) *
        (OracleContract.L n * (60 * exponent + 18) + 28) + 6 ≤
      (9 * (n + 1)) * (60 * exponent + 46) + 6 := by
  exact Nat.add_le_add_right (SampledJumpRow.rows_work_bound n exponent 21) 6

private def setupCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 9 ⟨1, wide⟩, .mov 8 4, .storeData 8 0, .add 8 8 9, .storeData 8 1,
    .add 8 8 9, .storeData 8 2, .add 8 8 9, .storeData 8 3, .add 8 8 9, .storeData 8 5, .halt]

private def setupPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (setupCode (hi := hi) (hw := hw) wide) 11 rfl rfl rfl

private theorem setupField (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    {pc address value : Nat} {src : Fin 15} (noScratch : src ≠ 8) (here : s.pc = pc)
    (addIns : (setupCode (hi := hi) (hw := hw) wide)[pc]? = some (.add 8 8 9))
    (storeIns : (setupCode (hi := hi) (hw := hw) wide)[pc + 1]? = some (.storeData 8 src))
    (next : pc + 2 < 12) (pointer : (reg s 8).val = address) (one : (reg s 9).val = 1)
    (cell : (reg s src).val = value) (fit : address + 1 < workCap) :
    ∃ t, Steps (setupCode (hi := hi) (hw := hw) wide) input 2 s t ∧
      t.pc = pc + 2 ∧ (reg t 8).val = address + 1 ∧
      (t.data[address + 1]?).map Fin.val = some value ∧
      (∀ j, j ≠ address + 1 → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, r ≠ 8 → reg t r = reg s r) := by
  let code := setupCode (hi := hi) (hw := hw) wide
  obtain ⟨a, add, apc, result, ka, da⟩ := step_add15_at (input := input) (code := code)
    (here.symm ▸ addIns) (by rw [here]; change pc + 1 < 12; omega)
  have atStore : a.pc = pc + 1 := apc.trans (congrArg (· + 1) here)
  have noWrap : (reg s 8).val + (reg s 9).val < 2 ^ bits := by rw [pointer, one]; omega
  have atAddress : (reg a 8).val = address + 1 := by rw [result, WordOps.add_no_wrap _ _ noWrap, pointer, one]
  obtain ⟨t, write, tpc, wrote, frame, kt⟩ := step_storeData_val (input := input)
    (code := code) (s := a) (addrReg := 8) (src := src)
    (atStore.symm ▸ storeIns) (by rw [atStore]; exact next) (by rwa [atAddress])
  exact ⟨t, .cons add (.cons write (.zero t)), by rw [tpc, atStore],
    by rw [kt 8, atAddress], by rw [← atAddress, wrote, ka src noScratch, cell],
    fun j other => by rw [frame j (by rwa [atAddress]), da],
    fun r ne => (kt r).trans (ka r ne)⟩

private theorem run_setup (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (visit : (reg s 0).val = B.visits) (visitEnd : (reg s 1).val = B.visits + length)
    (widthReg : (reg s 2).val = width) (slotReg : (reg s 3).val = slots)
    (ctl : (reg s 4).val = B.control) (dir : (reg s 5).val = B.directory) :
    ∃ t, run (setupPhase (hi := hi) (hw := hw) wide).code input 12 (Phase.initial s) = some ⟨t, 12⟩ ∧
      Descriptor B 0 t.data ∧
      (∀ j, j < B.control ∨ B.control + 5 ≤ j → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, r ≠ 8 → r ≠ 9 → reg t r = reg s r) := by
  let code := setupCode (hi := hi) (hw := hw) wide
  have room := B.controlFits
  obtain ⟨a, one, apc, stamp, ka, da⟩ := step_imm_at (input := input)
    (code := code) (s := Phase.initial s) (d := 9) (w := ⟨1, wide⟩) rfl (by change 1 < 12; decide)
  change a.pc = 1 at apc
  change ∀ (r : Fin 15), r ≠ 9 → reg a r = reg s r at ka
  obtain ⟨b, load, bpc, got, kb, db⟩ := step_mov_at (input := input)
    (code := code) (s := a) (d := 8) (src := 4)
    (by rw [apc]; rfl) (by rw [apc]; change 2 < 12; decide)
  have atB : (reg b 8).val = B.control := by rw [got, ka 4 (by decide), ctl]
  obtain ⟨c, seed, cpc, written, fc, kc⟩ := step_storeData_val (input := input)
    (code := code) (s := b) (addrReg := 8) (src := 0)
    (by rw [bpc, apc]; rfl) (by rw [bpc, apc]; change 3 < 12; decide) (by rw [atB]; omega)
  have cPC : c.pc = 3 := by rw [cpc, bpc, apc]
  have cAddr : (reg c 8).val = B.control := by rw [kc 8, atB]
  have cOne : (reg c 9).val = 1 := by rw [kc 9, kb 9 (by decide), stamp]
  have cKeep (r : Fin 15) (n₈ : r ≠ 8) (n₉ : r ≠ 9) : reg c r = reg s r :=
    (kc r).trans ((kb r n₈).trans (ka r n₉))
  obtain ⟨d, first, dpc, dAddr, finish, fd, kd⟩ := setupField wide input
    (src := 1) (by decide) cPC rfl rfl (by change 5 < 12; decide) cAddr cOne
    (by rw [cKeep 1 (by decide) (by decide), visitEnd]) (by omega)
  obtain ⟨e, second, epc, eAddr, stride, fe, ke⟩ := setupField wide input
    (pc := 5) (src := 2) (by decide) dpc rfl rfl (by decide) dAddr
    (by rw [kd 9 (by decide), cOne])
    (by rw [kd 2 (by decide), cKeep 2 (by decide) (by decide), widthReg]) (by omega)
  obtain ⟨f, third, fpc, fAddr, count, ff, kf⟩ := setupField wide input
    (pc := 7) (src := 3) (by decide) epc rfl rfl (by decide) eAddr
    (by rw [ke 9 (by decide), kd 9 (by decide), cOne])
    (by rw [ke 3 (by decide), kd 3 (by decide), cKeep 3 (by decide) (by decide), slotReg]) (by omega)
  obtain ⟨t, fourth, tpc, _, pointer, ft, kt⟩ := setupField wide input
    (pc := 9) (src := 5) (by decide) fpc rfl rfl (by decide) fAddr
    (by rw [kf 9 (by decide), ke 9 (by decide), kd 9 (by decide), cOne])
    (by rw [kf 5 (by decide), ke 5 (by decide), kd 5 (by decide),
      cKeep 5 (by decide) (by decide), dir]) (by omega)
  have path : Steps code input 11 (Phase.initial s) t :=
    .cons one (.cons load (.cons seed (((first.append second).append third).append fourth)))
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  refine ⟨t, path.halts halt, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [ft _ (by omega), ff _ (by omega), fe _ (by omega), fd _ (by omega),
      ← atB, written, kb 0 (by decide), ka 0 (by decide), visit]
    simp only [Banks.visitAt, Nat.zero_mul, Nat.add_zero]
  · rw [ft _ (by omega), ff _ (by omega), fe _ (by omega)]
    exact finish
  · rw [ft _ (by omega), ff _ (by omega)]
    exact stride
  · rw [ft _ (by omega)]
    exact count
  · exact pointer
  · intro j outside
    rw [ft _ (by omega), ff _ (by omega), fe _ (by omega), fd _ (by omega),
      fc _ (by rw [atB]; omega), db, da]
    rfl
  · intro r n₈ n₉
    exact (kt r n₈).trans ((kf r n₈).trans ((ke r n₈).trans ((kd r n₈).trans (cKeep r n₈ n₉))))

/-- Set up the descriptor and sweep the table on one fixed trace. -/
def buildPhase (wide : 1 < 2 ^ bits) : Phase M :=
  (setupPhase (hi := hi) (hw := hw) wide).link (tablePhase wide)

theorem run_buildPhase (wide : 1 < 2 ^ bits) (input : Input M) (s : State M) (F : JumpForest)
    (size : F.size = nodes) (nonempty : 0 < length) (positive : 0 < width)
    (vertices : Fin length → Fin nodes) (base : (reg s tinBase).val = B.records)
    (depth : (reg s toutBase).val = B.records + 1) (jump : (reg s offsetBase).val = B.records + 2)
    (zero : (reg s registers.zero).val = 0) (ctl : (reg s 4).val = B.control)
    (output : (reg s 6).val = B.rows) (visit : (reg s 0).val = B.visits)
    (visitEnd : (reg s 1).val = B.visits + length) (widthReg : (reg s 2).val = width)
    (slotReg : (reg s 3).val = slots) (dir : (reg s 5).val = B.directory)
    (source : TourCells B vertices s.data) (records : Records B.records F s.data)
    (wordWidth : slots ≤ bits) (exponent : Nat) (numInserted : F.numInserted ≤ nodes)
    (wordBound : nodes + 2 ≤ 2 ^ exponent) :
    ∃ t states work, work ≤ blocks * (slots * (60 * exponent + 18) + 28) + 18 ∧
      run (buildPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (buildPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ Completed B nonempty positive F vertices blocks t.data ∧
      (reg t 4).val = B.control ∧
      (∀ j, Outside B j → (j < B.control ∨ B.control + 5 ≤ j) → t.data[j]? = s.data[j]?) := by
  have recordsBefore : B.records + 3 * F.size ≤ B.directory := calc
    _ = B.records + 3 * nodes := congrArg (fun n => B.records + 3 * n) size
    _ ≤ _ := B.recordsBefore
  have visitsBefore := B.visitsBefore
  have fullVisits := block_end_ge nonempty positive
  have dirBefore := B.directoryBefore
  have rowsBefore := B.rowsBefore
  obtain ⟨u, setup, descriptor, frame, keep⟩ :=
    run_setup wide input s visit visitEnd widthReg slotReg ctl dir
  have tour : TourCells B vertices u.data := by
    intro j
    have fit := j.isLt
    rw [frame _ (Or.inl (by omega))]
    exact source j
  have packed : Records B.records F u.data := by
    refine ⟨records.valid, ?_, ?_, ?_, ?_⟩
    · rw [u.data_size, ← s.data_size]
      exact records.fit
    · intro j fit
      rw [frame _ (Or.inl (by omega))]
      exact records.parent j fit
    · intro j fit
      rw [frame _ (Or.inl (by omega))]
      exact records.depth j fit
    · intro j fit
      rw [frame _ (Or.inl (by omega))]
      exact records.jump j fit
  obtain ⟨v, _, work, amount, ran, _, _, completed, control, untouched⟩ :=
    run_tablePhase wide input u F size nonempty positive vertices
      (by rw [keep _ (by decide) (by decide), base]) (by rw [keep _ (by decide) (by decide), depth])
      (by rw [keep _ (by decide) (by decide), jump]) (by rw [keep _ (by decide) (by decide), zero])
      (by rw [keep 4 (by decide) (by decide), ctl]) (by rw [keep 6 (by decide) (by decide), output])
      descriptor tour packed wordWidth exponent numInserted wordBound
  let table := tablePhase (hi := hi) (hw := hw) wide
  obtain ⟨t, states, regs, data, exec, trace, peak⟩ :=
    run_linked_pair (setupPhase (hi := hi) (hw := hw) wide) table.code
      (Nat.zero_lt_of_lt table.haltFits) setup ran
  exact ⟨t, states, 12 + work, by omega, exec, trace, peak,
    by rw [data]; exact completed,
    (congrArg Fin.val (MicroTableBuild.linked_register_eq regs 4)).trans control,
    fun j out outCtl => by rw [data, untouched j out, frame j outCtl]⟩

/-- The directory and row contract exposed from the retained input.
    The temporary return slot and mutable descriptor are unnecessary. -/
structure Payload {arenaCap : Nat} (B : Banks length width slots nodes arenaCap)
    (nonempty : 0 < length) (positive : 0 < width) (F : JumpForest)
    (vertices : Fin length → Fin nodes) (input : Input M) : Prop where
  directory : ∀ j : Fin blocks, (input.words[B.directory + j.val]?).map Fin.val = some (B.rowAt j.val)
  rows : ∀ (j : Fin blocks) (k : Nat), k < slots →
    let sample := vertices ⟨B.samplePos j.val, block_start_lt nonempty positive j⟩
    (input.words[B.rowAt j.val + k]?).map Fin.val = some (SampledJumpRow.cell F sample.val k)

theorem Completed.copy_payload {sourceCap : Nat} {T : Banks length width slots nodes sourceCap}
    {nonempty : 0 < length} {positive : 0 < width} {F : JumpForest}
    {vertices : Fin length → Fin nodes} {data : Array (Word bits)}
    (done : Completed T nonempty positive F vertices blocks data)
    (input : Input M) (copy : ∀ a < T.rowAt blocks, input.words[a]? = data[a]?) :
    Payload T nonempty positive F vertices input := by
  have dir := T.directoryBefore
  have start : T.rows ≤ T.rowAt blocks := Nat.le_add_right _ _
  constructor
  · intro j
    have fit := j.isLt
    rw [copy _ (show T.directory + j.val < T.rowAt blocks by omega)]
    exact done.directory j fit
  · intro j k available
    have limit := T.rowAt_le (show j.val + 1 ≤ blocks by have := j.isLt; omega)
    rw [T.rowAt_succ] at limit
    rw [copy _ (show T.rowAt j.val + k < T.rowAt blocks by omega)]
    exact done.rows j k j.isLt available

theorem Completed.prefix_payload {sourceCap : Nat} {T : Banks length width slots nodes sourceCap}
    {nonempty : 0 < length} {positive : 0 < width} {F : JumpForest}
    {vertices : Fin length → Fin nodes} {data : Array (Word bits)}
    (done : Completed T nonempty positive F vertices blocks data)
    (fits : inputCap ≤ data.size) (retains : T.rowAt blocks ≤ inputCap) :
    Payload T nonempty positive F vertices (RamStaticEulerSeal.prefixInput (hi := hi) (hw := hw) data fits) :=
  done.copy_payload _ fun _ below =>
    RamStaticEulerSeal.prefix_read data fits (Nat.lt_of_lt_of_le below retains)

theorem samplePos_eq_partition (T : Banks length width slots nodes workCap)
    (positive : 0 < width) (nonempty : 0 < length) (i : Fin blocks) :
    T.samplePos i.val = ((uniformPartition length width positive nonempty).firstPosition i).val := by
  simp only [Banks.samplePos, BlockPartition.firstPosition, uniformPartition, Array.getElem_ofFn]

/-- The directory costs one word per sampled row, in addition to the
    sampled jump cells. -/
theorem table_words_bound (n : Nat) :
    blockCount n (blockWidth n) + blockCount n (blockWidth n) * OracleContract.L n ≤
      18 * (n + 1) := by
  have cells := boundaryJumpCells_le n
  have samples := Nat.le_trans
    (Nat.le_mul_of_pos_right (blockCount n (blockWidth n)) (OracleContract.one_le_L n)) cells
  omega

theorem build_work_bound (n exponent : Nat) :
    blockCount n (blockWidth n) *
        (OracleContract.L n * (60 * exponent + 18) + 28) + 18 ≤
      (9 * (n + 1)) * (60 * exponent + 46) + 18 := by
  have cost := table_work_bound n exponent
  omega

end PaperB.StaticLookup.SampledJumpTable
