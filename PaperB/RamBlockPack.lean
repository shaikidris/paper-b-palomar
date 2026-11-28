module

public import PaperB.RamBlockScan
public import PaperB.RamForestPhaseLink

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamBlockPack

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open WordOps (add_no_wrap)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The scanner returns the shape, minimum position and minimum depth in
registers 5–7. Here registers 10–12 address the descriptor and the two
minimum columns. The owner column follows the Euler-depth column and
stores the descriptor address for each position. -/
def packCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.mov 4 10, .imm 9 ⟨1, wide⟩,
    .storeData 10 1, .add 10 10 9, .storeData 10 2, .add 10 10 9,
    .storeData 10 5, .add 10 10 9, .storeData 10 12, .add 10 10 9,
    .storeData 11 7, .add 11 11 9, .storeData 12 6, .add 12 12 9,
    .add 8 0 13, .add 8 8 1, .mov 3 1,
    .storeData 8 4, .branchLt 3 2 19 22, .add 8 8 9, .add 3 3 9,
    .goto 17, .add 1 2 9, .halt]

def packPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (packCode (hi := hi) (hw := hw) wide) 23 rfl rfl rfl

/-- An individual column write advances its pointer, including on the
last cell of a bank. All registers except the pointer are preserved. -/
private theorem write_next (wide : 1 < 2 ^ bits) (input : Input M)
    {s : State M} {pc addr value : Nat} {pointer src : Fin 15}
    (loc : s.pc = pc)
    (write : (packCode (hi := hi) (hw := hw) wide)[pc]? = some (.storeData pointer src))
    (advance : (packCode (hi := hi) (hw := hw) wide)[pc + 1]? = some (.add pointer pointer 9))
    (after : pc + 2 < 24) (address : (reg s pointer).val = addr)
    (source : (reg s src).val = value) (one : (reg s 9).val = 1)
    (safe : addr < workCap) (pointerFit : addr + 1 < 2 ^ bits) :
    ∃ t, Steps (packCode (hi := hi) (hw := hw) wide) input 2 s t ∧ t.pc = pc + 2 ∧
      (reg t pointer).val = addr + 1 ∧ (t.data[addr]?).map Fin.val = some value ∧
      (∀ a, a ≠ addr → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, r ≠ pointer → reg t r = reg s r) := by
  let code := packCode (hi := hi) (hw := hw) wide
  have size : code.size = 24 := rfl
  have physical : (reg s pointer).val < workCap := by rwa [address]
  obtain ⟨u, store, upc, data, kept⟩ := step_storeData_at (input := input) (code := code)
    (s := s) (addr := pointer) (src := src) (loc.symm ▸ write)
    (by rw [loc, size]; omega) physical
  have upc' : u.pc = pc + 1 := by rw [upc, loc]
  obtain ⟨t, add, tpc, ptr, keep, frame⟩ := step_add15_at (input := input) (code := code)
    (s := u) (d := pointer) (lhs := pointer) (rhs := 9) (upc'.symm ▸ advance)
    (by rw [upc', size]; exact after)
  have nowrap : (reg u pointer).val + (reg u 9).val < 2 ^ bits := by
    rw [kept pointer, address, kept 9, one]
    exact pointerFit
  have atStore : (reg s pointer).val < s.data.size := by
    rw [s.data_size]
    exact physical
  refine ⟨t, .cons store (.cons add (.zero t)), by rw [tpc, upc'], ?_, ?_, ?_, ?_⟩
  · rw [ptr, add_no_wrap _ _ nowrap, kept pointer, kept 9, address, one]
  · rw [frame, ← address, data, Array.getElem?_set_self atStore]
    exact congrArg some source
  · intro a other
    rw [frame, data, Array.getElem?_set_ne atStore (by rwa [address, ne_comm])]
  · intro r other
    exact (keep r other).trans (kept r)

private structure OwnerCursor (base j last descriptor : Nat) (s : State M) : Prop where
  pc : s.pc = 17
  lastPosition : (reg s 2).val = last
  index : (reg s 3).val = j
  header : (reg s 4).val = descriptor
  address : (reg s 8).val = base + j
  one : (reg s 9).val = 1

private theorem store_owner (wide : 1 < 2 ^ bits) (input : Input M)
    {base j last descriptor : Nat} {s : State M}
    (C : OwnerCursor base j last descriptor s) (safe : base + j < workCap) :
    ∃ t, step (packCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧ t.pc = 18 ∧
      (t.data[base + j]?).map Fin.val = some descriptor ∧
      (∀ a, a ≠ base + j → t.data[a]? = s.data[a]?) ∧ (∀ r, reg t r = reg s r) := by
  let code := packCode (hi := hi) (hw := hw) wide
  have size : code.size = 24 := rfl
  have physical : (reg s 8).val < workCap := by rwa [C.address]
  obtain ⟨t, store, loc, data, kept⟩ := step_storeData_at (input := input) (code := code)
    (s := s) (addr := 8) (src := 4) (by rw [C.pc]; rfl) (by rw [C.pc, size]; decide) physical
  have atStore : (reg s 8).val < s.data.size := by rw [s.data_size]; exact physical
  refine ⟨t, store, by rw [loc, C.pc], ?_, ?_, kept⟩
  · rw [← C.address, data, Array.getElem?_set_self atStore]
    exact congrArg some C.header
  · intro a other
    rw [data, Array.getElem?_set_ne atStore (by rwa [C.address, ne_comm])]

private theorem next_owner (wide : 1 < 2 ^ bits) (input : Input M)
    {base j last descriptor : Nat} {s : State M}
    (C : OwnerCursor base j last descriptor s) (more : j < last)
    (safe : base + last < workCap) :
    ∃ t, Steps (packCode (hi := hi) (hw := hw) wide) input 5 s t ∧
      OwnerCursor base (j + 1) last descriptor t ∧
      (t.data[base + j]?).map Fin.val = some descriptor ∧
      (∀ a, a ≠ base + j → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, r ≠ 3 → r ≠ 8 → reg t r = reg s r) := by
  let code := packCode (hi := hi) (hw := hw) wide
  have size : code.size = 24 := rfl
  obtain ⟨a, store, apc, owner, stored, keepA⟩ := store_owner wide input C (by omega)
  obtain ⟨b, branch, bpc, keepB, frameB⟩ := step_branchLt_true (input := input) (code := code)
    (s := a) (x := 3) (y := 2) (yesPC := 19) (noPC := 22) (by rw [apc]; rfl)
    (by rw [keepA 3, keepA 2, C.index, C.lastPosition]; exact more) (by rw [size]; decide)
  obtain ⟨c, nextAddr, cpc, ptr, keepC, frameC⟩ :=
    step_add15_at (input := input) (code := code) (s := b) (d := 8) (lhs := 8) (rhs := 9)
      (by rw [bpc]; rfl) (by rw [bpc, size]; decide)
  have ptrVal : (reg c 8).val = base + (j + 1) := by
    have cap : (reg b 8).val + (reg b 9).val < 2 ^ bits := by
      rw [keepB 8, keepB 9, keepA 8, keepA 9, C.address, C.one]
      omega
    rw [ptr, add_no_wrap _ _ cap, keepB 8, keepB 9, keepA 8, keepA 9, C.address, C.one]
    omega
  obtain ⟨d, nextIndex, dpc, idx, keepD, frameD⟩ :=
    step_add15_at (input := input) (code := code) (s := c) (d := 3) (lhs := 3) (rhs := 9)
      (by rw [cpc, bpc]; rfl) (by rw [cpc, bpc, size]; decide)
  have idxVal : (reg d 3).val = j + 1 := by
    have cap : (reg c 3).val + (reg c 9).val < 2 ^ bits := by
      rw [keepC 3 (by decide), keepC 9 (by decide), keepB 3, keepB 9, keepA 3, keepA 9, C.index, C.one]
      omega
    rw [idx, add_no_wrap _ _ cap, keepC 3 (by decide), keepC 9 (by decide), keepB 3,
      keepB 9, keepA 3, keepA 9, C.index, C.one]
  let t : State M := {d with pc := 17}
  have again : step code input d = some (.next t) :=
    step_goto_at (by rw [dpc, cpc, bpc]; rfl) (by rw [size]; decide)
  have data : t.data = a.data := frameD.trans (frameC.trans frameB)
  have kept : ∀ r : Fin 15, r ≠ 3 → r ≠ 8 → reg t r = reg s r := by
    intro r h3 h8
    exact (keepD r h3).trans ((keepC r h8).trans ((keepB r).trans (keepA r)))
  refine ⟨t, .cons store (.cons branch (.cons nextAddr (.cons nextIndex (.cons again (.zero t))))),
    ⟨rfl, ?_, idxVal, ?_, ?_, ?_⟩, ?_, ?_, kept⟩
  · rw [kept 2 (by decide) (by decide), C.lastPosition]
  · rw [kept 4 (by decide) (by decide), C.header]
  · change (reg d 8).val = _
    rw [keepD 8 (by decide), ptrVal]
  · rw [kept 9 (by decide) (by decide), C.one]
  · rw [data]
    exact owner
  · intro a other
    rw [data]
    exact stored a other

/-- Fill precisely the owner addresses of the current block. All header
and minimum words survive the owner sweep when they lie outside it. -/
private theorem owner_sweep (wide : 1 < 2 ^ bits) (input : Input M)
    {base descriptor : Nat} (j count : Nat) (s : State M)
    (C : OwnerCursor base j (j + count) descriptor s) (safe : base + (j + count) < workCap) :
    ∃ t work, work ≤ 5 * count + 2 ∧ Steps (packCode (hi := hi) (hw := hw) wide) input work s t ∧
      t.pc = 22 ∧ (∀ i, j ≤ i → i ≤ j + count → (t.data[base + i]?).map Fin.val = some descriptor) ∧
      (∀ a, a < base + j ∨ base + (j + count) < a → t.data[a]? = s.data[a]?) ∧
      (∀ r : Fin 15, r ≠ 3 → r ≠ 8 → reg t r = reg s r) := by
  let code := packCode (hi := hi) (hw := hw) wide
  induction count generalizing j s with
  | zero =>
    obtain ⟨a, write, apc, owner, stored, keepA⟩ := store_owner wide input C (by omega)
    obtain ⟨t, branch, tpc, keepT, data⟩ := step_branchLt_false (input := input) (code := code)
      (s := a) (x := 3) (y := 2) (yesPC := 19) (noPC := 22) (by rw [apc]; rfl)
      (by rw [keepA 3, keepA 2, C.index, C.lastPosition]; exact Nat.le_refl _)
      (by change 22 < 24; decide)
    refine ⟨t, 2, Nat.le_refl _, .cons write (.cons branch (.zero t)), tpc, ?_, ?_, ?_⟩
    · intro i lower upper
      have same : i = j := by omega
      rw [data, same]
      exact owner
    · intro addr outside
      rw [data]
      exact stored addr (by omega)
    · intro r _ _
      exact (keepT r).trans (keepA r)
  | succ count ih =>
    obtain ⟨a, one, next, owned, written, keepA⟩ :=
      next_owner wide input C (by omega) safe
    have lastEq : j + (count + 1) = j + 1 + count := by omega
    rw [lastEq] at next safe
    obtain ⟨t, work, cost, path, tpc, owners, unchanged, keepT⟩ :=
      ih (j + 1) a next safe
    refine ⟨t, 5 + work, by omega, one.append path, tpc, ?_, ?_, ?_⟩
    · intro i lower upper
      by_cases first : i = j
      · rw [first, unchanged _ (Or.inl (by omega))]
        exact owned
      · exact owners i (by omega) (by omega)
    · intro addr outside
      rw [unchanged addr (by omega)]
      exact written addr (by omega)
    · intro r h3 h8
      exact (keepT r h3 h8).trans (keepA r h3 h8)

/-- One block's descriptor precedes the two separate macro-minimum banks.
The depth and owner columns form one contiguous bank before the descriptor. -/
structure Banks (source length descriptor depthMinimum positionMinimum capacity : Nat) : Prop where
  ownerBefore : source + 2 * length ≤ descriptor
  descriptorBefore : descriptor + 4 ≤ depthMinimum
  depthBefore : depthMinimum < positionMinimum
  positionFits : positionMinimum < capacity

private def headerWrites (descriptor depthMinimum positionMinimum lo last shape minPos minDepth : Nat) :
    List (Nat × Nat) :=
  [(descriptor, lo), (descriptor + 1, last), (descriptor + 2, shape),
    (descriptor + 3, positionMinimum), (depthMinimum, minDepth), (positionMinimum, minPos)]

/-- The exact readback and memory frame of a sequence of disjoint column writes. -/
private structure Writes {bits : Nat} (cells : List (Nat × Nat))
    (initial final : Array (Machine.Word bits)) : Prop where
  read : ∀ p ∈ cells, (final[p.1]?).map Fin.val = some p.2
  frame : ∀ a, a ∉ cells.map Prod.fst → final[a]? = initial[a]?

private theorem Writes.snoc {bits addr value : Nat} {cells : List (Nat × Nat)}
    {initial middle final : Array (Machine.Word bits)}
    (previous : Writes cells initial middle) (other : addr ∉ cells.map Prod.fst)
    (write : (final[addr]?).map Fin.val = some value)
    (frame : ∀ a, a ≠ addr → final[a]? = middle[a]?) :
    Writes (cells ++ [(addr, value)]) initial final := by
  refine ⟨?_, ?_⟩
  · intro p here
    rcases List.mem_append.mp here with first | last
    · have diff : p.1 ≠ addr := by
        intro same
        apply other
        rw [← same]
        exact List.mem_map_of_mem first
      rw [frame p.1 diff]
      exact previous.read p first
    · have eq : p = (addr, value) := List.mem_singleton.mp last
      rw [eq]
      exact write
  · intro a outside
    have diff : a ≠ addr := by
      intro eq
      subst a
      apply outside
      simp
    have prior : a ∉ cells.map Prod.fst := by
      intro hit
      apply outside
      rw [List.map_append]
      exact List.mem_append.mpr (Or.inl hit)
    exact (frame a diff).trans (previous.frame a prior)

private abbrev headerRegister (r : Fin 15) : Prop := r ≠ 4 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12

private theorem write_header (wide : 1 < 2 ^ bits) (input : Input M)
    {source length descriptor depthMinimum positionMinimum : Nat} (s : State M)
    (banks : Banks source length descriptor depthMinimum positionMinimum workCap)
    (wideEnd : positionMinimum + 1 < 2 ^ bits)
    (descriptorReg : (reg s 10).val = descriptor) (minDepthReg : (reg s 11).val = depthMinimum)
    (minPosReg : (reg s 12).val = positionMinimum) :
    ∃ t, Steps (packCode (hi := hi) (hw := hw) wide) input 14 (Phase.initial s) t ∧ t.pc = 14 ∧
      (reg t 4).val = descriptor ∧ (reg t 9).val = 1 ∧ (reg t 10).val = descriptor + 4 ∧
      (reg t 11).val = depthMinimum + 1 ∧ (reg t 12).val = positionMinimum + 1 ∧
      Writes (headerWrites descriptor depthMinimum positionMinimum
        (reg s 1).val (reg s 2).val (reg s 5).val (reg s 6).val (reg s 7).val) s.data t.data ∧
      (∀ r, headerRegister r → reg t r = reg s r) := by
  let code := packCode (hi := hi) (hw := hw) wide
  have size : code.size = 24 := rfl
  have descBefore := banks.descriptorBefore
  have depthBefore := banks.depthBefore
  have posFit := banks.positionFits
  obtain ⟨a, copy, apc, hdr, keepA, dataA⟩ := step_mov_at (input := input) (code := code)
    (s := Phase.initial s) (d := 4) (src := 10) rfl (by change 1 < 24; decide)
  obtain ⟨b, init, bpc, oneB, keepB, dataB⟩ := step_imm_at (input := input) (code := code)
    (s := a) (d := 9) (w := ⟨1, wide⟩) (by rw [apc]; rfl) (by rw [apc, size]; change 2 < 24; decide)
  have initKeep (r : Fin 15) (h4 : r ≠ 4) (h9 : r ≠ 9) : reg b r = reg s r :=
    (keepB r h9).trans (keepA r h4)
  obtain ⟨c, firstWrite, cpc, ptC, first, frameC, keepC⟩ :=
    write_next wide input (s := b) (pc := 2) (addr := descriptor) (pointer := 10) (src := 1)
      (by rw [bpc, apc]; rfl) rfl rfl (by decide) (by rw [initKeep 10 (by decide) (by decide), descriptorReg])
      (by rw [initKeep 1 (by decide) (by decide)]) (by rw [oneB]) (by omega) (by omega)
  have regC (r : Fin 15) (h4 : r ≠ 4) (h9 : r ≠ 9) (h10 : r ≠ 10) : reg c r = reg s r :=
    (keepC r h10).trans (initKeep r h4 h9)
  obtain ⟨d, endWrite, dpc, ptD, last, frameD, keepD⟩ :=
    write_next wide input (s := c) (pc := 4) (addr := descriptor + 1) (pointer := 10) (src := 2)
      cpc rfl rfl (by decide) ptC (by rw [regC 2 (by decide) (by decide) (by decide)])
      (by rw [keepC 9 (by decide), oneB]) (by omega) (by omega)
  obtain ⟨e, codeWrite, epc, ptE, shape, frameE, keepE⟩ :=
    write_next wide input (s := d) (pc := 6) (addr := descriptor + 2) (pointer := 10) (src := 5)
      dpc rfl rfl (by decide) ptD
      (by rw [keepD 5 (by decide), regC 5 (by decide) (by decide) (by decide)])
      (by rw [keepD 9 (by decide), keepC 9 (by decide), oneB]) (by omega) (by omega)
  obtain ⟨f, ptrWrite, fpc, ptF, position, frameF, keepF⟩ :=
    write_next wide input (s := e) (pc := 8) (addr := descriptor + 3) (pointer := 10) (src := 12)
      epc rfl rfl (by decide) ptE
      (by rw [keepE 12 (by decide), keepD 12 (by decide), regC 12 (by decide) (by decide) (by decide), minPosReg])
      (by rw [keepE 9 (by decide), keepD 9 (by decide), keepC 9 (by decide), oneB]) (by omega) (by omega)
  have regF (r : Fin 15) (h10 : r ≠ 10) : reg f r = reg b r :=
    (keepF r h10).trans ((keepE r h10).trans ((keepD r h10).trans (keepC r h10)))
  obtain ⟨g, depthWrite, gpc, ptG, depth, frameG, keepG⟩ :=
    write_next wide input (s := f) (pc := 10) (addr := depthMinimum) (pointer := 11) (src := 7)
      fpc rfl rfl (by decide)
      (by rw [regF 11 (by decide), initKeep 11 (by decide) (by decide), minDepthReg])
      (by rw [regF 7 (by decide), initKeep 7 (by decide) (by decide)])
      (by rw [regF 9 (by decide), oneB]) (by omega) (by omega)
  obtain ⟨t, posWrite, tpc, ptT, whereMin, frameT, keepT⟩ :=
    write_next wide input (s := g) (pc := 12) (addr := positionMinimum) (pointer := 12) (src := 6)
      gpc rfl rfl (by decide)
      (by rw [keepG 12 (by decide), regF 12 (by decide), initKeep 12 (by decide) (by decide), minPosReg])
      (by rw [keepG 6 (by decide), regF 6 (by decide), initKeep 6 (by decide) (by decide)])
      (by rw [keepG 9 (by decide), regF 9 (by decide), oneB]) posFit wideEnd
  have orig : Writes [] s.data b.data :=
    ⟨by simp, fun _ _ => by rw [dataB, dataA]; rfl⟩
  have effect1 := orig.snoc (by simp) first frameC
  have effect2 := effect1.snoc (by simp) last frameD
  have effect3 := effect2.snoc (by simp) shape frameE
  have effect4 := effect3.snoc (by simp) position frameF
  have effect5 := effect4.snoc (by simp; omega) depth frameG
  have effect6 := effect5.snoc (by simp; omega) whereMin frameT
  refine ⟨t, ?_, tpc, ?_, ?_, ?_, ?_, ptT, effect6, ?_⟩
  · exact (((((Steps.cons copy (Steps.cons init (.zero b))).append firstWrite).append endWrite).append
      codeWrite).append ptrWrite).append (depthWrite.append posWrite)
  · rw [keepT 4 (by decide), keepG 4 (by decide), regF 4 (by decide), keepB 4 (by decide), hdr]
    exact descriptorReg
  · rw [keepT 9 (by decide), keepG 9 (by decide), regF 9 (by decide), oneB]
  · have eq : (reg f 10).val = descriptor + 4 := ptF
    rw [keepT 10 (by decide), keepG 10 (by decide), eq]
  · rw [keepT 11 (by decide), ptG]
  · intro r ⟨h4, h9, h10, h11, h12⟩
    exact (keepT r h12).trans ((keepG r h11).trans ((regF r h10).trans (initKeep r h4 h9)))

/-- All metadata for a block in the final columns. The descriptor's fourth
word is the absolute address of its minimum-position cell. -/
structure Published {bits : Nat} (source length descriptor depthMinimum positionMinimum
    lo last shape minPos minDepth : Nat) (data : Array (Machine.Word bits)) : Prop where
  start : (data[descriptor]?).map Fin.val = some lo
  stop : (data[descriptor + 1]?).map Fin.val = some last
  code : (data[descriptor + 2]?).map Fin.val = some shape
  positionCell : (data[descriptor + 3]?).map Fin.val = some positionMinimum
  minimumDepth : (data[depthMinimum]?).map Fin.val = some minDepth
  minimumPosition : (data[positionMinimum]?).map Fin.val = some minPos
  owner : ∀ i, lo ≤ i → i ≤ last → (data[source + length + i]?).map Fin.val = some descriptor

def Outside (source length descriptor depthMinimum positionMinimum lo last addr : Nat) : Prop :=
  (addr < source + length + lo ∨ source + length + last < addr) ∧
  (addr < descriptor ∨ descriptor + 4 ≤ addr) ∧ addr ≠ depthMinimum ∧ addr ≠ positionMinimum

/-- Publish all outputs of one scanner run into their final packed banks.
The only writes are the descriptor, the two minima and this block's
owner words. -/
theorem run_packPhase (wide : 1 < 2 ^ bits) (input : Input M)
    {source length descriptor depthMinimum positionMinimum lo last : Nat} (s : State M)
    (banks : Banks source length descriptor depthMinimum positionMinimum workCap)
    (wideEnd : positionMinimum + 1 < 2 ^ bits)
    (ordered : lo ≤ last) (lastFit : last < length)
    (depths : (reg s 0).val = source) (start : (reg s 1).val = lo) (stop : (reg s 2).val = last)
    (desc : (reg s 10).val = descriptor) (md : (reg s 11).val = depthMinimum)
    (mp : (reg s 12).val = positionMinimum) (lengthReg : (reg s 13).val = length) :
    ∃ t states work, work ≤ 5 * (last - lo) + 21 ∧
      run (packPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (packPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧ t.pc = 23 ∧
      Published source length descriptor depthMinimum positionMinimum lo last
        (reg s 5).val (reg s 6).val (reg s 7).val t.data ∧
      (reg t 1).val = last + 1 ∧ (reg t 10).val = descriptor + 4 ∧
      (reg t 11).val = depthMinimum + 1 ∧ (reg t 12).val = positionMinimum + 1 ∧
      (reg t 0 = reg s 0 ∧ reg t 13 = reg s 13 ∧ reg t 14 = reg s 14) ∧
      (∀ a, Outside source length descriptor depthMinimum positionMinimum lo last a → t.data[a]? = s.data[a]?) := by
  let code := packCode (hi := hi) (hw := hw) wide
  have size : code.size = 24 := rfl
  have ownerBefore := banks.ownerBefore
  have descBefore := banks.descriptorBefore
  have depthBefore := banks.depthBefore
  have posFit := banks.positionFits
  obtain ⟨a, header, apc, descriptorA, oneA, descA, depA, posA, written, keepA⟩ :=
    write_header wide input s banks wideEnd desc md mp
  obtain ⟨b, ownerAddr, bpc, sum, keepB, dataB⟩ := step_add15_at (input := input) (code := code)
    (s := a) (d := 8) (lhs := 0) (rhs := 13) (by rw [apc]; rfl) (by rw [apc, size]; decide)
  have baseB : (reg b 8).val = source + length := by
    have fit : (reg a 0).val + (reg a 13).val < 2 ^ bits := by
      rw [keepA 0 (by decide), keepA 13 (by decide), depths, lengthReg]
      omega
    rw [sum, add_no_wrap _ _ fit, keepA 0 (by decide), keepA 13 (by decide), depths, lengthReg]
  obtain ⟨c, offset, cpc, addr, keepC, dataC⟩ := step_add15_at (input := input) (code := code)
    (s := b) (d := 8) (lhs := 8) (rhs := 1) (by rw [bpc, apc]; rfl) (by rw [bpc, apc, size]; decide)
  have addrC : (reg c 8).val = source + length + lo := by
    have fit : (reg b 8).val + (reg b 1).val < 2 ^ bits := by
      rw [baseB, keepB 1 (by decide), keepA 1 (by decide), start]
      omega
    rw [addr, add_no_wrap _ _ fit, baseB, keepB 1 (by decide), keepA 1 (by decide), start]
  obtain ⟨d, cursor, dpc, index, keepD, dataD⟩ := step_mov_at (input := input) (code := code)
    (s := c) (d := 3) (src := 1) (by rw [cpc, bpc, apc]; rfl) (by rw [cpc, bpc, apc, size]; decide)
  have regsD (r : Fin 15) (h3 : r ≠ 3) (h8 : r ≠ 8) : reg d r = reg a r :=
    (keepD r h3).trans ((keepC r h8).trans (keepB r h8))
  have head : OwnerCursor (source + length) lo last descriptor d := by
    refine ⟨by rw [dpc, cpc, bpc, apc], ?_, ?_, ?_, ?_, ?_⟩
    · rw [regsD 2 (by decide) (by decide), keepA 2 (by decide), stop]
    · rw [index, keepC 1 (by decide), keepB 1 (by decide), keepA 1 (by decide), start]
    · rw [regsD 4 (by decide) (by decide), descriptorA]
    · rw [keepD 8 (by decide), addrC]
    · rw [regsD 9 (by decide) (by decide), oneA]
  have ends : lo + (last - lo) = last := by omega
  obtain ⟨u, work, cost, fill, upc, owners, ownerFrame, keepU⟩ :=
    owner_sweep wide input lo (last - lo) d (by rw [ends]; exact head) (by omega)
  have lastU : (reg u 2).val = last := by
    rw [keepU 2 (by decide) (by decide), regsD 2 (by decide) (by decide), keepA 2 (by decide), stop]
  have oneU : (reg u 9).val = 1 := by
    rw [keepU 9 (by decide) (by decide), regsD 9 (by decide) (by decide), oneA]
  obtain ⟨t, next, tpc, nextStart, keepT, dataT⟩ := step_add15_at (input := input) (code := code)
    (s := u) (d := 1) (lhs := 2) (rhs := 9) (by rw [upc]; rfl) (by rw [upc, size]; decide)
  have finalPC : t.pc = 23 := by rw [tpc, upc]
  have advance : (reg t 1).val = last + 1 := by
    have cap : (reg u 2).val + (reg u 9).val < 2 ^ bits := by
      rw [lastU, oneU]
      omega
    rw [nextStart, add_no_wrap _ _ cap, lastU, oneU]
  have after (r : Fin 15) (h1 : r ≠ 1) (h3 : r ≠ 3) (h8 : r ≠ 8) : reg t r = reg a r :=
    (keepT r h1).trans ((keepU r h3 h8).trans (regsD r h3 h8))
  have initialization : Steps code input 17 (Phase.initial s) d :=
    header.append (.cons ownerAddr (.cons offset (.cons cursor (.zero d))))
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [finalPC]; rfl)
  have ran := ((initialization.append fill).append (.cons next (.zero t))).halts halt
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  have frameFromA (addr : Nat) (out : addr < source + length + lo ∨ source + length + last < addr) :
      t.data[addr]? = a.data[addr]? := by
    rw [dataT, ownerFrame addr (by rwa [ends]), dataD, dataC, dataB]
  rw [start, stop] at written
  have read (addr value : Nat)
      (member : (addr, value) ∈ headerWrites descriptor depthMinimum positionMinimum
        lo last (reg s 5).val (reg s 6).val (reg s 7).val) :
      (t.data[addr]?).map Fin.val = some value := by
    have lower : descriptor ≤ addr := by
      simp only [headerWrites, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h | h | h | h <;>
        have eq := congrArg Prod.fst h <;> dsimp only at eq <;> omega
    rw [frameFromA addr (Or.inr (by omega))]
    exact written.read (addr, value) member
  refine ⟨t, states, 17 + work + 1 + 1, by omega, ran, trace, trace.peak_eq, finalPC,
    ⟨read _ _ (by simp [headerWrites]), read _ _ (by simp [headerWrites]),
      read _ _ (by simp [headerWrites]), read _ _ (by simp [headerWrites]),
      read _ _ (by simp [headerWrites]), read _ _ (by simp [headerWrites]), ?_⟩,
    advance, ?_, ?_, ?_, ?_, ?_⟩
  · intro i lower upper
    rw [dataT]
    exact owners i lower (by rwa [ends])
  · rw [after 10 (by decide) (by decide) (by decide), descA]
  · rw [after 11 (by decide) (by decide) (by decide), depA]
  · rw [after 12 (by decide) (by decide) (by decide), posA]
  · exact ⟨(after 0 (by decide) (by decide) (by decide)).trans (keepA 0 (by decide)),
      (after 13 (by decide) (by decide) (by decide)).trans (keepA 13 (by decide)),
      (after 14 (by decide) (by decide) (by decide)).trans (keepA 14 (by decide))⟩
  · intro addr ⟨ownerOut, descOut, depthOut, posOut⟩
    rw [frameFromA addr ownerOut]
    apply written.frame
    simp [headerWrites]
    omega

/-- The scan and writer share one arena. The scanner's halt transfers
control to the writer while retaining the three computed words. -/
def blockPhase (wide : 1 < 2 ^ bits) : Phase M :=
  (RamBlockScan.scanPhase (hi := hi) (hw := hw) wide).link (packPhase wide)

theorem run_blockPhase (wide : 1 < 2 ^ bits) (input : Input M)
    {source length descriptor depthMinimum positionMinimum lo last b : Nat}
    (values : Fin length → Nat) (s : State M)
    (banks : Banks source length descriptor depthMinimum positionMinimum workCap)
    (wideEnd : positionMinimum + 1 < 2 ^ bits)
    (ordered : lo ≤ last) (lastFit : last < length) (small : last + 1 - lo ≤ b) (width : b ≤ bits)
    (sourceReg : (reg s 0).val = source) (start : (reg s 1).val = lo) (stop : (reg s 2).val = last)
    (desc : (reg s 10).val = descriptor) (md : (reg s 11).val = depthMinimum)
    (mp : (reg s 12).val = positionMinimum) (lengthReg : (reg s 13).val = length)
    (depths : ∀ i : Fin length, (s.data[source + i.val]?).map Fin.val = some (values i)) :
    ∃ t states work, ∃ p : Fin length, work ≤ 17 * (last - lo) + 30 ∧
      run (blockPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (blockPhase (hi := hi) (hw := hw) wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      IsMinimum values lo (last + 1) p ∧
      Published source length descriptor depthMinimum positionMinimum lo last
        (blockShape values lo (last + 1 - lo) (by omega) small).val p.val (values p) t.data ∧
      (reg t 1).val = last + 1 ∧ (reg t 10).val = descriptor + 4 ∧
      (reg t 11).val = depthMinimum + 1 ∧ (reg t 12).val = positionMinimum + 1 ∧
      (reg t 0 = reg s 0 ∧ reg t 13 = reg s 13 ∧ reg t 14 = reg s 14) ∧
      (∀ a, Outside source length descriptor depthMinimum positionMinimum lo last a → t.data[a]? = s.data[a]?) := by
  have room : source + length ≤ workCap := by
    have := banks.ownerBefore
    have := banks.descriptorBefore
    have := banks.depthBefore
    have := banks.positionFits
    omega
  obtain ⟨u, _, scanWork, scanCost, scan, _, _, _, shape, ⟨p, position, depth, best⟩,
    unchanged, keep⟩ :=
    RamBlockScan.run_scanPhase wide input values lastFit ordered small width s room sourceReg start stop depths
  obtain ⟨v, _, packWork, packCost, pack, _, _, _, output, stepLo, stepDesc, stepDepth, stepPos,
    ⟨sourceV, lengthV, widthV⟩, frame⟩ :=
    run_packPhase wide input u banks wideEnd ordered lastFit
      (by rw [keep 0 (by decide), sourceReg]) (by rw [keep 1 (by decide), start])
      (by rw [keep 2 (by decide), stop]) (by rw [keep 10 (by decide), desc])
      (by rw [keep 11 (by decide), md]) (by rw [keep 12 (by decide), mp])
      (by rw [keep 13 (by decide), lengthReg])
  let right := packPhase (hi := hi) (hw := hw) wide
  obtain ⟨t, states, regs, data, ran, trace, peak⟩ :=
    run_linked_pair (RamBlockScan.scanPhase (hi := hi) (hw := hw) wide) right.code
      (Nat.zero_lt_of_lt right.haltFits) scan pack
  rw [shape, position, depth] at output
  have read (r : Fin 15) : reg t r = reg v r := by
    change t.regs[r.val]'(by rw [t.regs_size]; exact r.isLt) =
      v.regs[r.val]'(by rw [v.regs_size]; exact r.isLt)
    simp only [regs]
  refine ⟨t, states, scanWork + packWork, p, by omega, ran, trace, peak, best,
    data.symm ▸ output, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read 1, stepLo]
  · rw [read 10, stepDesc]
  · rw [read 11, stepDepth]
  · rw [read 12, stepPos]
  · exact ⟨(read 0).trans (sourceV.trans (keep 0 (by decide))),
      (read 13).trans (lengthV.trans (keep 13 (by decide))),
      (read 14).trans (widthV.trans (keep 14 (by decide)))⟩
  · intro addr outside
    rw [data, frame addr outside, unchanged]

end PaperB.StaticLookup.RamBlockPack
