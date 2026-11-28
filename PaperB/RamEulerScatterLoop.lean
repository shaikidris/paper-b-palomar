module

public import PaperB.RamEulerScatterRow
public import PaperB.RamForestSweepBase
public import PaperB.PackedStaticLayout
public import PaperB.RamForestPhaseLink

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

/-! The Euler scatter scans four packed tree columns. The row count is
stored immediately before the first-position output bank. -/

namespace PaperB.StaticLookup.RamEulerScatter

open LabelledQuotient
open RamProgram
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (step_imm_at step_branchLt_true step_branchLt_false step_loadData_reg sub_val_exact)
open Machine (Word)
open WordOps (add_no_wrap)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def rowPrefix (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 2 0, .imm 7 ⟨1, wide⟩, .sub 8 1 7, .loadData 8 8, .branchLt 2 8 5 27,
    .add 3 11 2, .loadData 3 3, .add 4 13 2, .loadData 4 4,
    .add 5 14 2, .loadData 5 5, .add 6 12 2, .loadData 6 6]

/-- The same 11-instruction scatter body is used at each row. -/
def loopCode (wide : 1 < 2 ^ bits) : Program M :=
  rowPrefix (hi := hi) (hw := hw) wide ++
    rowCode.extract 0 11 ++ #[.goto 25, .add 2 2 7, .goto 2, .halt]

private theorem loopSize (wide : 1 < 2 ^ bits) :
    (loopCode (hi := hi) (hw := hw) wide).size = 28 := by
  simp only [loopCode, Array.size_append, Array.size_extract]
  rfl

private theorem fetchPrefix (wide : 1 < 2 ^ bits) (i : Nat) (fit : i < 13) :
    (loopCode (hi := hi) (hw := hw) wide)[i]? = (rowPrefix (hi := hi) (hw := hw) wide)[i]? := by
  unfold loopCode
  rw [Array.getElem?_append_left (show i < 24 by omega), Array.getElem?_append_left fit]

private theorem fetchSuffix (wide : 1 < 2 ^ bits) (j : Nat) :
    (loopCode (hi := hi) (hw := hw) wide)[24 + j]? =
      (#[.goto 25, .add 2 2 7, .goto 2, .halt] : Program M)[j]? := by
  unfold loopCode
  rw [Array.getElem?_append_right (show 24 ≤ 24 + j by omega)]
  rw [show 24 + j - (rowPrefix (hi := hi) (hw := hw) wide ++
    (rowCode (hi := hi) (hw := hw)).extract 0 11).size = j by
      change 24 + j - 24 = j
      omega]

/-- The scatter is relocatable and can be inserted into an existing fixed
ROM pipeline by replacing its single halt with a jump. -/
def scatterPhase (wide : 1 < 2 ^ bits) : FixedROM.Phase M :=
  FixedROM.Phase.ofLast (loopCode (hi := hi) (hw := hw) wide) 27 (loopSize wide)
    ((fetchSuffix wide 3).trans rfl) (by
      simp only [loopCode, Array.toList_append, Array.toList_extract, rowPrefix, rowCode]
      rfl)


private theorem rowCode_placement (wide : 1 < 2 ^ bits) (i : Nat) (op : Instr bits 15)
    (notHalt : i ≠ 11) (fetch : (rowCode (hi := hi) (hw := hw))[i]? = some op) :
    (loopCode (hi := hi) (hw := hw) wide)[13 + i]? = some (relocateInstr 13 op) := by
  have bound : i < 12 := (Array.getElem?_eq_some_iff.mp fetch).1
  have short : i < 11 := by omega
  have branchFree : relocateInstr 13 op = op := by
    have belongs : op ∈ (rowCode (hi := hi) (hw := hw)).toList := by
      obtain ⟨h, eq⟩ := Array.getElem?_eq_some_iff.mp fetch
      have lfit : i < (rowCode (hi := hi) (hw := hw)).toList.length := by simpa using h
      exact List.mem_of_getElem (show (rowCode (hi := hi) (hw := hw)).toList[i]'lfit = op from by
        simpa only [Array.getElem_toList] using eq)
    simp [rowCode] at belongs
    rcases belongs with h | h | h | h | h | h | h | h | h | h | h | h <;> subst op <;> rfl
  rw [branchFree]
  unfold loopCode
  rw [Array.getElem?_append_left (by
    change 13 + i < 24
    omega)]
  rw [Array.getElem?_append_right (by change 13 ≤ 13 + i; omega)]
  rw [show 13 + i - (rowPrefix (hi := hi) (hw := hw) wide).size = i by
    change 13 + i - 13 = i; omega]
  rw [Array.getElem?_extract]
  change (if i < 11 then (rowCode (hi := hi) (hw := hw))[0 + i]? else none) = _
  simpa only [short, ite_true, Nat.zero_add] using fetch

/-- Arena layout and bounds for the four read-only banks and two output banks. -/
structure Banks (bits cap N : Nat) where
  eulerBase : Nat
  firstBase : Nat
  parentBase : Nat
  depthBase : Nat
  entryBase : Nat
  stopBase : Nat
  firstPos : 0 < firstBase
  eulerFit : eulerBase + 2 * N ≤ cap
  firstFit : firstBase + N ≤ cap
  parentFit : parentBase + N ≤ cap
  depthFit : depthBase + N ≤ cap
  entryFit : entryBase + N ≤ cap
  stopFit : stopBase + N ≤ cap
  countWordFit : 2 * N < 2 ^ bits
  separate : eulerBase + 2 * N ≤ firstBase - 1 ∨ firstBase + N ≤ eulerBase
  parentSeparate : (parentBase + N ≤ eulerBase ∨ eulerBase + 2 * N ≤ parentBase) ∧
    (parentBase + N ≤ firstBase ∨ firstBase + N ≤ parentBase)
  depthSeparate : (depthBase + N ≤ eulerBase ∨ eulerBase + 2 * N ≤ depthBase) ∧
    (depthBase + N ≤ firstBase ∨ firstBase + N ≤ depthBase)
  entrySeparate : (entryBase + N ≤ eulerBase ∨ eulerBase + 2 * N ≤ entryBase) ∧
    (entryBase + N ≤ firstBase ∨ firstBase + N ≤ entryBase)
  stopSeparate : (stopBase + N ≤ eulerBase ∨ eulerBase + 2 * N ≤ stopBase) ∧
    (stopBase + N ≤ firstBase ∨ firstBase + N ≤ stopBase)

namespace Banks

variable {N : Nat}

/-- An address outside both output banks can be kept unchanged throughout the scan. -/
def outside (B : Banks bits workCap N) (addr : Nat) : Prop :=
  (addr < B.eulerBase ∨ B.eulerBase + 2 * N ≤ addr) ∧
    (addr < B.firstBase ∨ B.firstBase + N ≤ addr)

theorem source_outside (B : Banks bits workCap N) {base : Nat} (v : Fin N)
    (disjoint : (base + N ≤ B.eulerBase ∨ B.eulerBase + 2 * N ≤ base) ∧
      (base + N ≤ B.firstBase ∨ B.firstBase + N ≤ base)) :
    B.outside (base + v.val) := by
  have fit := v.isLt
  refine ⟨?_, ?_⟩
  · rcases disjoint.1 with left | right <;> omega
  · rcases disjoint.2 with left | right <;> omega

theorem count_outside (B : Banks bits workCap N) : B.outside (B.firstBase - 1) := by
  have positive := B.firstPos
  refine ⟨?_, Or.inl (by omega)⟩
  rcases B.separate with left | right <;> omega

end Banks

/-- The read-only columns already represent the tree and its preorder. -/
structure PackedTree {N : Nat} (B : Banks bits workCap N) (root : Fin N)
    (parent : Fin N → Fin N) (depth : Fin N → Nat) (data : Array (Word bits)) : Prop where
  count : (data[B.firstBase - 1]?).map Fin.val = some N
  parentRow : ∀ v : Fin N, (data[B.parentBase + v.val]?).map Fin.val = some (parent v).val
  depthRow : ∀ v : Fin N, (data[B.depthBase + v.val]?).map Fin.val = some (depth v)
  entryRow : ∀ v : Fin N,
    (data[B.entryBase + v.val]?).map Fin.val = some (entry root parent depth v)
  stopRow : ∀ v : Fin N,
    (data[B.stopBase + v.val]?).map Fin.val = some
      (entry root parent depth v + (dfsSubtree root parent depth v).length)

private theorem PackedTree.frame {N : Nat} {B : Banks bits workCap N} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} {data next : Array (Word bits)}
    (src : PackedTree B root parent depth data)
    (keeps : ∀ addr, B.outside addr → next[addr]? = data[addr]?) :
    PackedTree B root parent depth next :=
  ⟨by rw [keeps _ B.count_outside]; exact src.count,
    fun v => by rw [keeps _ (B.source_outside v B.parentSeparate)]; exact src.parentRow v,
    fun v => by rw [keeps _ (B.source_outside v B.depthSeparate)]; exact src.depthRow v,
    fun v => by rw [keeps _ (B.source_outside v B.entrySeparate)]; exact src.entryRow v,
    fun v => by rw [keeps _ (B.source_outside v B.stopSeparate)]; exact src.stopRow v⟩

/-- The fixed registers hold the bases of the two outputs and four inputs. -/
structure BanksAt {N : Nat} (B : Banks bits workCap N) (s : State M) : Prop where
  euler : (reg s 0).val = B.eulerBase
  first : (reg s 1).val = B.firstBase
  parent : (reg s 11).val = B.parentBase
  depth : (reg s 12).val = B.depthBase
  entry : (reg s 13).val = B.entryBase
  stop : (reg s 14).val = B.stopBase

private theorem BanksAt.move {N : Nat} {B : Banks bits workCap N} {s u : State M}
    (banks : BanksAt B s) (same : ∀ r, r ∈ ([0, 1, 11, 12, 13, 14] : List (Fin 15)) → reg u r = reg s r) :
    BanksAt B u :=
  ⟨by rw [same 0 (by decide), banks.euler], by rw [same 1 (by decide), banks.first],
    by rw [same 11 (by decide), banks.parent], by rw [same 12 (by decide), banks.depth],
    by rw [same 13 (by decide), banks.entry], by rw [same 14 (by decide), banks.stop]⟩

private theorem loadPair (wide : 1 < 2 ^ bits) (input : Input M) {entry value : Nat}
    {dst base : Fin 15} {s : State M}
    (fetch₀ : (loopCode (hi := hi) (hw := hw) wide)[entry]? = some (.add dst base 2))
    (fetch₁ : (loopCode (hi := hi) (hw := hw) wide)[entry + 1]? = some (.loadData dst dst))
    (pc : s.pc = entry) (next : entry + 2 < 28)
    (fit : (reg s base).val + (reg s 2).val < workCap)
    (cell : (s.data[(reg s base).val + (reg s 2).val]?).map Fin.val = some value) :
    ∃ t, Steps (loopCode (hi := hi) (hw := hw) wide) input 2 s t ∧ t.pc = entry + 2 ∧
      (reg t dst).val = value ∧ (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  have placed : Placed (loopCode (hi := hi) (hw := hw) wide) entry (indexedDataRead dst base 2) := by
    intro k op h
    have fit : k < 2 := (List.getElem?_eq_some_iff.mp h).1
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · have eq := Option.some.inj h
      rw [Nat.add_zero, fetch₀, eq]
    · have eq := Option.some.inj h
      rw [fetch₁, eq]
  obtain ⟨t, path, loc, read, keep, frame⟩ := indexedDataRead_steps (input := input) placed pc
    (by rw [loopSize]; exact next) (by exact fit)
  have word := congrArg (Option.map Fin.val) read
  rw [cell] at word
  exact ⟨t, path, loc, Option.some.inj word, keep, frame⟩

private theorem load_row {N : Nat} {B : Banks bits workCap N} {root : Fin N} {v : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    (src : PackedTree B root parent depth s.data) (bases : BanksAt B s)
    (pc : s.pc = 5) (cursor : (reg s 2).val = v.val) :
    ∃ t, Steps (loopCode (hi := hi) (hw := hw) wide) input 8 s t ∧ t.pc = 13 ∧
      (reg t 3).val = (parent v).val ∧
      (reg t 4).val = entry root parent depth v ∧
      (reg t 5).val = entry root parent depth v + (dfsSubtree root parent depth v).length ∧
      (reg t 6).val = depth v ∧
      (∀ r : Fin 15, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → reg t r = reg s r) ∧ t.data = s.data := by
  have vFit := v.isLt
  obtain ⟨a, pRead, apc, pa, keepA, dataA⟩ := loadPair wide input (entry := 5) (s := s) (dst := 3) (base := 11)
    (by rw [fetchPrefix wide 5 (by decide)]; rfl)
    (by rw [fetchPrefix wide 6 (by decide)]; rfl) pc (by decide) (by rw [bases.parent, cursor]; have := B.parentFit; omega)
    (by rw [bases.parent, cursor]; exact src.parentRow v)
  have eAddr : (reg a 13).val + (reg a 2).val = B.entryBase + v.val := by
    rw [keepA 13 (by decide), keepA 2 (by decide), bases.entry, cursor]
  obtain ⟨b, eRead, bpc, en, keepB, dataB⟩ := loadPair wide input (entry := 7) (s := a) (dst := 4) (base := 13)
    (by rw [fetchPrefix wide 7 (by decide)]; rfl)
    (by rw [fetchPrefix wide 8 (by decide)]; rfl) apc (by decide) (by rw [eAddr]; have := B.entryFit; omega)
    (by rw [eAddr, dataA]; exact src.entryRow v)
  have sAddr : (reg b 14).val + (reg b 2).val = B.stopBase + v.val := by
    rw [keepB 14 (by decide), keepB 2 (by decide), keepA 14 (by decide), keepA 2 (by decide), bases.stop, cursor]
  obtain ⟨c, sRead, cpc, st, keepC, dataC⟩ := loadPair wide input (entry := 9) (s := b) (dst := 5) (base := 14)
    (by rw [fetchPrefix wide 9 (by decide)]; rfl)
    (by rw [fetchPrefix wide 10 (by decide)]; rfl) bpc (by decide) (by rw [sAddr]; have := B.stopFit; omega)
    (by rw [sAddr, dataB, dataA]; exact src.stopRow v)
  have dAddr : (reg c 12).val + (reg c 2).val = B.depthBase + v.val := by
    rw [keepC 12 (by decide), keepC 2 (by decide), keepB 12 (by decide), keepB 2 (by decide),
      keepA 12 (by decide), keepA 2 (by decide), bases.depth, cursor]
  obtain ⟨t, dRead, tpc, dep, keepT, dataT⟩ := loadPair wide input (entry := 11) (s := c) (dst := 6) (base := 12)
    (by rw [fetchPrefix wide 11 (by decide)]; rfl)
    (by rw [fetchPrefix wide 12 (by decide)]; rfl) cpc (by decide) (by rw [dAddr]; have := B.depthFit; omega)
    (by rw [dAddr, dataC, dataB, dataA]; exact src.depthRow v)
  refine ⟨t, ((pRead.append eRead).append sRead).append dRead, tpc, ?_, ?_, ?_, dep, ?_,
    dataT.trans (dataC.trans (dataB.trans dataA))⟩
  · rw [keepT 3 (by decide), keepC 3 (by decide), keepB 3 (by decide), pa]
  · rw [keepT 4 (by decide), keepC 4 (by decide), en]
  · rw [keepT 5 (by decide), st]
  · intro r no3 no4 no5 no6
    rw [keepT r no6, keepC r no5, keepB r no4, keepA r no3]

private theorem init_loop {N : Nat} {B : Banks bits workCap N}
    (wide : 1 < 2 ^ bits) (input : Input M) (s : State M) (pc : s.pc = 0)
    (bases : BanksAt B s) :
    ∃ t, Steps (loopCode (hi := hi) (hw := hw) wide) input 2 s t ∧ t.pc = 2 ∧
      BanksAt B t ∧ (reg t 2).val = 0 ∧ (reg t 7).val = 1 ∧ t.data = s.data := by
  obtain ⟨a, stA, pcA, valA, keepA, dataA⟩ := step_imm_at (input := input)
    (code := loopCode (hi := hi) (hw := hw) wide) (s := s) (d := 2) (w := 0)
    (by rw [pc, fetchPrefix wide 0 (by decide)]; rfl)
    (by rw [pc, loopSize]; decide)
  obtain ⟨t, stT, pcT, valT, keepT, dataT⟩ := step_imm_at (input := input)
    (code := loopCode (hi := hi) (hw := hw) wide) (s := a) (d := 7) (w := ⟨1, wide⟩)
    (by rw [pcA, pc, fetchPrefix wide 1 (by decide)]; rfl)
    (by rw [pcA, pc, loopSize]; decide)
  refine ⟨t, .cons stA (.cons stT (.zero t)), by rw [pcT, pcA, pc],
    bases.move (fun r fixed => ?_), ?_, by rw [valT], dataT.trans dataA⟩
  · have keep2 : r ≠ 2 := fun eq => by subst r; simp at fixed
    have keep7 : r ≠ 7 := fun eq => by subst r; simp at fixed
    exact (keepT r keep7).trans (keepA r keep2)
  · rw [keepT 2 (by decide), valA]
    rfl

private theorem get_count {N : Nat} {B : Banks bits workCap N} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    (src : PackedTree B root parent depth s.data) (bases : BanksAt B s)
    (pc : s.pc = 2) (one : (reg s 7).val = 1) :
    ∃ t, Steps (loopCode (hi := hi) (hw := hw) wide) input 2 s t ∧ t.pc = 4 ∧
      (reg t 8).val = N ∧
      (∀ r : Fin 15, r ≠ 8 → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨a, stA, pcA, offset, keepA, dataA⟩ := step_sub_at (input := input)
    (code := loopCode (hi := hi) (hw := hw) wide) (s := s) (dst := 8) (lhs := 1) (rhs := 7)
    (by rw [pc, fetchPrefix wide 2 (by decide)]; rfl)
    (by rw [pc, loopSize]; decide)
  have addr : (reg a 8).val = B.firstBase - 1 := by
    rw [offset, sub_val_exact (by rw [one, bases.first]; exact B.firstPos), bases.first, one]
  obtain ⟨t, stT, pcT, valT, keepT, dataT⟩ := step_loadData_reg (input := input)
    (code := loopCode (hi := hi) (hw := hw) wide) (s := a) (dst := 8) (addrReg := 8)
    (by rw [pcA, pc, fetchPrefix wide 3 (by decide)]; rfl)
    (by rw [pcA, pc, loopSize]; decide)
    (by rw [addr]; have := B.firstFit; have := B.firstPos; omega)
    (by rw [addr, dataA]; exact src.count)
  exact ⟨t, .cons stA (.cons stT (.zero t)), by rw [pcT, pcA, pc], valT,
    fun r other => (keepT r other).trans (keepA r other), dataT.trans dataA⟩

private theorem stop_le_count {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) (v : Fin N) :
    entry root parent depth v + (dfsSubtree root parent depth v).length ≤ N := by
  obtain ⟨p, q, word⟩ := exists_split_dfsPreorder tree v
  have e := entry_eq_length_of_dfsPreorder_split tree word
  have size := congrArg List.length word
  rw [length_dfsPreorder tree, List.length_append, List.length_append] at size
  omega

private theorem process_row {N : Nat} {B : Banks bits workCap N} {root v : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) (wide : 1 < 2 ^ bits) (input : Input M) {s : State M}
    (src : PackedTree B root parent depth s.data) (bases : BanksAt B s)
    (pc : s.pc = 2) (one : (reg s 7).val = 1) (cursor : (reg s 2).val = v.val) :
    let ent := enterOffset root parent depth v
    let ret := returnOffset root parent depth v
    ∃ t, Steps (loopCode (hi := hi) (hw := hw) wide) input 25 s t ∧ t.pc = 2 ∧
      BanksAt B t ∧ (reg t 7).val = 1 ∧ (reg t 2).val = v.val + 1 ∧
      (t.data[B.firstBase + v.val]?).map Fin.val = some ent ∧
      (t.data[B.eulerBase + ent]?).map Fin.val = some v.val ∧
      (t.data[B.eulerBase + ret]?).map Fin.val = some (parent v).val ∧
      (∀ addr, addr ≠ B.firstBase + v.val → addr ≠ B.eulerBase + ent →
        addr ≠ B.eulerBase + ret → t.data[addr]? = s.data[addr]?) := by
  intro ent ret
  let code := loopCode (hi := hi) (hw := hw) wide
  have codeSize : code.size = 28 := loopSize wide
  obtain ⟨a, readN, apc, count, keepA, dataA⟩ := get_count wide input src bases pc one
  obtain ⟨b, more, bpc, keepB, dataB⟩ := step_branchLt_true (input := input) (code := code)
    (s := a) (x := 2) (y := 8) (yesPC := 5) (noPC := 27)
    (by rw [apc]; exact (fetchPrefix wide 4 (by decide)).trans rfl) (by rw [count, keepA 2 (by decide), cursor]; exact v.isLt)
    (by rw [codeSize]; decide)
  have bData := dataB.trans dataA
  have bBases : BanksAt B b := bases.move (fun r fixed =>
    (keepB r).trans (keepA r (fun eq => by subst r; simp at fixed)))
  have bCursor : (reg b 2).val = v.val := by rw [keepB 2, keepA 2 (by decide), cursor]
  have bOne : (reg b 7).val = 1 := by rw [keepB 7, keepA 7 (by decide), one]
  obtain ⟨loaded, loads, loc, pa, en, st, dep, keepLoaded, loadedData⟩ :=
    load_row wide input (src.frame (fun _ _ => by rw [bData])) bBases bpc bCursor
  have loadBases : BanksAt B loaded := bBases.move (fun r fixed =>
    keepLoaded r (fun eq => by subst r; simp at fixed) (fun eq => by subst r; simp at fixed)
      (fun eq => by subst r; simp at fixed) (fun eq => by subst r; simp at fixed))
  have loadCursor : (reg loaded 2).val = v.val := by
    rw [keepLoaded 2 (by decide) (by decide) (by decide) (by decide), bCursor]
  have loadOne : (reg loaded 7).val = 1 := by
    rw [keepLoaded 7 (by decide) (by decide) (by decide) (by decide), bOne]
  let worker : State M := { loaded with pc := 0 }
  have ready : PreparedRow root parent depth v worker B.eulerBase B.firstBase := by
    refine ⟨rfl, loadBases.euler, loadBases.first, loadCursor, pa, en, st, dep, loadOne, B.eulerFit,
      B.firstFit, B.separate.elim (fun le => Or.inl (by omega)) Or.inr, ?_⟩
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (stop_le_count tree v)) B.countWordFit
  obtain ⟨u, sweep, upc, firstU, entU, retU, frameU, keepU⟩ := writeEulerRow tree input ready
  have halt : step (rowCode (hi := hi) (hw := hw)) input u = some (.halted u) := step_halt_at (by rw [upc]; rfl)
  have linked : Steps code input 12 (relocateStatePC 13 worker) { u with pc := 25 } :=
    linked_return_of_trace (base := 13) (ret := 25)
      (fun i op other fetch => rowCode_placement wide i op (by simpa only [upc] using other) fetch)
      (by rw [upc]; exact (fetchSuffix wide 0).trans rfl) (by rw [codeSize]; decide) sweep halt
  have begin : relocateStatePC 13 worker = loaded := by
    change { loaded with pc := 13 } = loaded
    rw [← loc]
  rw [begin] at linked
  let bumpedFrom : State M := { u with pc := 25 }
  obtain ⟨d, bump, pcD, nextCursor, keepD, dataD⟩ := step_add_at (input := input)
    (code := code) (s := bumpedFrom) (dst := 2) (lhs := 2) (rhs := 7)
    ((fetchSuffix wide 1).trans rfl) (by rw [codeSize]; exact (by decide : 26 < 28))
  have eqD : d.pc = 26 := pcD
  let t : State M := { d with pc := 2 }
  have loop : step code input d = some (.next t) := step_goto_at (by rw [eqD]; exact (fetchSuffix wide 2).trans rfl)
    (by rw [codeSize]; decide)
  have beforeCursor : (reg bumpedFrom 2).val = v.val := by
    change (reg u 2).val = _
    rw [keepU 2 (by decide) (by decide) (by decide)]
    exact loadCursor
  have beforeOne : (reg bumpedFrom 7).val = 1 := by
    change (reg u 7).val = _
    rw [keepU 7 (by decide) (by decide) (by decide)]
    exact loadOne
  have countFits : (reg bumpedFrom 2).val + (reg bumpedFrom 7).val < 2 ^ bits := by
    rw [beforeCursor, beforeOne]
    have := v.isLt
    have := B.countWordFit
    omega
  have tCursor : (reg t 2).val = v.val + 1 := by
    change (reg d 2).val = _
    rw [nextCursor, add_no_wrap _ _ countFits, beforeCursor, beforeOne]
  have tBases : BanksAt B t := loadBases.move (fun r fixed => by
    have no2 : r ≠ 2 := fun eq => by subst r; simp at fixed
    have no8 : r ≠ 8 := fun eq => by subst r; simp at fixed
    have no9 : r ≠ 9 := fun eq => by subst r; simp at fixed
    have no10 : r ≠ 10 := fun eq => by subst r; simp at fixed
    change reg d r = reg loaded r
    rw [keepD r no2]
    exact keepU r no8 no9 no10)
  have tOne : (reg t 7).val = 1 := by
    change (reg d 7).val = _
    rw [keepD 7 (by decide : (7 : Fin 15) ≠ 2)]
    exact beforeOne
  have tData : t.data = u.data := dataD
  refine ⟨t, ((((readN.append (.cons more (.zero b))).append loads).append linked).append
    (.cons bump (.cons loop (.zero t)))), rfl, tBases, tOne, tCursor, ?_, ?_, ?_, ?_⟩
  · rw [tData]; exact firstU
  · rw [tData]; exact entU
  · rw [tData]; exact retU
  · intro addr h1 h2 h3
    rw [tData, frameU addr h1 h2 h3]
    change loaded.data[addr]? = _
    rw [loadedData, bData]

open ForestLayout (Command)

private theorem offset_fits {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) (c : Command N) :
    eventOffset root parent depth c < 2 * N := by
  have length : (treeEvents root parent depth root).length = 2 * N :=
    (treeEvents_exact tree root).1.trans (congrArg (2 * ·) (length_dfsPreorder tree))
  obtain ⟨fit, _⟩ := eventOffset_readback tree c
  rwa [length] at fit

private theorem Banks.first_ne_euler {N : Nat} (B : Banks bits workCap N) (v : Fin N)
    {j : Nat} (fit : j < 2 * N) : B.firstBase + v.val ≠ B.eulerBase + j := by
  have before := v.isLt
  rcases B.separate with left | right <;> omega

/-- The first positions and both Euler commands for all processed vertices. -/
private structure Written {N : Nat} (B : Banks bits workCap N) (root : Fin N)
    (parent : Fin N → Fin N) (depth : Fin N → Nat) (data : Array (Word bits))
    (cursor : Nat) : Prop where
  first : ∀ u : Fin N, u.val < cursor →
    (data[B.firstBase + u.val]?).map Fin.val = some (enterOffset root parent depth u)
  visit : ∀ c : Command N,
    (match c with | .enter u | .exit u => u.val) < cursor →
    (data[B.eulerBase + eventOffset root parent depth c]?).map Fin.val =
      some (eventVisit parent c).val

private theorem Written.succ_of_frame {N : Nat} {B : Banks bits workCap N} {root v : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) {data next : Array (Word bits)}
    (old : Written B root parent depth data v.val)
    (first : (next[B.firstBase + v.val]?).map Fin.val = some (enterOffset root parent depth v))
    (enter : (next[B.eulerBase + enterOffset root parent depth v]?).map Fin.val = some v.val)
    (exit : (next[B.eulerBase + returnOffset root parent depth v]?).map Fin.val = some (parent v).val)
    (frame : ∀ addr, addr ≠ B.firstBase + v.val →
      addr ≠ B.eulerBase + enterOffset root parent depth v →
      addr ≠ B.eulerBase + returnOffset root parent depth v → next[addr]? = data[addr]?) :
    Written B root parent depth next (v.val + 1) := by
  have entFit : enterOffset root parent depth v < 2 * N := offset_fits tree (.enter v)
  have retFit : returnOffset root parent depth v < 2 * N := offset_fits tree (.exit v)
  have keepVisit (c : Command N) (noEnter : c ≠ .enter v) (noExit : c ≠ .exit v) :
      next[B.eulerBase + eventOffset root parent depth c]? =
        data[B.eulerBase + eventOffset root parent depth c]? := by
    refine frame _ (B.first_ne_euler v (offset_fits tree c)).symm ?_ ?_
    · intro eq
      exact noEnter (eventOffset_injective tree (Nat.add_left_cancel eq))
    · intro eq
      exact noExit (eventOffset_injective tree (Nat.add_left_cancel eq))
  constructor
  · intro u prior
    by_cases eq : u = v
    · subst u
      exact first
    · have ne : u.val ≠ v.val := fun same => eq (Fin.ext same)
      rw [frame _ (by omega) (B.first_ne_euler u entFit) (B.first_ne_euler u retFit)]
      exact old.first u (by omega)
  · intro c prior
    cases c with
    | enter u =>
      change u.val < v.val + 1 at prior
      by_cases eq : u = v
      · subst u
        exact enter
      · have ne : u.val ≠ v.val := fun same => eq (Fin.ext same)
        rw [keepVisit (.enter u) (fun h => eq (Command.enter.inj h)) (by intro h; cases h)]
        exact old.visit (.enter u) (by change u.val < v.val; omega)
    | exit u =>
      change u.val < v.val + 1 at prior
      by_cases eq : u = v
      · subst u
        exact exit
      · have ne : u.val ≠ v.val := fun same => eq (Fin.ext same)
        rw [keepVisit (.exit u) (by intro h; cases h) (fun h => eq (Command.exit.inj h))]
        exact old.visit (.exit u) (by change u.val < v.val; omega)

private theorem scan_rows {N : Nat} {B : Banks bits workCap N} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) (wide : 1 < 2 ^ bits) (input : Input M)
    {s : State M} (src : PackedTree B root parent depth s.data) (bases : BanksAt B s)
    (pc : s.pc = 0) (k : Nat) (bound : k ≤ N) :
    ∃ t, Steps (loopCode (hi := hi) (hw := hw) wide) input (2 + 25 * k) s t ∧ t.pc = 2 ∧
      BanksAt B t ∧ (reg t 2).val = k ∧ (reg t 7).val = 1 ∧
      Written B root parent depth t.data k ∧
      (∀ addr, B.outside addr → t.data[addr]? = s.data[addr]?) := by
  induction k with
  | zero =>
    obtain ⟨t, start, loc, tb, cursor, unit, data⟩ := init_loop wide input s pc bases
    exact ⟨t, start, loc, tb, cursor, unit,
      ⟨fun _ impossible => absurd impossible (Nat.not_lt_zero _),
        fun _ impossible => absurd impossible (Nat.not_lt_zero _)⟩,
      fun addr _ => congrArg (fun xs : Array (Word bits) => xs[addr]?) data⟩
  | succ k ih =>
    obtain ⟨t, processed, loc, tb, cursor, unit, old, frame⟩ := ih (by omega)
    let v : Fin N := ⟨k, bound⟩
    obtain ⟨u, row, next, ub, unitU, cursorU, first, enter, exit, preserves⟩ :=
      process_row (v := v) tree wide input (src.frame frame) tb loc unit cursor
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨u, processed.append row, next, ub, cursorU, unitU,
      old.succ_of_frame tree first enter exit preserves, ?_⟩
    intro addr unused
    have kFit := v.isLt
    have enterFit : enterOffset root parent depth v < 2 * N := offset_fits tree (.enter v)
    have exitFit : returnOffset root parent depth v < 2 * N := offset_fits tree (.exit v)
    have eulerOutside := unused.1
    have firstOutside := unused.2
    exact (preserves addr (by omega) (by omega) (by omega)).trans (frame addr unused)

/-- From the four packed columns, build all first positions and the Euler
visit bank in one linear pass. The final root-return cell stays in scratch.
The entire modeled footprint is the caller's arena, input and fixed registers. -/
theorem run_euler_scatter {N : Nat} {B : Banks bits workCap N} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) (wide : 1 < 2 ^ bits) (input : Input M)
    {s : State M} (src : PackedTree B root parent depth s.data) (bases : BanksAt B s)
    (pc : s.pc = 0) :
    ∃ t states,
      run (loopCode (hi := hi) (hw := hw) wide) input (25 * N + 6) s = some ⟨t, 25 * N + 6⟩ ∧
      SuccessfulTrace (loopCode (hi := hi) (hw := hw) wide) input s states ⟨t, 25 * N + 6⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ v : Fin N, (t.data[B.firstBase + v.val]?).map Fin.val = some (enterOffset root parent depth v)) ∧
      (∀ (i : Nat) (fit : i < (eulerVisits root parent depth).length),
        (t.data[B.eulerBase + i]?).map Fin.val = some ((eulerVisits root parent depth)[i]'fit).val) ∧
      (∀ addr, B.outside addr → t.data[addr]? = s.data[addr]?) := by
  let code := loopCode (hi := hi) (hw := hw) wide
  have codeSize : code.size = 28 := loopSize wide
  obtain ⟨q, traversed, guard, qb, cursor, unit, writes, frame⟩ :=
    scan_rows tree wide input src bases pc N (Nat.le_refl _)
  obtain ⟨a, readN, apc, count, keepA, dataA⟩ := get_count wide input (src.frame frame) qb guard unit
  obtain ⟨t, done, tpc, _, dataT⟩ := step_branchLt_false (input := input) (code := code)
    (s := a) (x := 2) (y := 8) (yesPC := 5) (noPC := 27)
    (by rw [apc]; exact (fetchPrefix wide 4 (by decide)).trans rfl) (by rw [count, keepA 2 (by decide), cursor]; exact Nat.le_refl _) (by rw [codeSize]; decide)
  have stop : step code input t = some (.halted t) :=
    step_halt_at (by rw [tpc]; exact (fetchSuffix wide 3).trans rfl)
  have beforeHalt := (traversed.append readN).append (.cons done (.zero t))
  have ran : run code input (25 * N + 6) s = some ⟨t, 25 * N + 6⟩ := by
    have steps : (2 + 25 * N + 2 + 1) + 1 = 25 * N + 6 := by omega
    simpa only [steps] using beforeHalt.halts stop
  obtain ⟨states, trace⟩ := run_has_successfulTrace ran
  have dataEq := dataT.trans dataA
  refine ⟨t, states, ran, trace, trace.peak_eq, ?_, ?_, ?_⟩
  · intro v
    rw [dataEq]
    exact writes.first v v.isLt
  · intro i fit
    have inWord := Nat.lt_of_lt_of_le fit (eulerVisits_le_events root parent depth)
    let c := (treeEvents root parent depth root)[i]'inWord
    have offset : eventOffset root parent depth c = i := eventOffset_of_event tree i inWord
    have every (event : Command N) : (match event with | .enter u | .exit u => u.val) < N := by
      cases event <;> exact Fin.isLt _
    rw [dataEq, eulerVisits_get]
    simpa only [offset] using writes.visit c (every c)
  · intro addr outside
    rw [dataEq]
    exact frame addr outside

/-- The exact endpoint specification of the existing packed-tree producer
supplies the scatter inputs. The count is read from the caller's header. -/
theorem PackedTree.of_packed_layout {N : Nat} (B : Banks bits workCap N)
    (x : PackedStaticLayout.Input N) (valid : PackedStaticLayout.InputOK x)
    (data : Array (Word bits))
    (count : (data[B.firstBase - 1]?).map Fin.val = some N)
    (parents : ∀ v : Fin N, (data[B.parentBase + v.val]?).map Fin.val = some (x.parent.read v).val)
    (depths : ∀ v : Fin N, (data[B.depthBase + v.val]?).map Fin.val = some (x.depth.read v))
    (entries : ∀ v : Fin N, (data[B.entryBase + v.val]?).map Fin.val =
      some ((PackedStaticLayout.build x).endpoints.entry.read v))
    (stops : ∀ v : Fin N, (data[B.stopBase + v.val]?).map Fin.val =
      some ((PackedStaticLayout.build x).endpoints.stop.read v)) :
    PackedTree B x.root x.parent.read x.depth.read data := by
  refine ⟨count, parents, depths, ?_, ?_⟩
  · intro v
    exact (entries v).trans (congrArg some (PackedStaticLayout.entry_exact x valid v))
  · intro v
    exact (stops v).trans (congrArg some (PackedStaticLayout.stop_exact x valid v))

end PaperB.StaticLookup.RamEulerScatter
