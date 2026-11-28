module

public import PaperB.RamLadderRow
public import PaperB.StaticLadderPacking

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace PaperB.StaticLookup.RamLadder

open LabelledQuotient LadderHeights ExtendedLadder
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep (sub_val_exact)
open Machine (Word)

variable {bits inputCap workCap N capacity : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Each previously visited head owns the exact row at its assigned
    prefix offset. Heads have distinct directory keys. -/
def PackedRowsAt {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (B : RowBanks N capacity) (order : Order root parent) (cursor : Nat)
    (data : Array (Word bits)) : Prop :=
  let rows := build order depth
  ∀ a : Fin N, a.val < cursor → IsHead root parent rows a →
    RowAt B parent rows depth a (B.base + packedOffset root parent rows depth a.val) data

theorem PackedRowsAt.advance {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) {B : RowBanks N capacity} {order : Order root parent}
    {v : Fin N} {before after : Array (Word bits)}
    (old : PackedRowsAt (depth := depth) B order v.val before)
    (head : IsHead root parent (build order depth) v)
    (copied : RowAt B parent (build order depth) depth v
      (B.base + packedOffset root parent (build order depth) depth v.val) after)
    (unchanged : ∀ addr, addr ≠ B.directory + (build order depth)[v.val].bottom.val →
      addr < B.base + packedOffset root parent (build order depth) depth v.val →
      after[addr]? = before[addr]?) :
    PackedRowsAt (depth := depth) B order (v.val + 1) after := by
  let rows := build order depth
  intro a aa atHead
  by_cases eq : a = v
  · subst a
    exact copied
  · have distinct : a.val ≠ v.val := fun h => eq (Fin.ext h)
    have earlier : a.val < v.val := by omega
    have past := old a earlier atHead
    have separate : rows[a.val].bottom.val ≠ rows[v.val].bottom.val := by
      intro same
      exact eq (head_bottom_unique tree order atHead head (Fin.ext same))
    have beforeV := head_end_before (depth := depth) rows atHead earlier
    have baseDir := B.directoryBefore
    have pN := rows[a.val].bottom.isLt
    dsimp only [rows] at separate beforeV pN
    refine past.keep (unchanged _ (by omega) (by omega)) ?_
    intro j lo hiRow
    exact unchanged _ (by omega) (by omega)

theorem PackedRowsAt.skip {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    {B : RowBanks N capacity} {order : Order root parent} {v : Fin N} {data : Array (Word bits)}
    (old : PackedRowsAt (depth := depth) B order v.val data)
    (notHead : ¬ IsHead root parent (build order depth) v) :
    PackedRowsAt (depth := depth) B order (v.val + 1) data := by
  intro a before head
  have different : a.val ≠ v.val := fun same => notHead (Fin.ext same ▸ head)
  exact old a (by omega) head

theorem isHead_iff_encoded {root : Fin N} {parent : Fin N → Fin N} {rows : Rows N} (a : Fin N) :
    IsHead root parent rows a ↔ a = root ∨ encodeChild root rows[(parent a).val].child ≠ a.val := by
  unfold IsHead
  by_cases isRoot : a = root
  · simp only [isRoot, true_or]
  · simp only [isRoot, false_or]
    cases rows[(parent a).val].child with
    | none =>
      have ne : root.val ≠ a.val := fun eq => isRoot (Fin.ext eq.symm)
      simp [encodeChild, ne]
    | some c =>
      simp only [encodeChild, Option.getD_some]
      constructor
      · intro h eq
        exact h (congrArg some (Fin.ext eq))
      · intro h eq
        exact h (congrArg Fin.val (Option.some.inj eq))

/-- The completed ladder lookup consumes only the bottom and depth
    columns, the row directory and their packed rows. -/
structure LadderPayload {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (B : RowBanks N capacity) (order : Order root parent) (bottomBase depthBase : Nat)
    (words : Array (Word bits)) : Prop where
  bottom : ∀ v : Fin N, atCell words (bottomBase + v.val) ((build order depth)[v.val]'v.isLt).bottom.val
  depthCell : ∀ v : Fin N, atCell words (depthBase + v.val) (depth v)
  rows : PackedRowsAt (depth := depth) B order N words

/-- Copying the used prefix preserves all four addresses of the lookup.
    In particular, the last row need only retain its used cells. -/
theorem LadderPayload.keep_prefix {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    {B : RowBanks N capacity} {order : Order root parent} {bottomBase depthBase keep : Nat}
    {before after : Array (Word bits)}
    (T : LadderPayload (depth := depth) B order bottomBase depthBase before)
    (bottomFit : bottomBase + N ≤ keep) (depthFit : depthBase + N ≤ keep)
    (rowsFit : B.base + packedOffset root parent (build order depth) depth N ≤ keep)
    (same : ∀ addr < keep, after[addr]? = before[addr]?) :
    LadderPayload (depth := depth) B order bottomBase depthBase after := by
  have dirBefore := B.directoryBefore
  constructor
  · intro v
    have fit := v.isLt
    unfold atCell
    rw [same _ (by omega)]
    exact T.bottom v
  · intro v
    have fit := v.isLt
    unfold atCell
    rw [same _ (by omega)]
    exact T.depthCell v
  · intro a beforeEnd head
    have packed := T.rows a beforeEnd head
    have bound := head_end_before (depth := depth) (build order depth) head beforeEnd
    have bottom := (build order depth)[a.val].bottom.isLt
    exact packed.keep (same _ (by omega)) (fun addr _ beforeEnd => same addr (by omega))

private theorem read_addresses {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    {B : RowBanks N capacity} {order : Order root parent} {bottomBase depthBase : Nat}
    {words : Array (Word bits)} (tree : ValidDepthTree root parent depth)
    (T : LadderPayload (depth := depth) B order bottomBase depthBase words)
    {v w : Fin N} (witness : IsForestAncestor parent v w) (h : Nat) (above : h ≤ depth v)
    (range : depth v - h ≤ depth w - depth v) :
    ∃ b x : Fin N, ∃ start : Nat, h ≤ depth b ∧
      atCell words (bottomBase + v.val) b.val ∧
      atCell words (depthBase + b.val) (depth b) ∧
      atCell words (B.directory + b.val) start ∧
      atCell words (start + (depth b - h)) x.val ∧
      IsForestAncestor parent x v ∧ depth x = h := by
  let rows := build order depth
  let b := rows[v.val].bottom
  obtain ⟨a, head, path⟩ := has_head (rows := rows) tree v
  have shared : rows[a.val].bottom = b := shared_bottom order path
  have depthOK : h ≤ depth b := Nat.le_trans above
    (tree.depth_le_of_isForestAncestor ((build_ok order depth).descends v))
  obtain ⟨within, ancestor, level⟩ := row_covers_witness tree order path witness above range
  let rowStart := B.base + packedOffset root parent rows depth a.val
  have packed := T.rows a a.isLt head
  have directory : atCell words (B.directory + rows[a.val].bottom.val) rowStart := packed.pointer
  have word := packed.read_cell ⟨depth rows[a.val].bottom - h, within⟩
  refine ⟨b, _, rowStart, depthOK, T.bottom v, T.depthCell b, ?_, ?_, ancestor, level⟩
  · simpa only [shared] using directory
  · have address : rowStart + (depth rows[a.val].bottom - h) = rowStart + (depth b - h) :=
      congrArg (fun t => rowStart + (depth t - h)) shared
    rw [← address]
    exact word

/-- Registers 0, 1, 2 hold the directory, depth and bottom bases. The
    query passes the anchor in register 3 and the level in register 4. -/
def lookupCode : Program M :=
  #[.add 5 2 3, .loadInput 5 5, .add 6 1 5, .loadInput 6 6,
    .add 7 0 5, .loadInput 7 7, .sub 6 6 4, .add 3 7 6, .loadInput 3 3, .halt]

def lookupPhase : Phase M :=
  Phase.ofLast (lookupCode (hi := hi) (hw := hw)) 9 rfl rfl rfl

theorem index_cell_read (input : Input M) {code : Program M} {s : State M}
    {entry base index value : Nat} {dst baseReg indexReg : Fin 15}
    (placed : Placed code entry (indexedInputRead dst baseReg indexReg))
    (loc : s.pc = entry) (next : entry + 2 < code.size)
    (baseAt : (reg s baseReg).val = base) (indexAt : (reg s indexReg).val = index)
    (cell : atCell input.words (base + index) value) :
    ∃ t, Steps code input 2 s t ∧ t.pc = entry + 2 ∧ (reg t dst).val = value ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  have bounds : base + index < inputCap := by
    obtain ⟨w, word, _⟩ := Option.map_eq_some_iff.mp cell
    have size : input.words.size = inputCap := input.size_eq
    rw [← size]
    exact (Array.getElem?_eq_some_iff.mp word).1
  obtain ⟨t, path, pc, read, keep, data⟩ := indexedInputRead_steps (input := input) placed loc next
    (by rw [baseAt, indexAt]; exact bounds)
  rw [baseAt, indexAt] at read
  unfold atCell at cell
  rw [← read] at cell
  exact ⟨t, path, pc, Option.some.inj cell, keep, data⟩

/-- Ten actual word instructions, including halt, suffice for a lookup
    when the sampled-jump argument guarantees ladder coverage. -/
theorem run_ladderLookup (input : Input M) {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} {B : RowBanks N capacity} {order : Order root parent}
    {bottomBase depthBase : Nat}
    (tree : ValidDepthTree root parent depth)
    (payload : LadderPayload (depth := depth) B order bottomBase depthBase input.words)
    {v w : Fin N} (witness : IsForestAncestor parent v w) (h : Nat) (above : h ≤ depth v)
    (range : depth v - h ≤ depth w - depth v) (s : State M)
    (directoryBase : (reg s 0).val = B.directory) (depthReg : (reg s 1).val = depthBase)
    (bottomReg : (reg s 2).val = bottomBase) (vertex : (reg s 3).val = v.val)
    (levelReg : (reg s 4).val = h) :
    ∃ t x, run (lookupPhase (hi := hi) (hw := hw)).code input 10 (Phase.initial s) = some ⟨t, 10⟩ ∧
      (reg t 3).val = x.val ∧ IsForestAncestor parent x v ∧ depth x = h ∧ t.data = s.data ∧
      (∀ r : Fin 15, r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 7 → reg t r = reg s r) := by
  obtain ⟨b, x, start, goodSubtract, bottom, bDepth, pointer, answer, ancestor, level⟩ :=
    read_addresses tree payload witness h above range
  let code := lookupCode (hi := hi) (hw := hw)
  let s0 := Phase.initial s
  have size : code.size = 10 := rfl
  have p0 : Placed code 0 (indexedInputRead 5 2 3) := placedTwo rfl rfl
  obtain ⟨a, t0, apc, aBottom, keepA, dataA⟩ :=
    index_cell_read input (s := s0) p0 rfl (by rw [size]; decide) bottomReg vertex bottom
  have p2 : Placed code 2 (indexedInputRead 6 1 5) := placedTwo rfl rfl
  obtain ⟨c, t2, cpc, cDepth, keepC, dataC⟩ :=
    index_cell_read input p2 apc (by rw [size]; decide)
      (by rw [keepA 1 (by decide : (1 : Fin 15) ≠ 5), show reg s0 1 = reg s 1 by rfl, depthReg]) aBottom bDepth
  have p4 : Placed code 4 (indexedInputRead 7 0 5) := placedTwo rfl rfl
  obtain ⟨d, t4, dpc, dPointer, keepD, dataD⟩ :=
    index_cell_read input p4 cpc (by rw [size]; decide)
      (by rw [keepC 0 (by decide : (0 : Fin 15) ≠ 6), keepA 0 (by decide : (0 : Fin 15) ≠ 5), show reg s0 0 = reg s 0 by rfl, directoryBase])
      (by rw [keepC 5 (by decide : (5 : Fin 15) ≠ 6), aBottom]) pointer
  obtain ⟨e, deduct, epc, eValue, keepE, dataE⟩ := step_sub_at (input := input) (code := code)
    (s := d) (dst := 6) (lhs := 6) (rhs := 4) (by rw [dpc]; rfl) (by rw [dpc, size]; decide)
  have depthD : (reg d 6).val = depth b := by rw [keepD 6 (by decide : (6 : Fin 15) ≠ 7), cDepth]
  have levelD : (reg d 4).val = h := by
    rw [keepD 4 (by decide : (4 : Fin 15) ≠ 7), keepC 4 (by decide : (4 : Fin 15) ≠ 6), keepA 4 (by decide : (4 : Fin 15) ≠ 5),
      show reg s0 4 = reg s 4 by rfl, levelReg]
  have residual : (reg e 6).val = depth b - h := by
    rw [eValue, sub_val_exact (by rw [levelD, depthD]; exact goodSubtract), depthD, levelD]
  have p7 : Placed code 7 (indexedInputRead 3 7 6) := placedTwo rfl rfl
  obtain ⟨t, t7, tpc, found, keepT, dataT⟩ :=
    index_cell_read input p7 (by rw [epc, dpc]) (by rw [size]; decide)
      (by rw [keepE 7 (by decide : (7 : Fin 15) ≠ 6), dPointer]) residual answer
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  have path : Steps code input 9 s0 t :=
    ((t0.append t2).append t4).append (.cons deduct (.zero e)) |>.append t7
  refine ⟨t, x, path.halts halt, found, ancestor, level,
    dataT.trans (dataE.trans (dataD.trans (dataC.trans dataA))), ?_⟩
  intro r keep3 keep5 keep6 keep7
  rw [keepT r keep3, keepE r keep6, keepD r keep7, keepC r keep6, keepA r keep5]
  rfl

end PaperB.StaticLookup.RamLadder
