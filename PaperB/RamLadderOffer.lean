module

public import PaperB.StaticLadderLayout
public import PaperB.RamForestSweepBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamLadder

open LabelledQuotient LadderHeights
open RamProgram
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_branchLt_true step_branchLt_false)
open Machine (Word)

variable {bits inputCap workCap N : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Source columns end before the two mutable output columns. The sources
    can reuse any address-preserving packed tree layout. -/
structure Banks (N capacity : Nat) where
  rankBase : Nat
  parentBase : Nat
  depthBase : Nat
  bottomBase : Nat
  childBase : Nat
  rankBefore : rankBase + N ≤ bottomBase
  parentBefore : parentBase + N ≤ bottomBase
  depthBefore : depthBase + N ≤ bottomBase
  bottomBefore : bottomBase + N ≤ childBase
  childFits : childBase + N ≤ capacity

def atCell (data : Array (Word bits)) (addr value : Nat) : Prop :=
  (data[addr]?).map Fin.val = some value

def encodeChild (root : Fin N) (child : Option (Fin N)) : Nat :=
  (child.getD root).val

structure TreeAt (B : Banks N workCap) (root : Fin N) (parent : Fin N → Fin N)
    (depth : Fin N → Nat) (order : Order root parent) (data : Array (Word bits)) : Prop where
  atRank : ∀ j : Fin N, atCell data (B.rankBase + j.val) (order.atRank j).val
  parent : ∀ j : Fin N, atCell data (B.parentBase + j.val) (parent j).val
  depth : ∀ j : Fin N, atCell data (B.depthBase + j.val) (depth j)

structure RowsAt (B : Banks N workCap) (root : Fin N) (rows : Rows N)
    (data : Array (Word bits)) : Prop where
  bottom : ∀ j : Fin N, atCell data (B.bottomBase + j.val) (rows[j.val]'j.isLt).bottom.val
  child : ∀ j : Fin N, atCell data (B.childBase + j.val) (encodeChild root (rows[j.val]'j.isLt).child)

structure BasesAt (B : Banks N workCap) (s : State M) : Prop where
  rankBase : (reg s 0).val = B.rankBase
  parentBase : (reg s 1).val = B.parentBase
  depthBase : (reg s 2).val = B.depthBase
  bottomBase : (reg s 3).val = B.bottomBase
  childBase : (reg s 4).val = B.childBase

theorem BasesAt.keep {B : Banks N workCap} {s t : State M} (old : BasesAt B s)
    (frame : ∀ r : Fin 15, r.val < 8 → reg t r = reg s r) : BasesAt B t where
  rankBase := by rw [frame 0 (by decide), old.rankBase]
  parentBase := by rw [frame 1 (by decide), old.parentBase]
  depthBase := by rw [frame 2 (by decide), old.depthBase]
  bottomBase := by rw [frame 3 (by decide), old.bottomBase]
  childBase := by rw [frame 4 (by decide), old.childBase]

theorem TreeAt.keep {B : Banks N workCap} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} {order : Order root parent} {before after : Array (Word bits)}
    (old : TreeAt B root parent depth order before)
    (frame : ∀ a, a < B.bottomBase → after[a]? = before[a]?) :
    TreeAt B root parent depth order after := by
  have r := B.rankBefore
  have p := B.parentBefore
  have d := B.depthBefore
  constructor
  · intro i
    unfold atCell
    rw [frame _ (by have := i.isLt; omega)]
    exact old.atRank i
  · intro i
    unfold atCell
    rw [frame _ (by have := i.isLt; omega)]
    exact old.parent i
  · intro i
    unfold atCell
    rw [frame _ (by have := i.isLt; omega)]
    exact old.depth i

/-- One fixed offer body can be placed at any PC. For the root the parent
    is the root itself, so the strict comparison performs no update. -/
def offerBody (entry : Nat) : List (Instr bits 15) :=
  indexedDataRead 9 1 8 ++ indexedDataRead 10 3 8 ++ indexedDataRead 11 2 10 ++
    indexedDataRead 12 3 9 ++ indexedDataRead 12 2 12 ++
    [.branchLt 12 11 (entry + 11) (entry + 15)] ++
    indexedDataWrite 13 3 9 10 ++ indexedDataWrite 13 4 9 8

theorem placedTwo {code : Program M} {entry : Nat} {a b : Instr bits 15}
    (f0 : code[entry]? = some a) (f1 : code[entry + 1]? = some b) :
    Placed code entry [a, b] := by
  intro i op read
  have lt := (List.getElem?_eq_some_iff.mp read).1
  rcases (show i = 0 ∨ i = 1 by simp only [List.length_cons, List.length_nil] at lt; omega)
    with rfl | rfl
  · have eq : a = op := Option.some.inj read
    simpa only [Nat.add_zero, eq] using f0
  · have eq : b = op := Option.some.inj read
    simpa only [eq] using f1

theorem readOfCells (input : Input M) {code : Program M} {s : State M}
    {entry base index value : Nat} {dst baseReg indexReg : Fin 15}
    (placed : Placed code entry (indexedDataRead dst baseReg indexReg))
    (loc : s.pc = entry) (next : entry + 2 < code.size)
    (baseAt : (reg s baseReg).val = base) (indexAt : (reg s indexReg).val = index)
    (addr : base + index < workCap) (cell : atCell s.data (base + index) value) :
    ∃ t, Steps code input 2 s t ∧ t.pc = entry + 2 ∧ (reg t dst).val = value ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, path, pc, load, keep, data⟩ := indexedDataRead_steps (input := input) placed loc next
    (by rw [baseAt, indexAt]; exact addr)
  rw [baseAt, indexAt] at load
  unfold atCell at cell
  rw [← load] at cell
  exact ⟨t, path, pc, Option.some.inj cell, keep, data⟩

theorem writeToCells (input : Input M) {code : Program M} {s : State M}
    {entry base index value : Nat} {tmp baseReg indexReg src : Fin 15}
    (placed : Placed code entry (indexedDataWrite tmp baseReg indexReg src))
    (loc : s.pc = entry) (next : entry + 2 < code.size) (different : src ≠ tmp)
    (baseAt : (reg s baseReg).val = base) (indexAt : (reg s indexReg).val = index)
    (valueAt : (reg s src).val = value) (addr : base + index < workCap) :
    ∃ t, Steps code input 2 s t ∧ t.pc = entry + 2 ∧ atCell t.data (base + index) value ∧
      (∀ r : Fin 15, r ≠ tmp → reg t r = reg s r) ∧
      (∀ a, a ≠ base + index → t.data[a]? = s.data[a]?) := by
  obtain ⟨t, path, pc, written, _, keep⟩ := indexedDataWrite_steps (input := input) placed loc next
    different (by rw [baseAt, indexAt]; exact addr)
  have address : (reg s baseReg).val + (reg s indexReg).val = base + index := by
    rw [baseAt, indexAt]
  refine ⟨t, path, pc, ?_, keep, ?_⟩
  · unfold atCell
    rw [← address, written, Array.getElem?_set_self]
    exact congrArg some valueAt
  · intro a other
    have bound : (reg s baseReg).val + (reg s indexReg).val < s.data.size := by
      rw [s.data_size, address]
      exact addr
    rw [written, Array.getElem?_set_ne bound (by intro eq; exact other (eq.symm.trans address))]

private theorem rdAt {code : Program M} {entry j : Nat} {dst base index : Fin 15}
    (placed : Placed code entry (offerBody entry))
    (p0 : (offerBody (bits := bits) entry)[j]? = some (.add dst base index))
    (p1 : (offerBody (bits := bits) entry)[j + 1]? = some (.loadData dst dst)) :
    Placed code (entry + j) (indexedDataRead dst base index) :=
  placedTwo (placed j _ p0) (by rw [Nat.add_assoc]; exact placed (j + 1) _ p1)

private theorem wrAt {code : Program M} {entry j : Nat} {tmp base index src : Fin 15}
    (placed : Placed code entry (offerBody entry))
    (p0 : (offerBody (bits := bits) entry)[j]? = some (.add tmp base index))
    (p1 : (offerBody (bits := bits) entry)[j + 1]? = some (.storeData tmp src)) :
    Placed code (entry + j) (indexedDataWrite tmp base index src) :=
  placedTwo (placed j _ p0) (by rw [Nat.add_assoc]; exact placed (j + 1) _ p1)


/-- Link one actual run of the branch and its two stores to the exact
    offer in the longest-path sweep. The other data cells stay intact. -/
theorem run_offer (input : Input M) {code : Program M} {start : Nat} {s : State M}
    {root v : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    {order : Order root parent} {rows : Rows N} {B : Banks N workCap}
    (tree : ValidDepthTree root parent depth)
    (place : Placed code start (offerBody start)) (pc : s.pc = start) (next : start + 15 < code.size)
    (bases : BasesAt B s) (vertex : (reg s 8).val = v.val)
    (source : TreeAt B root parent depth order s.data) (table : RowsAt B root rows s.data) :
    ∃ t ticks, ticks ≤ 15 ∧ Steps code input ticks s t ∧ t.pc = start + 15 ∧
      RowsAt B root (offer root parent depth rows v) t.data ∧
      (∀ r : Fin 15, r.val < 8 ∨ r = 14 → reg t r = reg s r) ∧
      (∀ a, a ≠ B.bottomBase + (parent v).val → a ≠ B.childBase + (parent v).val →
        t.data[a]? = s.data[a]?) := by
  let p := parent v
  let vBottom := rows[v.val].bottom
  let pBottom := rows[p.val].bottom
  have parentFit (x : Fin N) : B.parentBase + x.val < workCap := by
    have := B.parentBefore
    have := B.bottomBefore
    have := B.childFits
    have := x.isLt
    omega
  have depthFit (x : Fin N) : B.depthBase + x.val < workCap := by
    have := B.depthBefore
    have := B.bottomBefore
    have := B.childFits
    have := x.isLt
    omega
  have bottomFit (x : Fin N) : B.bottomBase + x.val < workCap := by
    have := B.bottomBefore
    have := B.childFits
    have := x.isLt
    omega
  have childFit (x : Fin N) : B.childBase + x.val < workCap :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) B.childFits
  have apart (a b : Fin N) : B.bottomBase + a.val ≠ B.childBase + b.val := by
    have := B.bottomBefore
    have := a.isLt
    omega
  obtain ⟨a, readParent, apc, parentA, keepA, dataA⟩ := readOfCells input
    (rdAt (j := 0) place rfl rfl) (by rw [pc, Nat.add_zero]) (by omega)
    bases.parentBase vertex (parentFit v) (source.parent v)
  obtain ⟨b, readBottomV, bpc, bottomB, keepB, dataB⟩ := readOfCells input
    (rdAt (j := 2) place rfl rfl) (by simpa only [Nat.add_zero] using apc) (by omega)
    (by rw [keepA 3 (by decide), bases.bottomBase])
    (by rw [keepA 8 (by decide), vertex]) (bottomFit v)
    (by rw [dataA]; exact table.bottom v)
  change (reg a 9).val = p.val at parentA
  change (reg b 10).val = vBottom.val at bottomB
  have bReads := dataB.trans dataA
  obtain ⟨c, readDepthV, cpc, depthC, keepC, dataC⟩ := readOfCells input
    (rdAt (j := 4) place rfl rfl) (by omega) (by omega)
    (by rw [keepB 2 (by decide), keepA 2 (by decide), bases.depthBase])
    bottomB (depthFit vBottom) (by rw [bReads]; exact source.depth vBottom)
  have cReads := dataC.trans bReads
  have parentC : (reg c 9).val = p.val := by rw [keepC 9 (by decide), keepB 9 (by decide), parentA]
  obtain ⟨d, readBottomP, dpc, bottomD, keepD, dataD⟩ := readOfCells input
    (rdAt (j := 6) place rfl rfl) (by omega) (by omega)
    (by rw [keepC 3 (by decide), keepB 3 (by decide), keepA 3 (by decide), bases.bottomBase])
    parentC (bottomFit p) (by rw [cReads]; exact table.bottom p)
  change (reg d 12).val = pBottom.val at bottomD
  have dReads := dataD.trans cReads
  obtain ⟨e, readDepthP, epc, depthE, keepE, dataE⟩ := readOfCells input
    (rdAt (j := 8) place rfl rfl) (by omega) (by omega)
    (by rw [keepD 2 (by decide), keepC 2 (by decide), keepB 2 (by decide), keepA 2 (by decide),
      bases.depthBase]) bottomD (depthFit pBottom) (by rw [dReads]; exact source.depth pBottom)
  change (reg e 12).val = depth pBottom at depthE
  change (reg c 11).val = depth vBottom at depthC
  have eReads := dataE.trans dReads
  have vDepthE : (reg e 11).val = depth vBottom := by
    rw [keepE 11 (by decide), keepD 11 (by decide), depthC]
  have readSteps : Steps code input 10 s e :=
    ((readParent.append readBottomV).append readDepthV).append readBottomP |>.append readDepthP
  have scratch (r d : Fin 15) (live : r.val < 9 ∨ r = 14)
      (low : 9 ≤ d.val) (high : d.val < 14) : r ≠ d := by
    intro eq
    subst r
    rcases live with small | isRoot
    · omega
    · subst d
      exact (by decide : ¬ (14 : Nat) < 14) high
  have preserveE (r : Fin 15) (bound : r.val < 9 ∨ r = 14) : reg e r = reg s r := by
    rw [keepE r (scratch r 12 bound (by decide) (by decide)),
      keepD r (scratch r 12 bound (by decide) (by decide)),
      keepC r (scratch r 11 bound (by decide) (by decide)),
      keepB r (scratch r 10 bound (by decide) (by decide)),
      keepA r (scratch r 9 bound (by decide) (by decide))]
  have branch : code[e.pc]? = some (.branchLt 12 11 (start + 11) (start + 15)) := by
    rw [show e.pc = start + 10 by omega]
    exact place 10 _ rfl
  have parentE : (reg e 9).val = p.val := by
    rw [keepE 9 (by decide), keepD 9 (by decide), parentC]
  have bottomE : (reg e 10).val = vBottom.val := by
    rw [keepE 10 (by decide), keepD 10 (by decide), keepC 10 (by decide), bottomB]
  by_cases improve : depth pBottom < depth vBottom
  · have notRoot : v ≠ root := by
      intro eq
      have pAt : p = v := by dsimp [p]; rw [eq, tree.parent_root]
      have same : pBottom = vBottom := by simp only [pBottom, pAt, vBottom]
      rw [same] at improve
      exact Nat.lt_irrefl _ improve
    have offerEq : offer root parent depth rows v = rows.set p.val ⟨vBottom, some v⟩ := by
      unfold offer
      rw [ite_eq_right notRoot, ite_eq_left improve]
    obtain ⟨f, compare, fpc, keepF, dataF⟩ := step_branchLt_true (input := input) branch
      (by rw [depthE, vDepthE]; exact improve) (by omega)
    obtain ⟨g, setBottom, gpc, bottomG, keepG, dataG⟩ := writeToCells input
      (wrAt (j := 11) place rfl rfl) fpc (by omega) (by decide)
      (by rw [keepF 3, preserveE 3 (by decide), bases.bottomBase])
      (by rw [keepF 9, parentE]) (by rw [keepF 10, bottomE]) (bottomFit p)
    obtain ⟨t, setChild, tpc, childT, keepT, dataT⟩ := writeToCells input
      (wrAt (j := 13) place rfl rfl) (by omega) (by omega) (by decide)
      (by rw [keepG 4 (by decide), keepF 4, preserveE 4 (by decide), bases.childBase])
      (by rw [keepG 9 (by decide), keepF 9, parentE])
      (by rw [keepG 8 (by decide), keepF 8, preserveE 8 (by decide), vertex]) (childFit p)
    have path : Steps code input 15 s t :=
      (readSteps.append (.cons compare (.zero f))).append setBottom |>.append setChild
    have frame (addr : Nat) (noBottom : addr ≠ B.bottomBase + p.val)
        (noChild : addr ≠ B.childBase + p.val) :
        t.data[addr]? = s.data[addr]? := by
      rw [dataT addr noChild, dataG addr noBottom, dataF, eReads]
    refine ⟨t, 15, Nat.le_refl _, path, by omega, ?_, ?_, frame⟩
    · rw [offerEq]
      have modified (x : Fin N) : (rows.set p.val ⟨vBottom, some v⟩)[x.val] =
          if p = x then ⟨vBottom, some v⟩ else rows[x.val] := by
        rw [Vector.getElem_set]
        simp only [Fin.ext_iff]
      constructor
      · intro x
        rw [modified]
        by_cases updated : p = x
        · subst x
          rw [ite_eq_left rfl]
          unfold atCell at *
          rw [dataT _ (apart p p)]
          exact bottomG
        · rw [ite_eq_right updated]
          unfold atCell
          rw [frame _ (by intro eq; exact updated (Fin.ext (by omega))) (apart x p)]
          exact table.bottom x
      · intro x
        rw [modified]
        by_cases updated : p = x
        · subst x
          rw [ite_eq_left rfl]
          exact childT
        · rw [ite_eq_right updated]
          unfold atCell
          rw [frame _ (Ne.symm (apart p x)) (by
            intro eq
            exact updated (Fin.ext (by omega)))]
          exact table.child x
    · intro r live
      have widened : r.val < 9 ∨ r = 14 := live.imp (fun low => by omega) id
      have keep : r ≠ 13 := scratch r 13 widened (by decide) (by decide)
      rw [keepT r keep, keepG r keep, keepF r, preserveE r widened]
  · have offerEq : offer root parent depth rows v = rows := by
      unfold offer
      by_cases isRoot : v = root
      · rw [ite_eq_left isRoot]
      · rw [ite_eq_right isRoot, ite_eq_right improve]
    obtain ⟨t, compare, tpc, keepT, dataT⟩ := step_branchLt_false (input := input) branch
      (by rw [depthE, vDepthE]; exact Nat.le_of_not_gt improve) next
    refine ⟨t, 11, by decide, readSteps.append (.cons compare (.zero t)), tpc, ?_, ?_, ?_⟩
    · rw [offerEq, dataT, eReads]
      exact table
    · intro r live
      rw [keepT r, preserveE r (live.imp (fun low => by omega) id)]
    · intro addr _ _
      rw [dataT, eReads]

end PaperB.StaticLookup.RamLadder
