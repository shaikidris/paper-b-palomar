module

public import PaperB.RamOccurrenceEndpoints
public import PaperB.RamCompare

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Occurrence.RamTarget

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamDataSliceAdapter (liftReg)
open RamQuotientSeed (image opsPhase run_ops)
open RamDecodeDrops (regEq)
open RamLayoutStraight (Op Image Fits eval)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def dropped : List (Op bits) := [.copy 11 0, .constant 12 0]
private def readFirst : List (Op bits) := [.add 6 4 2, .read 6 6]

private def terminal (which : Word bits) : List (Op bits) :=
  [.add 11 2 2, .add 11 11 11, .constant 12 which, .add 11 11 12]

private def second (wide : 2 < 2^bits) : Word bits := ⟨2, wide⟩
private def first (wide : 2 < 2^bits) : Word bits := ⟨1, Nat.lt_trans (by decide : 1 < 2) wide⟩

private def retained (wide : 2 < 2^bits) : Phase M :=
  (opsPhase (hi := hi) (hw := hw) readFirst).link
    (Compare.branch (liftReg 6) (liftReg 3)
      (opsPhase (terminal (second wide))).code (opsPhase (terminal (first wide))).code)

/-- Report the final occurrence site in register 11 and a one-based base
slot in register 12, with zero meaning no base interval. A reported
drop leaf bypasses the terminal key load. -/
def select (wide : 2 < 2^bits) : Phase M :=
  Compare.branch (liftReg 5) (liftReg 0)
    (opsPhase (hi := hi) (hw := hw) dropped).code (retained wide).code

/-- Registers outside the endpoint output and its key scratch are preserved. -/
def Stable (s t : State M) : Prop :=
  ∀ r : Fin 15, r ≠ 6 → r ≠ 11 → r ≠ 12 → (image t).reg r = (image s).reg r

private theorem Stable.trans {s t u : State M} (a : Stable s t) (b : Stable t u) :
    Stable s u := fun r h6 h11 h12 => (b r h6 h11 h12).trans (a r h6 h11 h12)

private theorem run_terminal (slot : Word bits) (input : Input M) (s : State M)
    {row : Nat} (atRow : (image s).reg 2 = row) (fit : 4*row+slot.val < 2^bits) :
    ∃ t, run (opsPhase (terminal slot)).code input 5 (Phase.initial s) = some ⟨t, 5⟩ ∧
      (image t).reg 11 = 4*row+slot.val ∧ (image t).reg 12 = slot.val ∧
      Stable s t ∧ t.data = s.data := by
  have safe : Fits workCap (terminal slot) (image s) := by
    simp [terminal, Fits, Op.fits, Op.eval, Image.setReg, atRow]
    omega
  obtain ⟨t, ran, eq⟩ := run_ops input s _ safe
  refine ⟨t, ran, ?_, ?_, ?_, RamDecodeDrops.memory_eq eq (fun _ => rfl)⟩
  · rw [eq]
    simp [eval, terminal, Op.eval, Image.setReg, atRow]
    omega
  · rw [eq]
    rfl
  · intro r _ n11 n12
    rw [eq]
    simp [eval, terminal, Op.eval, Image.setReg, n11, n12]

private theorem run_retained (wide : 2 < 2^bits) (input : Input M) (s : State M)
    {row name left key : Nat} (atRow : (image s).reg 2 = row)
    (atName : (image s).reg 3 = name) (atLeft : (image s).reg 4 = left)
    (room : left+row < workCap) (fit : 4*row+2 < 2^bits)
    (stored : atCell s.data (left+row) key) :
    let slot := if key < name then 2 else 1
    ∃ t, run (retained wide).code input 10 (Phase.initial s) = some ⟨t, 10⟩ ∧
      (image t).reg 11 = 4*row+slot ∧ (image t).reg 12 = slot ∧ Stable s t ∧ t.data = s.data := by
  dsimp only
  have cell : (image s).cell (left+row) = some key := stored
  have safe : Fits workCap (readFirst (bits := bits)) (image s) := by
    simp [readFirst, Fits, Op.fits, Op.eval, Image.setReg, atLeft, atRow, cell, room]
    omega
  obtain ⟨a, loaded, eq⟩ := run_ops input s (readFirst (bits := bits)) safe
  have loadStable : Stable s a := by
    intro r h6 _ _
    rw [eq]
    simp [eval, readFirst, Op.eval, Image.setReg, h6]
  have keyAt : (image a).reg 6 = key := by
    rw [eq]
    simp [eval, readFirst, Op.eval, Image.setReg, atLeft, atRow, cell]
  have nameAt := (loadStable 3 (by decide) (by decide) (by decide)).trans atName
  have rowAt := (loadStable 2 (by decide) (by decide) (by decide)).trans atRow
  let chosen := if key < name then second wide else first wide
  have same : chosen.val = if key < name then 2 else 1 := by
    unfold chosen; split <;> rfl
  have enough : 4*row+chosen.val < 2^bits := by rw [same]; split <;> omega
  obtain ⟨b, solved, out, slot, stable, mem⟩ := run_terminal chosen input a rowAt enough
  let yes : Program M := (opsPhase (terminal (second wide))).code
  let no : Program M := (opsPhase (terminal (first wide))).code
  have selected : run (if (reg a (liftReg 6)).val < (reg a (liftReg 3)).val then yes else no)
      input 5 (Phase.initial a) = some ⟨b, 5⟩ := by
    change run (if (image a).reg 6 < (image a).reg 3 then yes else no) _ _ _ = _
    rw [keyAt, nameAt]
    by_cases order : key < name
    · simpa only [ite_eq_left order, chosen, yes] using solved
    · simpa only [ite_eq_right order, chosen, no] using solved
  obtain ⟨c, branched, rc, mc⟩ := Compare.run_branch input a (liftReg 6) (liftReg 3) yes no selected
  obtain ⟨t, _, rt, mt, ran, _, _⟩ := run_linked_pair
      (opsPhase (hi := hi) (hw := hw) readFirst) (Compare.branch (liftReg 6) (liftReg 3) yes no).code
      (Nat.zero_lt_of_lt (Compare.branch (liftReg 6) (liftReg 3) yes no).haltFits) loaded branched
  have regs := rt.trans rc
  refine ⟨t, ran, (regEq regs 11).trans (out.trans (congrArg (4*row+·) same)),
    (regEq regs 12).trans (slot.trans same), ?_, mt.trans (mc.trans (mem.trans ?_))⟩
  · intro r h6 h11 h12
    exact (regEq regs r).trans (loadStable.trans stable r h6 h11 h12)
  · exact RamDecodeDrops.memory_eq eq (fun _ => rfl)

theorem run_select (wide : 2 < 2^bits) (input : Input M) (s : State M)
    {id row name left key : Nat} (decoded : (image s).reg 0 = id)
    (atRow : (image s).reg 2 = row) (atName : (image s).reg 3 = name)
    (atLeft : (image s).reg 4 = left) (zero : (image s).reg 5 = 0)
    (room : left+row < workCap) (fit : 4*row+2 < 2^bits)
    (stored : atCell s.data (left+row) key) :
    let slot := if id = 0 then (if key < name then 2 else 1) else 0
    ∃ t work, work ≤ 12 ∧ run (select wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (image t).reg 11 = (if id = 0 then 4*row+slot else id) ∧
      (image t).reg 12 = slot ∧ Stable s t ∧ t.data = s.data := by
  dsimp only
  let yes : Program M := (opsPhase (hi := hi) (hw := hw) dropped).code
  let no : Program M := (retained wide).code
  have finish {a : State M} {cost : Nat} (bound : cost ≤ 10)
      (runIt : run (if (reg s (liftReg 5)).val < (reg s (liftReg 0)).val then yes else no)
        input cost (Phase.initial s) = some ⟨a, cost⟩)
      (site : (image a).reg 11 = (if id = 0 then 4*row+(if key < name then 2 else 1) else id))
      (slot : (image a).reg 12 = (if id = 0 then (if key < name then 2 else 1) else 0))
      (stable : Stable s a) (memory : a.data = s.data) :
      ∃ t work, work ≤ 12 ∧ run (select wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
        (image t).reg 11 =
          (if id = 0 then 4*row+(if id = 0 then (if key < name then 2 else 1) else 0) else id) ∧
        (image t).reg 12 = (if id = 0 then (if key < name then 2 else 1) else 0) ∧
        Stable s t ∧ t.data = s.data := by
    obtain ⟨t, ran, regs, frame⟩ := Compare.run_branch input s (liftReg 5) (liftReg 0) yes no runIt
    refine ⟨t, cost+2, by omega, ran, ?_, (regEq regs 12).trans slot, ?_, frame.trans memory⟩
    · rw [regEq regs 11, site]
      split <;> rfl
    · intro r h6 h11 h12
      exact (regEq regs r).trans (stable r h6 h11 h12)
  have test : ((reg s (liftReg 5)).val < (reg s (liftReg 0)).val) = (0 < id) := by
    change ((image s).reg 5 < (image s).reg 0) = _
    rw [zero, decoded]
  by_cases zeroId : id = 0
  · obtain ⟨a, ran, site, slot, stable, mem⟩ := run_retained wide input s atRow atName atLeft room fit stored
    exact finish (cost := 10) (by decide) (by simpa only [test, zeroId, Nat.lt_irrefl, ↓reduceIte, no] using ran)
      (by rwa [ite_eq_left zeroId]) (by rwa [ite_eq_left zeroId]) stable mem
  · have safe : Fits workCap (dropped (bits := bits)) (image s) := ⟨trivial, trivial, trivial⟩
    obtain ⟨a, ran, eq⟩ := run_ops input s (dropped (bits := bits)) safe
    have pos := Nat.pos_of_ne_zero zeroId
    have running : run yes input 3 (Phase.initial s) = some ⟨a, 3⟩ := ran
    have take : (reg s (liftReg 5)).val < (reg s (liftReg 0)).val := Eq.mpr test pos
    refine finish (cost := 3) (by decide) (by simpa only [ite_eq_left take] using running)
      ?_ ?_ ?_ (RamDecodeDrops.memory_eq eq (fun _ => rfl))
    · rw [ite_eq_right zeroId, eq]
      exact decoded
    · rw [ite_eq_right zeroId, eq]
      rfl
    · intro r _ h11 h12
      rw [eq]
      simp [eval, dropped, Op.eval, Image.setReg, h11, h12]


open LabelledQuotient
open ExitMap
open ForestHead (Vertex)
open ExitActualContract
open RamDropSlots (KeyColumns)
open RamEndpointRows (Banks)
open RamCanonicalDrops (Numbering)
open _root_.EX24.PreStep (boundedJumpParent)

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : PaperB.ForestDictionary.Rows H} {data : Array (Vertex H)}
variable {size_data : data.size = H.vertexCount} {rank : Vertex H → Nat}
variable {large : 3 ≤ H.vertexCount} {r : PaperB.OrderedReaderResult p data size_data rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}
local notation "G" => buildProperLossForest H rank

/-- Run the endpoint selector on the actual key column. Supply its site
and interval witness directly to the occurrence-extremum reads. -/
theorem run_native (wide : 2 < 2^bits) (input : Input M) (s : State M)
    (B : ActualBuiltBank H p data size_data rank large r entryRank rankArc flat bits endpoints)
    (K : Banks B.bundle.F.size workCap)
    (keys : KeyColumns (ActualBuiltBank.numbering B) K s.data)
    (a c : Fin B.bundle.F.size) {A C : CutPair H} {y : Vertex H} (j : Fin 2)
    (ha : (G).nodeKey? ((ActualBuiltBank.numbering B).image a) = some A)
    (hc : (G).nodeKey? ((ActualBuiltBank.numbering B).image c) = some C)
    (target : (ActualBuiltBank.numbering B).image c = (G).label y)
    (path : IsForestAncestor (boundedJumpParent B.decoded.valid) a c)
    (decoded : RamDecodeDrops.Result (ActualBuiltBank.numbering B) (B.model.endpoint A j)
      a c ((image s).reg 0))
    (row : (image s).reg 2 = c.val) (name : (image s).reg 3 = (B.model.endpoint A j).val+1)
    (left : (image s).reg 4 = K.left) (zero : (image s).reg 5 = 0)
    (fit : 4*B.bundle.F.size+1 ≤ 2^bits) :
    ∃ t work, work ≤ 12 ∧
      run (select wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Stable s t ∧ t.data = s.data ∧
      ∃ site w, (image t).reg 11 = (site : Site B.bundle.F.size).id.val ∧
        Path (ActualBuiltBank.occurrenceForest B) (.endpoint a j) site w ∧
        if (image s).reg 0 = 0 then
          ∃ k, site = .endpoint c k ∧ (image t).reg 12 = k.val+1 ∧
            Two.get (B.model.ref A y) j = w.join (Two.get (B.model.wantBase y) k)
        else
          site.id.val = (image s).reg 0 ∧ (image t).reg 12 = 0 ∧ Two.get (B.model.ref A y) j = w := by
  have room : K.left+c.val < workCap := by
    have hb := K.leftBefore
    have hcap := K.fits
    have := c.isLt
    omega
  have stored := keys.left c
  have leftKey : (ActualBuiltBank.numbering B).left c.val = C.fst.val+1 := by
    rw [Numbering.left, Numbering.key_val, hc]
    rfl
  rw [leftKey] at stored
  obtain ⟨t, work, cost, ran, siteAt, slotAt, stable, memory⟩ := run_select wide input s rfl
    row name left zero room (by have := c.isLt; omega) stored
  have sem := ActualBuiltBank.decoded_fromPacked B j ha hc target path decoded
  refine ⟨t, work, cost, ran, stable, memory, ?_⟩
  by_cases alive : (image s).reg 0 = 0
  · simp only [ite_eq_left alive] at sem siteAt slotAt ⊢
    obtain ⟨k, w, eq, route, spec⟩ := sem
    have agreement := ActualBuiltBank.canonicalRows B
    have order : C.fst.val < C.snd.val :=
      buildProperLossForest_realKeys_canonical H rank C (nodeKeyOfList?_mem hc)
    have two : k = 0 ∨ k = 1 := ExitMap.Retention.fin2_cases k
    have chosen : (if C.fst.val+1 < (B.model.endpoint A j).val+1 then 2 else 1) = k.val+1 := by
      rw [← eq]
      rcases two with rfl | rfl
      · rw [agreement.first, ite_eq_right (Nat.lt_irrefl _)]
        rfl
      · rw [agreement.second, ite_eq_left (by omega)]
        rfl
    rw [chosen] at siteAt slotAt
    exact ⟨.endpoint c k, w, by change _ = 4*c.val+k.val+1; omega, route, k, rfl, slotAt, spec⟩
  · simp only [ite_eq_right alive] at sem siteAt slotAt ⊢
    obtain ⟨e, k, w, id, route, spec⟩ := sem
    exact ⟨.drop e k, w, siteAt.trans id.symm, route, id, slotAt, spec⟩

end PaperB.StaticLookup.Occurrence.RamTarget
