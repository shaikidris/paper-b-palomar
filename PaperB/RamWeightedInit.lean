module

public import PaperB.RamWeightedScan

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.Init

open LabelledQuotient
open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open PaperB.RamForestProgram.CountLoop (Invariant)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Represents Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

structure Controls {B : Banks n (nodeCount n) workCap} (S : Scan.EdgeBank B)
    (root : Fin n) (s : State M) : Prop where
  nAt : (reg s 0).val = n
  mAt : (reg s 1).val = nodeCount n
  baseAt : (reg s 11).val = B.base
  edgeAt : (reg s 14).val = S.base
  rootAt : (reg s 5).val = root.val

private def alive : List (Fin 15) := [0, 1, 5, 11, 14]

private theorem Controls.keep {B : Banks n (nodeCount n) workCap} {S : Scan.EdgeBank B}
    {root : Fin n} {s t : State M} (h : Controls S root s)
    (regs : ∀ r, r ∈ alive → reg t r = reg s r) : Controls S root t := by
  constructor
  · rw [regs 0 (by decide), h.nAt]
  · rw [regs 1 (by decide), h.mAt]
  · rw [regs 11 (by decide), h.baseAt]
  · rw [regs 14 (by decide), h.edgeAt]
  · rw [regs 5 (by decide), h.rootAt]

private structure VertexRow (B : Banks n (nodeCount n) workCap) (v : Fin n)
    (data : Array (Word bits)) : Prop where
  parent : atCell data (B.base + v.val) v.val
  size : atCell data (B.mass + v.val) 1
  head : atCell data (B.tops + v.val) (leafId v).val

private structure NodeRow (B : Banks n (nodeCount n) workCap) (root : Fin n)
    (v : Fin (nodeCount n)) (data : Array (Word bits)) : Prop where
  parent : atCell data (B.links + v.val) v.val
  label : atCell data (B.labels + v.val) root.val

private def image (s : State M) : Image :=
  ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩

private theorem regSame (I : Image) (r : Fin 15) (v : Nat) :
    (I.setReg r v).reg r = v := by simp [Image.setReg]

private theorem regOther (I : Image) (dst r : Fin 15) (v : Nat) (ne : r ≠ dst) :
    (I.setReg dst v).reg r = I.reg r := by simp [Image.setReg, ne]

private theorem regCell (I : Image) (a v : Nat) (r : Fin 15) :
    (I.setCell a v).reg r = I.reg r := rfl

private theorem commuteWrite (I : Image) (r : Fin 15) (v a w : Nat) :
    (I.setReg r v).setCell a w = (I.setCell a w).setReg r v := rfl

private theorem cellReg (I : Image) (r : Fin 15) (v a : Nat) :
    (I.setReg r v).cell a = I.cell a := rfl

private theorem kept (ops : List (Op bits)) {s t : State M} {I : Image}
    (old : Represents s I) (out : Represents t (eval ops I))
    (stable : ∀ r, r ∈ alive → some r ∉ ops.map Op.destination) :
    ∀ r, r ∈ alive → reg t r = reg s r := by
  intro r mem
  apply Fin.ext
  rw [out.1, RamLayoutStraight.eval_reg_eq _ _ _ (stable r mem), old.1]

private def vertexOps (wide : 2 < 2 ^ bits) : List (Op bits) :=
  [.constant 13 ⟨1, Nat.lt_trans (by decide : 1 < 2) wide⟩,
    .add 12 11 7, .store 12 7, .add 12 12 0, .store 12 13,
    .add 12 12 0, .subtract 10 0 13, .add 10 10 7, .store 12 10, .add 7 7 13]

private def vertexPhase (wide : 2 < 2 ^ bits) : Phase M :=
  RamLayoutStraight.phase (vertexOps wide)

set_option linter.unusedSimpArgs false in
private theorem run_vertex (wide : 2 < 2 ^ bits) (input : Input M) {s : State M}
    {B : Banks n (nodeCount n) workCap} (S : Scan.EdgeBank B)
    (root v : Fin n) (controls : Controls S root s) (idx : (reg s 7).val = v.val) :
    ∃ t, run (vertexPhase wide).code input 11 (Phase.initial s) = some ⟨t, 11⟩ ∧
      (reg t 7).val = v.val + 1 ∧ Controls S root t ∧ VertexRow B v t.data ∧
      (∀ a, a ≠ B.base + v.val → a ≠ B.mass + v.val → a ≠ B.tops + v.val →
        t.data[a]? = s.data[a]?) := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have base : I.reg 11 = B.base := controls.baseAt
  have count : I.reg 0 = n := controls.nAt
  have index : I.reg 7 = v.val := idx
  have bounds := B.fits
  have inRow := v.isLt
  have safe : Fits workCap (vertexOps wide) I := by
    simp (disch := decide) only [vertexOps, Fits, Op.fits, Op.eval, regSame, regOther,
      regCell, commuteWrite, Fin.val_mk, base, count, index, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (vertexOps wide) initial safe
  have cells (a : Nat) : (t.data[a]?).map Fin.val =
      (((I.setCell (B.base + v.val) v.val).setCell (B.mass + v.val) 1).setCell
        (B.tops + v.val) (leafId v).val).cell a := by
    rw [out.2]
    simp (disch := decide) only [eval, vertexOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, regCell, cellReg, commuteWrite, Fin.val_mk, base, count, index,
      Banks.mass, Banks.tops, leafId]
    have offset : B.base + v.val + n + n = B.base + n + n + v.val := by omega
    have offset' : B.base + v.val + n = B.base + n + v.val := by omega
    rw [offset, offset']
  have regs : ∀ r, r ∈ alive → reg t r = reg s r := kept (vertexOps wide) initial out (by
    intro r mem
    simp only [alive, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h | h | h | h <;> subst r <;> simp [vertexOps, Op.destination])
  refine ⟨t, ran, ?_, controls.keep regs, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [out.1]
    simp (disch := decide) only [eval, vertexOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, regCell, Fin.val_mk, base, count, index]
  · unfold atCell
    rw [cells]
    simp [Image.setCell, Banks.mass, Banks.tops] <;> (repeat first | rfl | omega | split)
  · unfold atCell
    rw [cells]
    simp [Image.setCell, Banks.mass, Banks.tops] <;> (repeat first | rfl | omega | split)
  · unfold atCell
    rw [cells]
    simp [Image.setCell]
  · intro j a0 a1 a2
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ e => Fin.ext e)
    rw [cells]
    simp only [Image.setCell, a0, a1, a2, ite_false]
    rfl

private def nodeOps (wide : 2 < 2 ^ bits) : List (Op bits) :=
  [.constant 13 ⟨1, Nat.lt_trans (by decide : 1 < 2) wide⟩,
    .add 12 11 0, .add 12 12 0, .add 12 12 0, .add 12 12 7, .store 12 7,
    .add 12 12 1, .store 12 5, .add 7 7 13]

private def nodePhase (wide : 2 < 2 ^ bits) : Phase M :=
  RamLayoutStraight.phase (nodeOps wide)

set_option linter.unusedSimpArgs false in
private theorem run_node (wide : 2 < 2 ^ bits) (input : Input M) {s : State M}
    {B : Banks n (nodeCount n) workCap} (S : Scan.EdgeBank B)
    (root : Fin n) (v : Fin (nodeCount n)) (controls : Controls S root s)
    (idx : (reg s 7).val = v.val) :
    ∃ t, run (nodePhase wide).code input 10 (Phase.initial s) = some ⟨t, 10⟩ ∧
      (reg t 7).val = v.val + 1 ∧ Controls S root t ∧ NodeRow B root v t.data ∧
      (∀ a, a ≠ B.links + v.val → a ≠ B.labels + v.val → t.data[a]? = s.data[a]?) := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have base : I.reg 11 = B.base := controls.baseAt
  have cn : I.reg 0 = n := controls.nAt
  have cm : I.reg 1 = nodeCount n := controls.mAt
  have rootId : I.reg 5 = root.val := controls.rootAt
  have index : I.reg 7 = v.val := idx
  have bounds := B.fits
  have inRow := v.isLt
  have safe : Fits workCap (nodeOps wide) I := by
    simp (disch := decide) only [nodeOps, Fits, Op.fits, Op.eval, regSame, regOther,
      regCell, commuteWrite, Fin.val_mk, base, cn, cm, rootId, index, true_and, and_true]
    omega
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (nodeOps wide) initial safe
  have cells (a : Nat) : (t.data[a]?).map Fin.val =
      ((I.setCell (B.links + v.val) v.val).setCell (B.labels + v.val) root.val).cell a := by
    rw [out.2]
    simp (disch := decide) only [eval, nodeOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, regCell, cellReg, commuteWrite, Fin.val_mk, base, cn, cm, rootId, index,
      Banks.mass, Banks.tops, Banks.links, Banks.labels]
    have offset : B.base + n + n + n + v.val + nodeCount n =
        B.base + n + n + n + nodeCount n + v.val := by omega
    rw [offset]
  have regs : ∀ r, r ∈ alive → reg t r = reg s r := kept (nodeOps wide) initial out (by
    intro r mem
    simp only [alive, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h | h | h | h <;> subst r <;> simp [nodeOps, Op.destination])
  refine ⟨t, ran, ?_, controls.keep regs, ⟨?_, ?_⟩, ?_⟩
  · rw [out.1]
    simp (disch := decide) only [eval, nodeOps, List.foldl_cons, List.foldl_nil, Op.eval,
      regSame, regOther, regCell, Fin.val_mk, base, cn, cm, index]
  · unfold atCell
    rw [cells]
    simp [Image.setCell, Banks.labels] <;> (repeat first | rfl | omega | split)
  · unfold atCell
    rw [cells]
    simp [Image.setCell]
  · intro j a0 a1
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ e => Fin.ext e)
    rw [cells]
    simp only [Image.setCell, a0, a1, ite_false]
    rfl

private def Outside (B : Banks n (nodeCount n) workCap) (a : Nat) : Prop :=
  a < B.base ∨ B.limit ≤ a

private def vertexLoop (wide : 2 < 2 ^ bits) : Phase M :=
  PaperB.RamForestProgram.CountLoop.phase (vertexPhase wide) 7 0

private theorem run_vertices (wide : 2 < 2 ^ bits) (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} (S : Scan.EdgeBank B)
    (root : Fin n) (controls : Controls S root s) (start : (reg s 7).val = 0) :
    ∃ t work, work ≤ 12 * n + 2 ∧
      run (vertexLoop wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Controls S root t ∧ (∀ v, VertexRow B v t.data) ∧
      (∀ a, Outside B a → t.data[a]? = s.data[a]?) := by
  let P (i : Nat) (a : State M) : Prop :=
    Controls S root a ∧ (reg a 7).val = i ∧
      (∀ v : Fin n, v.val < i → VertexRow B v a.data) ∧
      (∀ j, Outside B j → a.data[j]? = s.data[j]?)
  have loop : Invariant (vertexPhase wide) 7 0 input n 11 P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ regs mem h
      exact ⟨h.1.keep (fun r _ => regs r), by rw [regs, h.2.1],
        by rw [mem]; exact h.2.2.1, by rw [mem]; exact h.2.2.2⟩
    · intro _ _ inside h
      rwa [h.2.1, h.1.nAt]
    · intro _ h
      rw [h.2.1, h.1.nAt]
      exact Nat.le_refl _
    · intro i a inside h
      let v : Fin n := ⟨i, inside⟩
      obtain ⟨t, ran, next, controlsT, row, same⟩ := run_vertex wide input S root v h.1 h.2.1
      refine ⟨t, 11, Nat.le_refl _, ran, controlsT, next, ?_, ?_⟩
      · intro u before
        by_cases eq : u = v
        · simpa only [eq] using row
        have distinct : u.val ≠ i := fun e => eq (Fin.ext e)
        have uBound := u.isLt
        have preserved (j : Nat) (member : j = B.base + u.val ∨ j = B.mass + u.val ∨
            j = B.tops + u.val) : t.data[j]? = a.data[j]? := by
          apply same
          all_goals unfold Banks.tops Banks.mass at *; omega
        obtain ⟨p, m, top⟩ := h.2.2.1 u (by omega)
        constructor
        · unfold atCell at *; rwa [preserved _ (Or.inl rfl)]
        · unfold atCell at *; rwa [preserved _ (Or.inr (Or.inl rfl))]
        · unfold atCell at *; rwa [preserved _ (Or.inr (Or.inr rfl))]
      · intro j outside
        have preserved := h.2.2.2 j outside
        unfold Outside Banks.limit Banks.labels Banks.links Banks.tops Banks.mass at outside
        exact (same j (by omega) (by unfold Banks.mass; omega)
          (by unfold Banks.tops Banks.mass; omega)).trans preserved
  obtain ⟨t, work, _, cost, ran, _, _, h⟩ :=
    PaperB.RamForestProgram.CountLoop.run_phase loop s
      ⟨controls, start, fun _ impossible => (Nat.not_lt_zero _ impossible).elim, fun _ _ => rfl⟩
  exact ⟨t, work, cost, ran, h.1, fun v => h.2.2.1 v v.isLt, h.2.2.2⟩

private def nodeLoop (wide : 2 < 2 ^ bits) : Phase M :=
  PaperB.RamForestProgram.CountLoop.phase (nodePhase wide) 7 1

private theorem run_nodes (wide : 2 < 2 ^ bits) (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} (S : Scan.EdgeBank B)
    (root : Fin n) (controls : Controls S root s) (start : (reg s 7).val = 0) :
    ∃ t work, work ≤ 11 * nodeCount n + 2 ∧
      run (nodeLoop wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      Controls S root t ∧ (∀ v, NodeRow B root v t.data) ∧
      (∀ a, a < B.links ∨ B.limit ≤ a → t.data[a]? = s.data[a]?) := by
  let P (i : Nat) (a : State M) : Prop :=
    Controls S root a ∧ (reg a 7).val = i ∧
      (∀ v : Fin (nodeCount n), v.val < i → NodeRow B root v a.data) ∧
      (∀ j, j < B.links ∨ B.limit ≤ j → a.data[j]? = s.data[j]?)
  have loop : Invariant (nodePhase wide) 7 1 input (nodeCount n) 10 P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ regs mem h
      exact ⟨h.1.keep (fun r _ => regs r), by rw [regs, h.2.1],
        by rw [mem]; exact h.2.2.1, by rw [mem]; exact h.2.2.2⟩
    · intro _ _ inside h
      rwa [h.2.1, h.1.mAt]
    · intro _ h
      rw [h.2.1, h.1.mAt]
      exact Nat.le_refl _
    · intro i a inside h
      let v : Fin (nodeCount n) := ⟨i, inside⟩
      obtain ⟨t, ran, next, controlsT, row, same⟩ := run_node wide input S root v h.1 h.2.1
      refine ⟨t, 10, Nat.le_refl _, ran, controlsT, next, ?_, ?_⟩
      · intro u before
        by_cases eq : u = v
        · simpa only [eq] using row
        have distinct : u.val ≠ i := fun e => eq (Fin.ext e)
        have uBound := u.isLt
        have preserved (j : Nat) (member : j = B.links + u.val ∨ j = B.labels + u.val) :
            t.data[j]? = a.data[j]? := by
          apply same
          all_goals unfold Banks.labels at *; omega
        obtain ⟨p, label⟩ := h.2.2.1 u (by omega)
        constructor
        · unfold atCell at *; rwa [preserved _ (Or.inl rfl)]
        · unfold atCell at *; rwa [preserved _ (Or.inr rfl)]
      · intro j outside
        have preserved := h.2.2.2 j outside
        unfold Banks.limit Banks.labels at outside
        exact (same j (by omega) (by unfold Banks.labels; omega)).trans preserved
  obtain ⟨t, work, _, cost, ran, _, _, h⟩ :=
    PaperB.RamForestProgram.CountLoop.run_phase loop s
      ⟨controls, start, fun _ impossible => (Nat.not_lt_zero _ impossible).elim, fun _ _ => rfl⟩
  exact ⟨t, work, cost, ran, h.1, fun v => h.2.2.1 v v.isLt, h.2.2.2⟩

private def resetOps : List (Op bits) := [.constant 7 ⟨0, Nat.two_pow_pos bits⟩]

private def reset : Phase M := RamLayoutStraight.phase resetOps

private theorem run_reset (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} (S : Scan.EdgeBank B)
    (root : Fin n) (controls : Controls S root s) :
    ∃ t, run reset.code input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      Controls S root t ∧ (reg t 7).val = 0 ∧ t.data = s.data := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s resetOps initial (by simp [resetOps, Fits, Op.fits])
  refine ⟨t, ran, controls.keep (kept resetOps initial out ?_), out.1 7, ?_⟩
  · intro r mem
    simp only [alive, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h | h | h | h <;> subst r <;> simp [resetOps, Op.destination]
  · apply Array.ext_getElem?
    intro a
    exact Option.map_injective (f := (Fin.val : Word bits → Nat))
      (fun _ _ eq => Fin.ext eq) (out.2 a)

private def finishOps (wide : 2 < 2 ^ bits) : List (Op bits) :=
  [.constant 5 ⟨0, Nat.two_pow_pos bits⟩, .constant 13 ⟨1, Nat.lt_trans (by decide : 1 < 2) wide⟩, .subtract 4 0 13]

private def finish (wide : 2 < 2 ^ bits) : Phase M := RamLayoutStraight.phase (finishOps wide)

private theorem run_finish (wide : 2 < 2 ^ bits) (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} (S : Scan.EdgeBank B)
    (root : Fin n) (controls : Controls S root s) :
    ∃ t, run (finish wide).code input 4 (Phase.initial s) = some ⟨t, 4⟩ ∧
      Scan.Cursor S 0 t ∧ t.data = s.data := by
  let I := image s
  have initial : Represents s I := ⟨fun _ => rfl, fun _ => rfl⟩
  have safe : Fits workCap (finishOps wide) I := by
    simp (disch := decide) [finishOps, Fits, Op.fits, Op.eval, Image.setReg]
    change 1 ≤ (reg s 0).val
    rw [controls.nAt]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le root.val)) root.isLt
  obtain ⟨t, _, ran, _, _, out⟩ := RamLayoutStraight.run_phase input s (finishOps wide) initial safe
  refine ⟨t, ran, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (out.1 0).trans controls.nAt
  · exact (out.1 1).trans controls.mAt
  · exact (out.1 11).trans controls.baseAt
  · rw [out.1]
    change (reg s 0).val - 1 = n - 1 - 0
    rw [controls.nAt, Nat.sub_zero]
  · exact out.1 5
  · rw [out.1]
    change (reg s 14).val = S.base + 2 * 0
    simpa using controls.edgeAt
  · apply Array.ext_getElem?
    intro a
    exact Option.map_injective (f := (Fin.val : Word bits → Nat))
      (fun _ _ eq => Fin.ext eq) (out.2 a)

private def phases (wide : 2 < 2 ^ bits) : List (Phase M) :=
  [reset, vertexLoop wide, reset, nodeLoop wide, finish wide, Scan.scanPhase wide]

def reconstructPhase (wide : 2 < 2 ^ bits) : Phase M := pipelinePhase (phases wide)

/-- Initialize the union columns and consume the sorted source bank
on one execution. The returned reconstruction tree has the same
parents and edge labels as the weighted array sweep. -/
theorem run_reconstruct (wide : 2 < 2 ^ bits) (input : Input M) (s : State M)
    {B : Banks n (nodeCount n) workCap} (S : Scan.EdgeBank B)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) (O : Order root)
    (controls : Controls S root s) (edges : Scan.EdgeWords S parent O s.data) :
    ∃ t work states,
      work ≤ 12 * n + 11 * nodeCount n + (12 * (n.log2 + 1) + 61) * (n - 1) + 15 ∧
      run (reconstructPhase wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (reconstructPhase wide).code input (Phase.initial s)
        states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      Scan.Cursor S (n-1) t ∧ Columns B (final parent O) t.data ∧
      (∀ a, a < B.base ∨ B.limit ≤ a → t.data[a]? = s.data[a]?) := by
  obtain ⟨a, ra, ca, za, ma⟩ := run_reset input s S root controls
  obtain ⟨b, wb, cb, rb, bc, verts, mb⟩ := run_vertices wide input a S root ca za
  obtain ⟨c, rc, cc, zc, mc⟩ := run_reset input b S root bc
  obtain ⟨d, wd, cd, rd, dc, nodes, md⟩ := run_nodes wide input c S root cc zc
  obtain ⟨e, re, ec, me⟩ := run_finish wide input d S root dc
  have keep (j : Nat) (outside : Outside B j) : e.data[j]? = s.data[j]? := by
    have inFrame : j < B.links ∨ B.limit ≤ j := by
      unfold Outside at outside
      unfold Banks.links Banks.tops Banks.mass
      omega
    rw [me, md j inFrame, mc, mb j outside, ma]
  have init (v : Fin n) : VertexRow B v e.data := by
    obtain ⟨pa, sz, top⟩ := verts v
    have fit := v.isLt
    have row (j : Nat) (before : j < B.links) : e.data[j]? = b.data[j]? := by
      rw [me, md j (Or.inl before), mc]
    constructor
    · unfold atCell at *; rwa [row _ (by unfold Banks.links Banks.tops Banks.mass; omega)]
    · unfold atCell at *; rwa [row _ (by unfold Banks.links Banks.tops Banks.mass; omega)]
    · unfold atCell at *; rwa [row _ (by unfold Banks.links Banks.tops Banks.mass; omega)]
  have ready : Columns B (sweep parent O 0).1 e.data := by
    change Columns B (MergeState.initial leafId root) e.data
    exact ⟨fun v => by simpa [MergeState.initial, Forest.singleton, Forest.parent] using (init v).parent,
      fun v => by simpa [MergeState.initial, Forest.singleton, Forest.massAt] using (init v).size,
      fun v => by simpa [MergeState.initial, MergeState.getRoot] using (init v).head,
      fun v => by simpa [me, MergeState.initial, MergeState.link] using (nodes v).parent,
      fun v => by simpa [me, MergeState.initial, MergeState.label] using (nodes v).label⟩
  have src : Scan.EdgeWords S parent O e.data := by
    intro i
    have fit := i.isLt
    have sep := S.before
    have before : S.row i.val + 1 < B.base := by unfold Scan.EdgeBank.row; omega
    unfold atCell
    rw [keep _ (Or.inl (by omega)), keep _ (Or.inl before)]
    exact edges i
  obtain ⟨f, wf, _, cf, rf, _, _, cursor, cols, mf⟩ := Scan.run_scan wide input e S T O ec src ready
  have exec : PhasesRun input (phases wide) s (Phase.initial f)
      (2 + (wb + (2 + (wd + (4 + (wf + 1)))))) :=
    .cons ra (.cons rb (.cons rc (.cons rd (.cons re (.cons rf .nil)))))
  obtain ⟨t, states, regs, mem, ran, trace, peak⟩ := run_pipeline exec
  simp only [← pipelinePhase_code] at ran trace
  refine ⟨t, _, states, by omega, ran, trace, peak, cursor.carry (MicroTableBuild.linked_register_eq regs), ?_, ?_⟩
  · rw [mem, Phase.initial_data]
    exact cols
  · intro j outside
    rw [mem, Phase.initial_data, mf j outside, keep j outside]

end PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.Init
