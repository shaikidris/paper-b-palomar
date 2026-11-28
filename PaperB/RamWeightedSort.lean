module

public import PaperB.WeightedOrder
public import PaperB.RamLadderOffer

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Reconstruction.WeightedSort

open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open PaperB.RamForestProgram.RawBuild
open PaperB.RamForestProgram.DictSort (sortPhase run_sortPhase)
open RamLadder (atCell)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The existing merge pass only uses the bank dimensions. Use its
zero-arc layout, with four coordinate arrays for the sort keys. -/
private def dimensions (root : Fin n) : LabelledQuotient where
  origVertexCount := n
  vertexCount := n
  root := root
  adj := Array.replicate n []
  adj_size := by simp

private theorem noArcs (root : Fin n) : (dimensions root).arcCount = 0 := by
  change listLengthSum (Array.replicate n ([] : List (QuotientArc n n))).toList = 0
  rw [Array.toList_replicate]
  suffices all : ∀ k, listLengthSum (List.replicate k ([] : List (QuotientArc n n))) = 0 from all n
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simpa [listLengthSum] using ih

structure Ready (root : Fin n) (reverse : Bool) (bound : Nat) (weight : Fin n → Nat)
    (s : State M) : Prop where
  zero : (reg s 7).val = 0
  one : (reg s 5).val = 1
  size : (reg s 10).val = n - 1
  first : (reg s 14).val = candFstABase n 0
  second : (reg s 1).val = candSndABase n 0
  spareFirst : atCell s.data 3 (candFstBBase n 0)
  spareSecond : atCell s.data 4 (candSndBBase n 0)
  keys : ∀ i : Fin (n-1),
    let key := (WeightedOrder.keys root reverse bound weight)[i.val]'(by
      rw [WeightedOrder.length_keys]; exact i.isLt)
    atCell s.data (candFstABase n 0 + i.val) key.1 ∧
    atCell s.data (candSndABase n 0 + i.val) key.2

/-- The actual sorter orders both directions with the same program.
The rank used in the weighted LCA proof comes from this sorted bank. -/
theorem run_encoded (wide : 8 ≤ 2 ^ bits) (input : Input M) (s : State M)
    {root : Fin n} {reverse : Bool} {bound : Nat} {weight : Fin n → Nat}
    (room : rawWorkCap n 0 ≤ workCap) (ready : Ready root reverse bound weight s) :
    ∃ t work states, work ≤ (51*n+11)*OracleContract.L n + 9 ∧
      RamProgram.run (sortPhase hi hw wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (sortPhase hi hw wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (reg t 1).val = candSndABase n 0 ∧ (reg t 10).val = n - 1 ∧
      (∃ xs, ∃ valid : WeightedOrder.Sorted root reverse bound weight xs,
        ∀ i : Fin (n-1), atCell t.data (candSndABase n 0 + i.val) (valid.order.edge i).val) ∧
      (∀ j, j < 6 ∨ (orderBase n 0 ≤ j ∧ j < candFstABase n 0) ∨ dictBase n 0 ≤ j →
        t.data[j]? = s.data[j]?) := by
  let H := dimensions root
  have arcs : H.arcCount = 0 := noArcs root
  have vertices : H.vertexCount = n := rfl
  let keys := WeightedOrder.keys root reverse bound weight
  have len : keys.length = n - 1 := WeightedOrder.length_keys _ _ _ _
  have encoded (i : Fin keys.length) :
      atCell s.data (candFstABase n 0 + i.val) (keys[i.val]'i.isLt).1 ∧
      atCell s.data (candSndABase n 0 + i.val) (keys[i.val]'i.isLt).2 :=
    ready.keys (i.cast len)
  obtain ⟨xs, t, work, charge, steps, pc, _, _, count, _, second, _, _, eqLen, sorted, support, rows, frame⟩ :=
    run_sortPhase (H := H) (xs := keys) wide input (by simpa only [vertices, arcs] using room)
      (by rw [vertices, len]; omega) s ready.zero ready.one (by rw [len]; exact ready.size)
      (by rw [vertices, arcs]; exact ready.first)
      (by rw [vertices, arcs]; exact ready.second)
      (by rw [vertices, arcs]; exact ready.spareFirst)
      (by rw [vertices, arcs]; exact ready.spareSecond)
      (fun i => by rw [vertices, arcs]; exact encoded i)
  have atHalt : (sortPhase hi hw wide).code[t.pc]? = some .halt := by
    have last : t.pc = (sortPhase hi hw wide).haltPC := pc
    rw [last]
    exact (sortPhase hi hw wide).haltAt
  have exec := steps.halts (step_halt_at atHalt)
  obtain ⟨states, trace⟩ := run_has_successfulTrace exec
  have valid : WeightedOrder.Sorted root reverse bound weight xs := ⟨eqLen.trans len, support, sorted⟩
  refine ⟨t, work + 1, states, ?_, exec, trace, trace.peak_eq, ?_, ?_, ⟨xs, valid, ?_⟩, ?_⟩
  · rw [vertices] at charge
    omega
  · rw [vertices, arcs] at second; exact second
  · rw [len] at count; exact count
  · intro i
    rw [valid.edge_read]
    simpa only [vertices, arcs, atCell, Fin.val_cast] using (rows (i.cast valid.length.symm)).2
  · simpa only [vertices, arcs] using frame

end PaperB.StaticLookup.Reconstruction.WeightedSort
