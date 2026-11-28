module

public import PaperB.EndpointDropPath
public import PaperB.RamDropSlotSelect
public import PaperB.PackedDropChildren

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamDropSlots

open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image)
open RamEndpointRows (Banks)
open RamCanonicalDrops (Numbering PackedDrops)

variable {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F}
variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw
local notation "G" => buildProperLossForest H rank

def SideResult (D : Numbering H rank F valid) (e : Fin F.size) (s : Fin H.vertexCount)
    (U : CutPair H) (old result : Nat) : Prop :=
  (¬ EndpointDrop G s (D.image e) ∧ result = old) ∨
  (EndpointDrop G s (D.image e) ∧
    ((s = U.fst ∧ result = (Occurrence.Site.drop e 0).id.val) ∨
     (s = U.snd ∧ result = (Occurrence.Site.drop e 1).id.val)))

private theorem routeEndpoint (D : Numbering H rank F valid) (e : Fin F.size)
    {A U : CutPair H} (parentKey : (G).nodeKey? ((G).parent (D.image e)) = some U)
    {s : Fin H.vertexCount} (inStart : A.Mem s) (choose : Fin H.vertexCount → Prop)
    [DecidablePred choose] (select : ∀ t, A.Mem t → (choose t ↔ t = s))
    (cut old dl dr : Nat)
    (left : dl ≤ cut ↔ A.Mem U.fst ∧ ¬ Carries G U.fst (D.image e))
    (right : dr ≤ cut ↔ A.Mem U.snd ∧ ¬ Carries G U.snd (D.image e)) :
    SideResult D e s U old
      (if dr ≤ cut ∧ choose U.snd then (Occurrence.Site.drop e 1).id.val
       else if dl ≤ cut ∧ choose U.fst then (Occurrence.Site.drop e 0).id.val else old) := by
  have present : Carries G s ((G).parent (D.image e)) ↔ U.Mem s := by simp [Carries, parentKey]
  have lo : dl ≤ cut ∧ choose U.fst ↔ s = U.fst ∧ EndpointDrop G s (D.image e) := by
    constructor
    · rintro ⟨passes, selected⟩
      obtain ⟨mem, absent⟩ := left.mp passes
      have eq := (select U.fst mem).mp selected
      subst s
      exact ⟨rfl, present.mpr (Or.inl rfl), absent⟩
    · rintro ⟨rfl, _, gone⟩
      exact ⟨left.mpr ⟨inStart, gone⟩, (select U.fst inStart).mpr rfl⟩
  have up : dr ≤ cut ∧ choose U.snd ↔ s = U.snd ∧ EndpointDrop G s (D.image e) := by
    constructor
    · rintro ⟨passes, selected⟩
      obtain ⟨mem, absent⟩ := right.mp passes
      have eq := (select U.snd mem).mp selected
      subst s
      exact ⟨rfl, present.mpr (Or.inr rfl), absent⟩
    · rintro ⟨rfl, _, gone⟩
      exact ⟨right.mpr ⟨inStart, gone⟩, (select U.snd inStart).mpr rfl⟩
  by_cases second : dr ≤ cut ∧ choose U.snd
  · rw [ite_eq_left second]
    obtain ⟨eq, drop⟩ := up.mp second
    exact Or.inr ⟨drop, Or.inr ⟨eq, rfl⟩⟩
  · rw [ite_eq_right second]
    by_cases first : dl ≤ cut ∧ choose U.fst
    · rw [ite_eq_left first]
      obtain ⟨eq, drop⟩ := lo.mp first
      exact Or.inr ⟨drop, Or.inl ⟨eq, rfl⟩⟩
    · rw [ite_eq_right first]
      refine Or.inl ⟨?_, rfl⟩
      intro h
      rcases present.mp h.1 with l | r
      · exact first (lo.mpr ⟨l, h⟩)
      · exact second (up.mpr ⟨r, h⟩)

/-- A reported edge updates exactly the starting endpoints it loses.
Both output slots can be updated by the same edge, with distinct leaf IDs. -/
theorem run_nativeEdge (D : Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    (wide : 3 < 2^bits) (word : workCap < 2^bits) (input : Input M) (s : State M)
    (B : Banks F.size workCap) (keyFit : H.vertexCount < 2^bits) (sitesFit : 4*F.size+1 ≤ 2^bits)
    (tables : KeyColumns D B s.data) (rows : PackedDrops D B s.data)
    (a c e : Fin F.size) {A U : CutPair H}
    (startKey : (G).nodeKey? (D.image a) = some A)
    (parentKey : (G).nodeKey? ((G).parent (D.image e)) = some U)
    (path : IsForestAncestor (_root_.EX24.PreStep.boundedJumpParent valid) a c)
    (hit : OnDownPath (_root_.EX24.PreStep.boundedJumpParent valid) a c e)
    (seen : (image s).reg 0 = e.val)
    (pivot : (image s).reg 2 = A.snd.val+1) (threshold : (image s).reg 3 = F.depthOf a.val)
    (rb : (image s).reg 4 = B.records) (lb : (image s).reg 5 = B.left)
    (sb : (image s).reg 6 = B.right) (db : (image s).reg 7 = B.rows) :
    ∃ t work, work ≤ 41 ∧
      run (applyEdge (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      t.data = s.data ∧ (∀ r : Fin 15, 1 ≤ r.val → r.val ≤ 7 → (image t).reg r = (image s).reg r) ∧
      SideResult D e A.fst U ((image s).reg 8) ((image t).reg 8) ∧
      SideResult D e A.snd U ((image s).reg 9) ((image t).reg 9) := by
  have order : A.fst.val < A.snd.val :=
    buildProperLossForest_realKeys_canonical H rank A (nodeKeyOfList?_mem startKey)
  let p := _root_.EX24.PreStep.boundedJumpParent valid e
  have key : D.key p.val = some U := by rw [D.key_val, D.parent]; exact parentKey
  have firstCode : D.left (F.parentOf e.val) = U.fst.val+1 := by
    change D.left p.val = _
    rw [Numbering.left, key]
    rfl
  have secondCode : D.right (F.parentOf e.val)+1 = U.snd.val+1 := by
    change D.right p.val+1 = _
    rw [Numbering.right, key]
    rfl
  obtain ⟨left, right⟩ := D.drop_slots_qualify rankArc flat startKey parentKey path hit
  obtain ⟨t, work, bound, ran, mem, stable, lowerOut, upperOut⟩ :=
    run_applyEdge D wide word input s B keyFit sitesFit tables rows e seen rb lb sb db
  have isLeft (x : Fin H.vertexCount) (mem : A.Mem x) :
      x.val+1 < A.snd.val+1 ↔ x = A.fst := by
    rcases mem with rfl | rfl
    · simp [show A.fst.val+1 < A.snd.val+1 by omega]
    · simp [A.ne.symm]
  have isRight (x : Fin H.vertexCount) (mem : A.Mem x) :
      A.snd.val+1 ≤ x.val+1 ↔ x = A.snd := by
    rcases mem with rfl | rfl
    · simp [show ¬ A.snd.val+1 ≤ A.fst.val+1 by omega, A.ne]
    · simp
  have leaf : (Occurrence.Site.drop e 0).id.val+1 = (Occurrence.Site.drop e 1).id.val := rfl
  refine ⟨t, work, bound, ran, mem, stable, ?_, ?_⟩
  · rw [lowerOut, pivot, threshold, firstCode, secondCode, leaf]
    exact routeEndpoint D e parentKey (Or.inl rfl) (fun x => x.val+1 < A.snd.val+1)
      isLeft _ _ _ _ left right
  · rw [upperOut, pivot, threshold, firstCode, secondCode, leaf]
    exact routeEndpoint D e parentKey (Or.inr rfl) (fun x => A.snd.val+1 ≤ x.val+1)
      isRight _ _ _ _ left right

end PaperB.StaticLookup.RamDropSlots
