module

public import V14GlobalBuilderImage
public import V14UniformBuild
public import V14PackedQuery

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14UniformConcrete

open OracleContract OracleContractV14
open RamProgram RamProgram.PackedROM
open RamV14UniformBuild (observe observeRaw observe_of_image charge)
open RamV14PackedQuery (packedQueryROM observeCharged observeCharged_of_success)
open RamV14GlobalTags
open RamV14ProgramTags (resolve_ROM)

def observeBuilder (g : Digraph) (r : Fin g.vertexCount) :
    Option (BuildObservation (wordBits oracleWordSlackV14 g.vertexCount g.arcCount)) :=
  observe builderROM (Nat.le_refl 21) 64 (storageWords packedQueryROM) g r

def observeQuery (I : WordIndex) (F : FailureSet I.vertices) (t : Fin I.vertices) :
    Option QueryObservation :=
  if h : 21 ≤ I.bits then
    (observeCharged I h F t).map fun q => ⟨q.answer, q.operations⟩
  else none

/-- Link the resident code to the existing proof of observational behavior,
including the stated additional charge for the fixed records and preparation.
The size hypothesis is a proof about the fixed image, independent of any graph. -/
theorem observeBuilder_refines (fits : globalTagged.size < 2 ^ 21)
    (g : Digraph) (r : Fin g.vertexCount)
    {b : BuildObservation (wordBits oracleWordSlackV14 g.vertexCount g.arcCount)}
    (baseline : executeBuilderV14 referenceBuilder g r = some b) :
    observeBuilder g r =
      some (charge 64 (220 + templateStorageWords builderROM + storageWords packedQueryROM) b) := by
  let n := g.vertexCount
  let m := g.arcCount
  have image (p : Parameters (wordBits oracleWordSlackV14 n m))
      (a : p.filteredArena.val = RamV14GlobalPack.filtBaseV14 n m)
      (k : p.treePointer.val = RamV14GlobalPack.gtPtrSlotV14 n m)
      (c : p.ownerCapacity.val = masterWorkCapV14 n m / 64) :
      builderROM.map (TemplateRow.resolve (width_fits n m) p) = pack (referenceBuilder n m) := by
    unfold builderROM
    rw [resolve_ROM (width_fits n m) p (by decide : 16 ≤ 2 ^ 21) globalTagged fits,
      exec_globalTagged n m p a k c]
  let romWidth := width_fits n m
  have coreFits (p : Parameters (wordBits oracleWordSlackV14 n m))
      (a : p.filteredArena.val = RamV14GlobalPack.filtBaseV14 n m)
      (k : p.treePointer.val = RamV14GlobalPack.gtPtrSlotV14 n m)
      (c : p.ownerCapacity.val = masterWorkCapV14 n m / 64) :
      (referenceBuilder n m).size < 2 ^ wordBits oracleWordSlackV14 n m := by
    have same := congrArg (fun code : Array (Instr (wordBits oracleWordSlackV14 n m) 16) => code.size)
      (exec_globalTagged n m p a k c)
    erw [Array.size_map] at same
    rw [← same]
    exact Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) romWidth)
  have hWork := masterWorkCapV14_lt n m
  let p : Parameters (wordBits oracleWordSlackV14 n m) :=
    ⟨⟨RamV14GlobalPack.filtBaseV14 n m, (by unfold RamV14GlobalPack.filtBaseV14; rw [← RamV14GlobalPack.prefixCapV14]; exact RamV14GlobalPack.prefixCapV14_lt n m)⟩,
      ⟨RamV14GlobalPack.gtPtrSlotV14 n m, by
        exact oracle_v14_slack_linear_fits n m 520 _ (by decide)
          (by unfold RamV14GlobalPack.gtPtrSlotV14; omega)⟩,
      ⟨masterWorkCapV14 n m / 64, by omega⟩⟩
  exact observe_of_image builderROM (Nat.le_refl 21) referenceBuilder 64 (storageWords packedQueryROM)
    g r (coreFits p rfl rfl rfl) image baseline


abbrev BuildObserver :=
  ∀ (g : Digraph), (r : Fin g.vertexCount) →
    Option (BuildObservation (wordBits oracleWordSlackV14 g.vertexCount g.arcCount))

abbrev QueryObserver :=
  ∀ (I : WordIndex), FailureSet I.vertices → Fin I.vertices → Option QueryObservation

def observerInterface (build : BuildObserver) (query : QueryObserver) : CandidateInterface oracleWordSlackV14 where
  BuildProgram := Unit
  QueryProgram := Unit
  observeBuild := fun () g r => build g r
  observeQuery := fun () I F t => query I F t

def uniformInterface : CandidateInterface oracleWordSlackV14 := observerInterface observeBuilder observeQuery

private theorem addToMultiple (base extra size : Nat) (positive : 1 ≤ size) :
    base * size + extra ≤ (base + extra) * size := by
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right extra positive) _

private theorem mulAddBound (a b c size : Nat) (positive : 1 ≤ size) :
    a * (b * size + c) ≤ (a * (b + c)) * size := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left a (addToMultiple b c size positive)

private theorem transferContract (oldBuild build : BuildObserver) (oldQuery newQuery : QueryObserver)
    (totalROM : Nat) (original : OracleContractV14 (observerInterface oldBuild oldQuery))
    (buildTransfer : ∀ (g : Digraph) (r : Fin g.vertexCount) {b},
      oldBuild g r = some b → build g r = some (charge 64 totalROM b))
    (queryTransfer : ∀ (I : WordIndex), 21 ≤ I.bits → ∀ (F : FailureSet I.vertices) (t : Fin I.vertices) {q},
      oldQuery I F t = some q → newQuery I F t = some ⟨q.answer, 64 * q.operations + 1⟩) :
    OracleContractV14 (observerInterface build newQuery) := by
  obtain ⟨_, _, C, _, old⟩ := original
  let C' := 64 * (C + 108) + (C + totalROM + 64) + (64 * C + 1)
  have workLe : 64 * (C + 108) ≤ C' := by unfold C'; omega
  have liveLe : C + totalROM + 64 ≤ C' := by unfold C'; omega
  have keepLe : C + totalROM ≤ C' := by omega
  have queryLe : 64 * C + 1 ≤ C' := by unfold C'; omega
  refine ⟨(), (), C', by omega, ?_⟩
  intro g r reducible
  obtain ⟨b, built, work, live, keep, retained, query⟩ := old g r reducible
  have nPos : 1 ≤ g.vertexCount := by have := r.isLt; omega
  have sizePos : 1 ≤ g.vertexCount + g.arcCount := by omega
  have workPos : 1 ≤ (g.vertexCount + g.arcCount) * L g.vertexCount :=
    Nat.mul_pos sizePos (one_le_L g.vertexCount)
  have measured := buildTransfer g r built
  have bounds := RamV14UniformBuild.charge_bounds 64 totalROM b _ _ _ work live retained
  refine ⟨charge 64 totalROM b, measured, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_trans bounds.1 (Nat.le_trans (mulAddBound 64 C 108 _ workPos)
      (Nat.mul_le_mul_right _ workLe))
  · rw [Nat.add_assoc] at bounds
    exact Nat.le_trans bounds.2.1 (Nat.le_trans (addToMultiple C (totalROM + 64) _ sizePos)
      (Nat.mul_le_mul_right _ (by omega)))
  · change b.words.size ≤ b.retainedWords + totalROM
    omega
  · exact Nat.le_trans bounds.2.2 (Nat.le_trans (addToMultiple C totalROM _ nPos)
      (Nat.mul_le_mul_right _ keepLe))
  · intro F t
    obtain ⟨q, ran, cost, answer⟩ := query F t
    have width : 21 ≤ (b.index g.vertexCount).bits := width_fits g.vertexCount g.arcCount
    have condition := queryTransfer (b.index g.vertexCount) width F t ran
    have h := Nat.add_le_add_right (Nat.mul_le_mul_left 64 cost) 1
    exact ⟨⟨q.answer, 64 * q.operations + 1⟩, condition, Nat.le_trans h queryLe, answer⟩

open RamV14QueryDispatch (v14QueryCode)
open StaticLookup.RamOwnerUniformVM (uniformOwnerLookup)

private theorem observeQuery_refines (I : WordIndex) (width : 21 ≤ I.bits)
    (F : FailureSet I.vertices) (t : Fin I.vertices) {q : QueryObservation}
    (ran : executeQueryV14 (v14QueryCode uniformOwnerLookup) I F t = some q) :
    observeQuery I F t = some ⟨q.answer, 64 * q.operations + 1⟩ := by
  unfold observeQuery
  rw [dite_eq_left width]
  rw [RamV14PackedQuery.observeCharged, RamV14PackedQuery.observePacked_execution_eq, ran]
  rfl

/-- Observable correctness and charged asymptotic bounds with the
single address-fit obligation for the fixed ROM kept explicit. -/
theorem chargedContract_of_size (fits : globalTagged.size < 2 ^ 21) :
    OracleContractV14 uniformInterface :=
  transferContract (executeBuilderV14 referenceBuilder) observeBuilder
    (executeQueryV14 (v14QueryCode uniformOwnerLookup)) observeQuery
    (220 + templateStorageWords builderROM + storageWords packedQueryROM)
    StaticLookup.RamOwnerFamilyLoop.theorem11
    (fun g r _ baseline => observeBuilder_refines fits g r baseline)
    (fun I width F t _ baseline => observeQuery_refines I width F t baseline)

end PaperB.RamV14UniformConcrete

#print axioms PaperB.RamV14UniformConcrete.observeBuilder_refines

#print axioms PaperB.RamV14UniformConcrete.chargedContract_of_size
