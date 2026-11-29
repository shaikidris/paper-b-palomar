module

public import V14ResidentOracle
public import V14UniformBounds

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14ResidentOracle

open OracleContract OracleContractV14
open RamProgram RamProgram.PackedROM RamV14ROMBanks
open RamV14PackedQuery (observePacked observeCharged packedQueryROM residentQuerySize)
open RamV14PackedPreparation (preparationROM preparationStorage)
open RamV14UniformConcrete (observerInterface chargedContract uniformInterface)
open RamV14GlobalTags (builderROM builderROM_fit)
open RamV14UniformBuild (width_fits)

private def program : ProgramImage :=
  ⟨banks preparationROM, builderBanks builderROM, banks packedQueryROM⟩

private theorem banksFit_of_rows (rom : Array (Row 21)) (h : rom.size < 2 ^ 21) :
    BanksFit (banks rom) := by
  simpa only [BanksFit, banks, Array.size_map, and_self] using h

private theorem queryFit : packedQueryROM.size < 2 ^ 21 := by
  simpa only [RamV14PackedQuery.packedQueryROM, pack, Array.size_map] using
    Nat.lt_of_le_of_lt residentQuerySize (by decide : 400000 < 2 ^ 21)

attribute [local irreducible] packedQueryROM preparationROM builderROM

private theorem programFits : program.addressable :=
  ⟨banksFit_of_rows _ (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))
        (Nat.le_of_eq preparationStorage)) (by decide : 220 < 2 ^ 21)),
    banksFit_of_rows _ (by simpa only [Array.size_map] using builderROM_fit),
    by simpa only [program, builderBanks, Array.size_map] using builderROM_fit,
    banksFit_of_rows _ queryFit⟩

private theorem count_of_banks (p : Array (Row 21)) (b : Array (TemplateRow 21))
    (q : Array (Row 21)) :
    (⟨banks p, builderBanks b, banks q⟩ : ProgramImage).wordCount =
      PackedROM.storageWords p + templateStorageWords b + PackedROM.storageWords q :=
  by
    change (banks p).wordCount + ((builderBanks b).wordCount + 3) + (banks q).wordCount = _
    rw [builderWords, bankWordCount, bankWordCount]

private theorem programWords :
    program.wordCount = 220 + templateStorageWords builderROM + PackedROM.storageWords packedQueryROM :=
  (count_of_banks preparationROM builderROM packedQueryROM).trans
    (congrArg (fun n => n + templateStorageWords builderROM + PackedROM.storageWords packedQueryROM)
      preparationStorage)

private theorem buildRefines (g : Digraph) (r : Fin g.vertexCount)
    {b : BuildObservation (wordBits oracleWordSlackV14 g.vertexCount g.arcCount)}
    (ok : RamV14UniformConcrete.observeBuilder g r = some b) :
    ∃ b', program.build g r = some b' ∧ b'.words = b.words ∧
      b'.operations ≤ b.operations ∧ b'.peakLiveWords = b.peakLiveWords ∧
      b'.retainedWords = b.retainedWords := by
  unfold RamV14UniformConcrete.observeBuilder RamV14UniformBuild.observe RamV14UniformBuild.observeRaw at ok
  have h := RamV14MeteredBuild.observeMeteredInput_refines _ _ _ _ _ _ _ ok
  unfold ProgramImage.build ProgramImage.buildRaw
  rw [programWords, ← preparationStorage]
  exact h

private theorem queryRefines (I : WordIndex) (width : 21 ≤ I.bits)
    (F : FailureSet I.vertices) (t : Fin I.vertices) {q : QueryObservation}
    (ok : RamV14UniformConcrete.observeQuery I F t = some q) :
    ∃ q', program.runQuery I F t = some q' ∧ q'.answer = q.answer ∧ q'.operations ≤ q.operations := by
  unfold RamV14UniformConcrete.observeQuery observeCharged at ok
  rw [dite_eq_left width] at ok
  unfold ProgramImage.runQuery
  rw [dite_eq_left width]
  cases ran : observePacked I width F t with
  | none => rw [ran] at ok; contradiction
  | some upper =>
    rw [ran] at ok
    change some (⟨upper.answer, 64 * upper.operations + 1⟩ : QueryObservation) = some q at ok
    cases ok
    exact RamV14MeteredQuery.observeWith_refines I width F t ran

private theorem transfer
    (P : ProgramImage)
    (build : RamV14UniformConcrete.BuildObserver)
    (query : RamV14UniformConcrete.QueryObserver)
    (orig : OracleContractV14 (observerInterface build query))
    (hb : ∀ (g : Digraph) (r : Fin g.vertexCount) {b}, build g r = some b →
      ∃ b', P.build g r = some b' ∧ b'.words = b.words ∧
        b'.operations ≤ b.operations ∧ b'.peakLiveWords = b.peakLiveWords ∧
        b'.retainedWords = b.retainedWords)
    (hq : ∀ I, 21 ≤ I.bits → ∀ (F : FailureSet I.vertices) (t : Fin I.vertices) {q},
      query I F t = some q →
        ∃ q', P.runQuery I F t = some q' ∧ q'.answer = q.answer ∧ q'.operations ≤ q.operations) :
    OracleContractV14 P.interface := by
  obtain ⟨_, _, C, hC, base⟩ := orig
  refine ⟨(), (), C, hC, ?_⟩
  intro g r reducible
  obtain ⟨b, built, work, live, keep, cap, answers⟩ := base g r reducible
  obtain ⟨b', newBuild, same, work', live', retained'⟩ := hb g r built
  refine ⟨b', newBuild, Nat.le_trans work' work, live' ▸ live, ?_, retained' ▸ cap, ?_⟩
  · rw [same, retained']
    exact keep
  · intro F t
    change ∃ q, P.runQuery (b'.index g.vertexCount) F t = some q ∧
      q.operations ≤ C ∧ (q.answer = true ↔ g.ReachableAvoiding F r t)
    obtain ⟨q, ran, cost, eq⟩ := answers F t
    obtain ⟨q', answered, eq', cost'⟩ := hq (b.index g.vertexCount)
      (width_fits g.vertexCount g.arcCount) F t ran
    refine ⟨q', ?_, Nat.le_trans cost' cost, by rw [eq']; exact eq⟩
    exact (congrArg (fun ws => P.runQuery ⟨g.vertexCount, _, ws⟩ F t) same).trans answered

theorem exists_resident_oracle : ∃ P : ProgramImage, P.addressable ∧ OracleContractV14 P.interface :=
  ⟨program, programFits, transfer program _ _ chargedContract
    (fun g r _ h => buildRefines g r h) (fun I w F t _ h => queryRefines I w F t h)⟩

end PaperB.RamV14ResidentOracle

#print axioms PaperB.RamV14ResidentOracle.exists_resident_oracle
