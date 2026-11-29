module

public import V14MeteredRun
public import V14PackedQuery

@[expose] public section

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true

namespace PaperB.RamV14MeteredQuery

open RamProgram RamProgram.PackedROM RamV14ROMBanks
open OracleContract OracleContractV14
open RamV14PackedQuery (observePacked packedQueryROM)

def observeWith (rom : Banks 21) (I : WordIndex) (width : 21 ≤ I.bits)
    (F : FailureSet I.vertices) (t : Fin I.vertices) : Option QueryObservation :=
  if h : I.words.size ≤ 2 ^ I.bits ∧ queryWorkCapV14 ≤ 2 ^ I.bits ∧
      2 < 2 ^ I.bits ∧ I.vertices ≤ 2 ^ I.bits then
    let wide : 16 ≤ 2 ^ I.bits := Nat.le_trans (by decide : 16 ≤ 2 ^ 21)
      (Nat.pow_le_pow_right (by decide) width)
    let p : SealedQueryR.Phase I.bits 16 :=
      {index := I.words, workCap := queryWorkCapV14, hR := by decide, hI := h.1,
       hWork := h.2.1, code := #[]}
    let s := p.initialState (SealedQuery.Params.encode h.2.2.2 h.2.2.1 F t)
    (runMetered (queryStepCosted wide rom width p.input) 12 masterQueryFuelV14 0 0 s).map
      fun out => ⟨(p.report s out.result).answer, out.operations + 16 + queryWorkCapV14 + 12⟩
  else none

attribute [local irreducible] packedQueryROM

theorem observeWith_refines (I : WordIndex) (width : 21 ≤ I.bits)
    (F : FailureSet I.vertices) (t : Fin I.vertices) {q : QueryObservation}
    (ran : observePacked I width F t = some q) :
    ∃ actual, observeWith (banks packedQueryROM) I width F t = some actual ∧
      actual.answer = q.answer ∧ actual.operations ≤ 64 * q.operations + 1 := by
  unfold observePacked at ran
  unfold observeWith
  by_cases h : I.words.size ≤ 2 ^ I.bits ∧ queryWorkCapV14 ≤ 2 ^ I.bits ∧
      2 < 2 ^ I.bits ∧ I.vertices ≤ 2 ^ I.bits
  · rw [dite_eq_left h] at ran ⊢
    let wide : 16 ≤ 2 ^ I.bits := Nat.le_trans (by decide : 16 ≤ 2 ^ 21)
      (Nat.pow_le_pow_right (by decide) width)
    let p : SealedQueryR.Phase I.bits 16 :=
      {index := I.words, workCap := queryWorkCapV14, hR := by decide, hI := h.1,
       hWork := h.2.1, code := #[]}
    let s := p.initialState (SealedQuery.Params.encode h.2.2.2 h.2.2.1 F t)
    dsimp only at ran ⊢
    cases native : runResident packedQueryROM width p.input masterQueryFuelV14 s with
    | none => rw [native] at ran; contradiction
    | some out =>
      rw [native] at ran
      change some (⟨(p.report s out).answer, (p.report s out).operations⟩ : QueryObservation) = some q at ran
      cases ran
      obtain ⟨w, measured, cost⟩ :=
        runResident_metered wide packedQueryROM width p.input masterQueryFuelV14 s out native
      erw [measured]
      dsimp only [Option.map_some]
      refine ⟨_, rfl, rfl, ?_⟩
      change w + 16 + queryWorkCapV14 + 12 ≤ 64 * (p.report s out).operations + 1
      have counts : (p.report s out).operations = out.executed + 16 + queryWorkCapV14 := by
        change out.executed + s.regs.size + s.data.size = _
        rw [s.regs_size, s.data_size]
        rfl
      rw [counts]
      omega
  · rw [dite_eq_right h] at ran
    contradiction

end PaperB.RamV14MeteredQuery

#print axioms PaperB.RamV14MeteredQuery.observeWith_refines
