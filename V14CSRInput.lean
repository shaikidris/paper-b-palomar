module

public import PaperB.RamDagReachSetup

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14CSRInput

open Machine (Word)
open RamProgram
open RamDagReach (layout16 RawDagInput rawDagInputCap rawInputOfDigraph rawInputOfDigraph_valid
  outPrefix outPrefix_succ_lt outPrefix_vertexCount)

private theorem coveredBelow (g : Digraph) (off : Nat) :
    ∀ u ≤ g.vertexCount, off < outPrefix g u →
      ∃ (v : Fin g.vertexCount) (j : Nat), j < (g.outArcs v).length ∧
        off = outPrefix g v.val + j := by
  intro u
  induction u with
  | zero => intro _ h; exact (Nat.not_lt_zero _ h).elim
  | succ u ih =>
    intro hu h
    by_cases prev : off < outPrefix g u
    · exact ih (by omega) prev
    · let v : Fin g.vertexCount := ⟨u, by omega⟩
      have endRow := outPrefix_succ_lt g v
      change outPrefix g (u + 1) = outPrefix g u + (g.outArcs v).length at endRow
      refine ⟨v, off - outPrefix g u, by omega, ?_⟩
      change off = outPrefix g u + (off - outPrefix g u)
      omega

/-- Every target word belongs to exactly one outgoing row as far as the
caller needs: a row containing the offset and its index there. -/
theorem targetCovered (g : Digraph) (off : Nat) (fits : off < g.arcCount) :
    ∃ (v : Fin g.vertexCount) (j : Nat), j < (g.outArcs v).length ∧
      off = outPrefix g v.val + j :=
  coveredBelow g off g.vertexCount (Nat.le_refl _) (by rwa [outPrefix_vertexCount])

/-- The RAM receives an already-encoded CSR array. Its representation
contract determines the full array, so the specification materialization
can be removed from the executable entry point. -/
theorem input_eq {bits workCap : Nat} (g : Digraph) (r : Fin g.vertexCount)
    {hi : rawDagInputCap g.vertexCount g.arcCount ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits (rawDagInputCap g.vertexCount g.arcCount) workCap hi hw))
    (valid : RawDagInput input g r) :
    input = rawInputOfDigraph g r hi hw := by
  let canonical := rawInputOfDigraph g r hi hw
  have canon := rawInputOfDigraph_valid g r hi hw
  have words : input.words = canonical.words := by
    apply Array.ext
    · exact input.size_eq.trans canonical.size_eq.symm
    · intro i inside there
      have cells : (input.words[i]?).map Fin.val = (canonical.words[i]?).map Fin.val := by
        by_cases h0 : i = 0
        · subst i
          exact valid.hdr_n.trans canon.hdr_n.symm
        by_cases h1 : i = 1
        · subst i
          exact valid.hdr_m.trans canon.hdr_m.symm
        by_cases h2 : i = 2
        · subst i
          exact valid.hdr_r.trans canon.hdr_r.symm
        by_cases inOffsets : i < 4 + g.vertexCount
        · have loc : i = 3 + (i - 3) := by omega
          rw [loc]
          exact (valid.out_off (i - 3) (by omega)).trans (canon.out_off (i - 3) (by omega)).symm
        · have below : i - (4 + g.vertexCount) < g.arcCount := by
            rw [input.size_eq] at inside
            change i < 4 + g.vertexCount + g.arcCount at inside
            omega
          obtain ⟨v, j, fits, eq⟩ := targetCovered g _ below
          have loc : i = 4 + g.vertexCount + outPrefix g v.val + j := by omega
          rw [loc]
          exact (valid.out_targets v j fits).trans (canon.out_targets v j fits).symm
      rw [Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem there] at cells
      exact Fin.ext (Option.some.inj cells)
  cases input
  cases canonical
  cases words
  rfl

end PaperB.RamV14CSRInput

#print axioms PaperB.RamV14CSRInput.input_eq
