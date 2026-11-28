module

public import PaperB.RamV14Contract

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false

namespace PaperB.Palomar

open OracleContractV14

/-- Paper B v1.4, Theorem 1.1. One deterministic pair of word-RAM
program families answers every target and set of at most two failed
vertices on reducible flowgraphs, including DAGs. -/
theorem twoFailureOracleV14 :
    ∃ (build : BuildCodeV14) (query : QueryCodeV14),
      OracleContractV14 (fixedInterfaceV14 build query) := by
  sorry

end PaperB.Palomar
