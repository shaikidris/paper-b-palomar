module

public import V14ResidentOracleProof

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.Palomar

open OracleContractV14 RamV14ResidentOracle

/-- Paper B v1.4, Theorem 1.1, with fixed resident word-RAM instruction banks. -/
theorem twoFailureOracleV14 :
    ∃ P : ProgramImage, P.addressable ∧ OracleContractV14 P.interface :=
  exists_resident_oracle

end PaperB.Palomar

#print axioms PaperB.Palomar.twoFailureOracleV14
