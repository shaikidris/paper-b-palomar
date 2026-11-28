module

public import PaperB.RamOwnerFamilyLoop

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.Palomar

open OracleContractV14 StaticLookup

/-- Paper B v1.4, Theorem 1.1, with the checked programs as witnesses. -/
theorem twoFailureOracleV14 :
    ∃ (build : BuildCodeV14) (query : QueryCodeV14),
      OracleContractV14 (fixedInterfaceV14 build query) :=
  ⟨RamV14GlobalBuild.v14BuildCode RamOwnerUniformVM.uniformOwnerLookup
      RamOwnerFamilyLoop.ownerLoopContractUniform,
    RamV14QueryDispatch.v14QueryCode RamOwnerUniformVM.uniformOwnerLookup,
    RamOwnerFamilyLoop.theorem11⟩

end PaperB.Palomar
