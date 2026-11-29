module

public import V14GlobalBuilderSize
public import V14UniformConcrete

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14UniformConcrete

open RamV14GlobalTags
open OracleContractV14

theorem chargedContract : OracleContractV14 uniformInterface :=
  chargedContract_of_size (by rw [globalTagged_size]; decide)

end PaperB.RamV14UniformConcrete

#print axioms PaperB.RamV14UniformConcrete.chargedContract
