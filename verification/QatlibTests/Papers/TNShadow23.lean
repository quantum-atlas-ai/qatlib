module

public import Qatlib.Papers.TNShadow23.SourceStatements

/-! # Depth-zero Pauli moments for locally scrambled shadows -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.Papers.TNShadow23

/-- Eq. (40) at depth zero holds under the physical Pauli record law for every density operator.
The same public provider verifies unbiasedness and gives the centered variance. -/
theorem depth_zero_pauli_moments : Qatlib.Papers.TNShadow23.SourceStatements.DepthZero :=
  Qatlib.Papers.TNShadow23.SourceStatements.depth_zero

end QatlibTests.Papers.TNShadow23
