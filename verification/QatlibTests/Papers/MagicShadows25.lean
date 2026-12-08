module

public import Qatlib.Papers.MagicShadows25.LocalQubitNorm

/-!
# Consume the qubit specialization of the measured shadow norm

An ordinary import supplies the state-independent qubit Pauli-word second
moment for actual product Pauli records.
-/

public section

set_option autoImplicit false

namespace QatlibTests.Papers.MagicShadows25

open Qatlib.Papers.MagicShadows25.LocalQubitNorm

/-- The ordinary consumer obtains the source's pointwise squared norm at qubit dimension. -/
theorem consumes_qubit_word_norm : QubitWordLaw :=
  qubit_word_squared_norm

end QatlibTests.Papers.MagicShadows25
