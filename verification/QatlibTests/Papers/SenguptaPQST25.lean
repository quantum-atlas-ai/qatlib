module

public import Qatlib.Papers.SenguptaPQST25.SelectedExpectation

/-!
# Use the two-qubit partial-tomography source law through ordinary imports

An ordinary import exposes the Pauli expectation law for both selected two-
qubit measurement families.
-/

public section

set_option autoImplicit false

namespace QatlibTests.Papers.SenguptaPQST25

open Qatlib.Papers.SenguptaPQST25.SelectedExpectation

/-- The ordinary consumer obtains both families' full Pauli expectation law. -/
theorem consumes_partial_trace : PartialTraceLaw :=
  physical_partial_trace

end QatlibTests.Papers.SenguptaPQST25
