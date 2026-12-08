module

public import Qatlib.Papers.KashiQCPMD24.ForceRecords

/-!
# Use the shared force-readout budget through ordinary imports

An ordinary import supplies the measured shared-tape law for a finite list of
Pauli force terms on one state.
-/

public section

set_option autoImplicit false

namespace QatlibTests.Papers.KashiQCPMD24

open Qatlib.Papers.KashiQCPMD24.ForceRecords

/-- The source workflow counts the preparations once for the collection of force terms. -/
theorem consumes_force_tape : ForceTapeLaw :=
  shared_force_tape

end QatlibTests.Papers.KashiQCPMD24
