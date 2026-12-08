module

public import Qatlib.Papers.LocalBellSh24.SourceStatements

/-!
# Ordinary consumption of exact single-dimer hit probabilities

This module verifies the full public source proposition from the library.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.Papers.LocalBellSh24

/-- Import the registered theorem and consume it at the complete source type. -/
theorem consumes_source : Qatlib.Papers.LocalBellSh24.SourceStatements.DimerHitMass :=
  Qatlib.Papers.LocalBellSh24.SourceStatements.dimer_hit_mass_exact

end QatlibTests.Papers.LocalBellSh24
