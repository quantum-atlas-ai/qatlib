module

public import Qatlib.Papers.BrickShad23.SourceStatements

/-!
# Ordinary consumption of closed form of the periodic brickwork contraction

This module verifies the full public source proposition from the library.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.Papers.BrickShad23

/-- Import the registered theorem and consume it at the complete source type. -/
theorem consumes_source : Qatlib.Papers.BrickShad23.SourceStatements.PeriodicTrace :=
  Qatlib.Papers.BrickShad23.SourceStatements.periodic_closed_form

end QatlibTests.Papers.BrickShad23
