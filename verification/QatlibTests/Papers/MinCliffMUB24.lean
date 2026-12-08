module

public import Qatlib.Papers.MinCliffMUB24.SourceStatements

/-!
# Ordinary consumption of lower bound on exact pauli-response settings

This module verifies the full public source proposition from the library.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.Papers.MinCliffMUB24

/-- Import the registered theorem and consume it at the complete source type. -/
theorem consumes_source : Qatlib.Papers.MinCliffMUB24.SourceStatements.SettingMinimum :=
  Qatlib.Papers.MinCliffMUB24.SourceStatements.minimum_from_response

end QatlibTests.Papers.MinCliffMUB24
