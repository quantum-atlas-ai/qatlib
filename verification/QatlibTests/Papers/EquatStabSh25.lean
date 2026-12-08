module

public import Qatlib.Papers.EquatStabSh25.SourceStatements

/-!
# Ordinary consumption of even terminal errors in the ghz estimator

This module verifies the full public source proposition from the library.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.Papers.EquatStabSh25

/-- Import the registered theorem and consume it at the complete source type. -/
theorem consumes_source : Qatlib.Papers.EquatStabSh25.SourceStatements.EvenGhzScore :=
  Qatlib.Papers.EquatStabSh25.SourceStatements.ghz_score_preserved

end QatlibTests.Papers.EquatStabSh25
