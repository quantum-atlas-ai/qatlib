/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.PgmSandwich

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GenPgmSandwich

open Qatlib.Papers.GenHidShift05 (SourcePgmSandwich source_pgm_sandwich)

/-- Consume the exact supported inverse-root formula, including all conditional effects. -/
theorem consumes_source_pgm_sandwich : SourcePgmSandwich := source_pgm_sandwich

end QatlibTests.GenPgmSandwich
