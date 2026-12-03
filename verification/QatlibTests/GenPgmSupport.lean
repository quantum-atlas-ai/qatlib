/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.PgmSupport

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GenPgmSupport

open Qatlib.Papers.GenHidShift05

/-- Consume the actual normalization matrix and the complete support projector identity. -/
theorem consumes_source_pgm_support : SourcePgmSupport := source_pgm_support

end QatlibTests.GenPgmSupport
