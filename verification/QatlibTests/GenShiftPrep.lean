/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.PrepTarget

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GenShiftPrep

open Qatlib.Papers.GenHidShift05.ShiftPgm.PrepTarget

/-- Consume the actual normalized query output and the entire reduced-state identity. -/
theorem consumes_prepared_mixture : PreparedMixture := prepared_mixture

/-- Consume the physical product-density formula along with the exact batch query count. -/
theorem consumes_prepared_copies : PreparedCopies := prepared_copies

end QatlibTests.GenShiftPrep
