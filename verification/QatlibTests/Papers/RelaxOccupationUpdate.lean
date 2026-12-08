/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.RelaxShadow23.OccupationUpdate

@[expose] public section

namespace QatlibTests.Papers.RelaxOccupationUpdate

open Qatlib.Papers.RelaxShadow23.OccupationUpdate

/-- Consume the general-dimension occupation update and its stationary law. -/
theorem consumes_occupation_update : OccupationUpdateLaw := occupation_update_law

end QatlibTests.Papers.RelaxOccupationUpdate
