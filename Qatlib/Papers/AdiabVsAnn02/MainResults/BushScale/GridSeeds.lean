/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData

@[expose] public section

/-!
# The two initial nodes and the two comparison times
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace NumericBush

/-- Lower tests at zero. -/
theorem left_start : (Node.mk 0 (-4) 83886079996 300).check = true := by
  decide +kernel

/-- Lower tests at the right endpoint of the rounding bin. -/
theorem right_start :
    (Node.mk 33575403520 1852254861965 1859995123297 513).check = true := by
  decide +kernel

/-- A ground upper test at exactly 0.800. -/
theorem printed_first : (oneTest 33554432000 1854497026360 597).Accepted := by
  decide +kernel

/-- A second-level lower test at exactly 0.800. -/
theorem printed_second : (oneTest 33554432000 1862236354959 511).Accepted := by
  decide +kernel

/-- A ground lower test at a nearby point. -/
theorem nearby_first : (zeroTest 33559267613 1853981008260).Accepted := by
  decide +kernel

/-- A second-level upper test at the same nearby point. -/
theorem nearby_second : (twoTest 33559267613 1861720246140 511 599).Accepted := by
  decide +kernel

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
