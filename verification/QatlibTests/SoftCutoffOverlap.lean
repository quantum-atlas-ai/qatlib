/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SoftCutoffDD12.MainResults.ComplexFilterOverlap

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.SoftCutoffDD12.MainResults.ComplexFilterOverlap

/-- The two orientations of the bounded phase ramp have different filter powers. -/
theorem rotating_filter_powers_disagree :
    Complex.normSq (rotatingFilter Real.pi) ≠ Complex.normSq (rotatingFilter (-Real.pi)) := by
  rw [rotating_filter_values.1, rotating_filter_values.2]
  norm_num

/-- The bounded phase ramp distinguishes paired power from a doubled positive power. -/
theorem paired_power_is_not_twice_positive :
    Complex.normSq (rotatingFilter Real.pi) +
        Complex.normSq (rotatingFilter (-Real.pi)) ≠
      2 * Complex.normSq (rotatingFilter Real.pi) := by
  rw [doubling_positive_frequency_mismatch.1, doubling_positive_frequency_mismatch.2]
  norm_num
