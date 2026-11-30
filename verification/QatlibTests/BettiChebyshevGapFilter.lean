/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.BettiNumber25.MainResults.ChebyshevGapFilter
import Mathlib.Tactic.NormNum

open Qatlib.Papers.BettiNumber25

namespace QatlibTests.BettiChebyshevGapFilter

/-- The degree-one filter equals one at zero for a gap of one half. -/
theorem half_gap_at_zero : (chebyshevGapFilter 1 (1 / 2)).eval 0 = 1 := by
  refine (chebyshev_gap_filter_bound (d := 1) (epsilon := 2)
    (by norm_num) (by norm_num) (by norm_num) ?_).1
  simp

/-- At three quarters, the degree-one filter suppresses the positive input to one quarter. -/
theorem half_gap_at_three_quarters :
    (chebyshevGapFilter 1 (1 / 2)).eval (3 / 4) = 1 / 4 := by
  rw [eval_chebyshev_gap_filter]
  norm_num [Polynomial.Chebyshev.T_one]

end QatlibTests.BettiChebyshevGapFilter
