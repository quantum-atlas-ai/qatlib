/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSearchAdvice09.MainResults.AdviceSchedule

set_option warningAsError true

open Qatlib.Papers.QSearchAdvice09.MainResults.AdviceSchedule

/-- The iteration counts zero and one cost one and two marking queries after verification. -/
example : verifiedTrialCost 2 = (3 : ℝ) / 2 := by
  rw [verifiedTrialCost_eq _ (by decide)]
  norm_num

/-- A certain hit on the first sample incurs one verification even with a long fallback. -/
example : adviceExpectedQueries 1.162 1 1 100 = 1 := by
  norm_num [adviceExpectedQueries, expectedCost, reach, Real.logb, Finset.sum_range_one,
    Finset.prod_range_one]

/-- The rounded fallback is included in the query bound consumed by a separate module. -/
example {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    adviceExpectedQueries 1.162 p 4 ⌈Real.pi / 4 * Real.sqrt (4 : ℝ)⌉₊ ≤
      min (83 / Real.sqrt p + 4 / 3) (53 * Real.sqrt (4 : ℝ)) + 1 :=
  rounded_advice_expected_queries_le 4 (by decide) hp hp'
