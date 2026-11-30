/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.BlockEncMatPw18.MainResults.PowerSeriesMass
import Mathlib.Tactic.NormNum

/-! Strict consumer for the positive half-power and the exact first two terms. -/

set_option warningAsError true

open Qatlib.Papers.BlockEncMatPw18.MainResults

namespace QatlibTests.BlockEncMatPw18PowerSeriesMass

example : (Summable fun k => |Ring.choose (1 / 2 : ℝ) k|) ∧
    (∑' k, |Ring.choose (1 / 2 : ℝ) k|) ≤ 2 :=
  summable_abs_binomial_and_tsum_le_two (by norm_num) (by norm_num)

example : ∑ k ∈ Finset.range 2, |Ring.choose (1 / 2 : ℝ) k| = 3 / 2 := by
  rw [sum_abs_binomial (by norm_num) (by norm_num)]
  norm_num [signedBinomial, Ring.choose_one_right]

end QatlibTests.BlockEncMatPw18PowerSeriesMass
