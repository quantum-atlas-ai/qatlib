/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LaplaceEigen24.MainResults.LeftGridError
import Mathlib.Tactic.NormNum

set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.LaplaceEigen24

example : ‖(∫ x : ℝ in (0 : ℝ)..2, x) - ∑ j ∈ Finset.range 2, (j : ℝ)‖ ≤ 2 := by
  simpa using left_grid_error_le (id : ℝ → ℝ) LipschitzWith.id 0 1 (by norm_num) 2
