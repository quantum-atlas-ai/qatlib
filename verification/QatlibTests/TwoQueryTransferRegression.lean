/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PolyTransform26.ResidualCert.TwoQueryTransfer
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.PolyTransform26.ResidualCert

/-- The nonuniform source weights give different coefficients for the first and second degrees. -/
example :
    twoQueryOutput (LinearMap.id : ℂ →ₗ[ℂ] ℂ) LinearMap.id LinearMap.id 0 LinearMap.id
      (1 / 3) (2 / 3) (2 / 3) (Real.sqrt (8 / 9) : ℂ) (Real.sqrt (5 / 9) : ℂ) 1 =
      8 / 9 := by
  have hu : (Real.sqrt (8 / 9) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 8 / 9))
  have hz : (Real.sqrt (5 / 9) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5 / 9))
  rw [two_query_autocorrelation _ _ _ _ _ _ _ _ _ _ hu hz (by norm_num)]
  norm_num [smul_eq_mul]
