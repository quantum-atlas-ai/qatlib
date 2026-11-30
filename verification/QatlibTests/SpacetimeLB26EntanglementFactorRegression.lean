/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module


public import Qatlib.Papers.SpacetimeLB26.ScalarSupport.EntanglementSupplement

@[expose] public section


/-! Regression for the local finite entanglement contraction-factor proof. -/

set_option autoImplicit false

namespace QatlibTests.SpacetimeLB26EntanglementFactorRegression

open Qatlib.Papers.SpacetimeLB26.ScalarSupport.Entanglement

example :
    1 - (1 / 2 : ℝ) ^ (3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  exact entanglement_contraction_factor_mem_Icc 3 (1 / 2 : ℝ)
    (by norm_num) (by norm_num)

example :
    1 - (1 : ℝ) ^ (7 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  exact entanglement_contraction_factor_mem_Icc 7 (1 : ℝ)
    (by norm_num) (by norm_num)

end QatlibTests.SpacetimeLB26EntanglementFactorRegression
