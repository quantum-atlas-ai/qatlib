/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SymAdjShadow24.SymmetryRatio
import Mathlib.Tactic.NormNum

/-!
# Consume the fixed-channel symmetry calibration guarantee

The finite simultaneous contract applies to the real measured records.
The rational transport regression also checks that the stated margin is
essential to a positive lower bound on the denominator.
-/

@[expose] public section

namespace QatlibTests.SymAdjShadow24
open Qatlib.Papers.SymAdjShadow24.SymmetryRatio
set_option autoImplicit false

/-- Downstream predictions can consume the finite confidence contract. -/
theorem use_shared_ratio : SharedRatioConfidence := noisy_calibrated_confidence

/-- For population denominator one and error margin one half, a denominator
within the interpolation segment has absolute value at least one half. -/
theorem use_positive_margin {y b : ℝ} (hy : |y - 1| ≤ (1/2 : ℝ))
    (hb : b ∈ Set.Icc (min y 1) (max y 1)) : (1/2 : ℝ) ≤ |b| := by
  have h := interpolation_margin hy hb
  norm_num at h ⊢
  exact h

end QatlibTests.SymAdjShadow24
