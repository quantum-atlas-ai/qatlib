/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ThermalState23.MainResults.FixedPointPerturbation
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

set_option warningAsError true

namespace QatlibTests.ThermalMixingStep

open ContinuousLinearMap
open Qatlib.Papers.ThermalState23.MainResults

private noncomputable def first : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (fst ℝ ℝ ℝ).prod 0

private noncomputable def duplicate : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (fst ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)

private theorem perturbation : ‖duplicate - first‖ ≤ 1 := by
  apply opNorm_le_bound _ (by norm_num)
  intro x
  have hx : (duplicate - first) x = ((0 : ℝ), x.1) := by
    ext <;> simp [duplicate, first]
  rw [hx]
  simp [Prod.norm_def]

example : (1 : ℝ) ≤ ‖((1, 0) : ℝ × ℝ) - (1, 1)‖ ∧
    ‖((1, 0) : ℝ × ℝ) - (1, 1)‖ ≤ 2 := by
  constructor
  · norm_num [Prod.norm_def, Real.norm_eq_abs]
  · have h := half_mixing_fixed_point_displacement_le first duplicate (1, 0) (1, 1) 1 1
      (by norm_num) (by norm_num) (by norm_num [Prod.norm_def, Real.norm_eq_abs])
      rfl rfl (by simp [first]) (by simpa using perturbation)
    exact h.trans (by norm_num)

end QatlibTests.ThermalMixingStep
