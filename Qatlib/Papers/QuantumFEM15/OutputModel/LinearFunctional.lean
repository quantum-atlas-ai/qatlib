/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

@[expose] public section

/-!
# Stability of the finite-element output functional

Section II.A of [MontanaroPallister2016] measures solution accuracy by
the error in the real integral against a test function. Establish the
L² continuity of that functional and add the discretization and finite
solve errors. Both input errors are stated for reconstructed functions.

[Fixed preprint](https://arxiv.org/abs/1512.05903v2)
-/

set_option autoImplicit false

open MeasureTheory

namespace Qatlib.Papers.QuantumFEM15.OutputModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The linear functional evaluated on a reconstructed real L² solution. -/
noncomputable def output (r u : Lp ℝ 2 μ) : ℝ := ∫ x, r x * u x ∂μ

/-- The pointwise integral is the real L² inner product. -/
theorem output_eq_inner (r u : Lp ℝ 2 μ) : output r u = inner ℝ r u := by
  rw [MeasureTheory.L2.inner_def]
  simp [output, RCLike.inner_apply, mul_comm]

/-- The error in the scalar output is bounded by the test norm times the L² solution error. -/
theorem output_error_le (r u v : Lp ℝ 2 μ) :
    |output r u - output r v| ≤ ‖r‖ * ‖u - v‖ := by
  rw [output_eq_inner, output_eq_inner, ← inner_sub_right]
  exact abs_real_inner_le_norm r (u - v)

/-- Discretization and finite solve error contribute additively to the scalar budget. -/
theorem output_error_of_two_stages (r u galerk numerical : Lp ℝ 2 μ) {εδ εs : ℝ}
    (hδ : ‖u - galerk‖ ≤ εδ) (hs : ‖galerk - numerical‖ ≤ εs) :
    |output r u - output r numerical| ≤ ‖r‖ * (εδ + εs) := by
  have htriangle : ‖u - numerical‖ ≤ ‖u - galerk‖ + ‖galerk - numerical‖ := by
    simpa only [dist_eq_norm] using dist_triangle u galerk numerical
  calc
    _ ≤ ‖r‖ * ‖u - numerical‖ := output_error_le r u numerical
    _ ≤ ‖r‖ * (‖u - galerk‖ + ‖galerk - numerical‖) :=
      mul_le_mul_of_nonneg_left htriangle (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hδ hs) (norm_nonneg _)

end Qatlib.Papers.QuantumFEM15.OutputModel
