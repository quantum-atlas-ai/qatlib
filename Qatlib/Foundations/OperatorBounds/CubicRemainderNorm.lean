/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

public section

/-!
# Norm lower bound from a cubic approximation

A vector that is within `err` of a cubic scalar multiple of a witness vector
has norm at least the witness's norm lower bound times the absolute frequency
cubed, minus `err`. The argument uses the complex norm and the triangle inequality.
-/

set_option autoImplicit false

namespace Qatlib.Foundations.OperatorBounds

/-- A norm witness for the cubic coefficient gives a lower bound for
the actual remainder, with the higher-order approximation error charged
additively. The field can have either sign. -/
theorem cubic_norm_lower_of_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R Q : E) (ω mass err : ℝ) (hmass : mass ≤ ‖Q‖)
    (hjet : ‖R - ((ω ^ 3 : ℝ) : ℂ) • Q‖ ≤ err) :
    mass * |ω| ^ 3 - err ≤ ‖R‖ := by
  let c : ℂ := ((ω ^ 3 : ℝ) : ℂ)
  have hcnorm : ‖c‖ = |ω| ^ 3 := by
    calc
      ‖c‖ = ‖ω ^ 3‖ := Complex.norm_real _
      _ = |ω| ^ 3 := by rw [Real.norm_eq_abs, abs_pow]
  have hc : ‖c • Q‖ = |ω| ^ 3 * ‖Q‖ := by
    rw [norm_smul, hcnorm]
  have hrev : ‖c • Q - R‖ ≤ err := by
    rw [norm_sub_rev]
    exact hjet
  have hbound : mass * |ω| ^ 3 ≤ err + ‖R‖ := by
    calc
      _ ≤ ‖Q‖ * |ω| ^ 3 := mul_le_mul_of_nonneg_right hmass (pow_nonneg (abs_nonneg ω) 3)
      _ = ‖c • Q‖ := by rw [hc, mul_comm]
      _ = ‖(c • Q - R) + R‖ := by rw [sub_add_cancel]
      _ ≤ ‖c • Q - R‖ + ‖R‖ := norm_add_le _ _
      _ ≤ err + ‖R‖ := add_le_add hrev le_rfl
  exact (sub_le_iff_le_add).2 (by simpa only [add_comm] using hbound)

end Qatlib.Foundations.OperatorBounds
