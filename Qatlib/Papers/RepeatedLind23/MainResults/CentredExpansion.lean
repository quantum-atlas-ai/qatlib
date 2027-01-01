/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CentredModel

@[expose] public section

/-!
# Leading and mixed terms under centering alone

The two mixed orders remain in the estimate. The discrepancy of the pure
interaction coefficient uses its signed difference before taking the norm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Centred

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Thermal (Joint)

variable {D : ℕ}

/-- A uniform bound for the commutator scale before multiplying by time. -/
def size (H : Operator D) (E : Operator 2) (J : Joint D) (g : ℝ) :=
  2 * ‖free H E‖ + 2 * (|g| * ‖J‖)

theorem joint_size (H : Operator D) (E : Operator 2) (J : Joint D) (g : ℝ) :
    2 * ‖joint H E J g‖ ≤ size H E J g := by
  rw [joint, size]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_add]

/-- The second power after subtracting the pure interaction power. -/
def remainder (H : Operator D) (E : Operator 2) (J : Joint D) (B : Operator 2)
    (g : ℝ) (X : Operator D) :=
  (pfAdPower (joint H E J g) (X ⊗ₖ B) 2 -
    pfAdPower ((g : ℂ) • J) (X ⊗ₖ B) 2).traceRight

theorem residual (H X : Operator D) (E : Operator 2) {J : Joint D} {B : Operator 2}
    (hc : CentredAt J B) (hb : IsDensityOperator B) (g τ : ℝ) :
    secondStep (joint H E J g) B τ X - (X + (τ : ℂ) • generator H J B X) =
      (-((τ : ℂ) ^ 2 / 2)) • remainder H E J B g X +
      ((τ ^ 2 * g ^ 2 - τ : ℝ) : ℂ) • noise J B X := by
  rw [secondStep, first H X E hc hb, remainder, power_scale, Matrix.traceRight_sub,
    Matrix.traceRight_smul, generator, Thermal.drift, noise]
  simp only [pfAdPower_succ, pfAdPower_zero, Qatlib.Concepts.TrotterFormula.LieStrang.pfComm,
    RIBudgets.commutator]
  push_cast
  module

theorem remainder_le (H X : Operator D) (E : Operator 2) (J : Joint D)
    {B : Operator 2} (hb : IsDensityOperator B) (g : ℝ) :
    (remainder H E J B g X).traceNorm ≤
      4 * ‖free H E‖ * size H E J g * X.traceNorm := by
  have hg : 2 * ‖(g : ℂ) • J‖ ≤ 2 * (|g| * ‖J‖) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h := (discard_le _).trans (mixed_power_le (free H E) ((g : ℂ) • J)
    (X ⊗ₖ B) 1 le_rfl hg)
  refine h.trans ?_
  unfold size
  rw [pow_one, Nat.cast_one, show (1 + 1 : ℝ) * (2 * ‖free H E‖) = 4 * ‖free H E‖ by ring]
  exact mul_le_mul_of_nonneg_left (append_le hb X) (by positivity)

/-- Mismatch for arbitrary coupling, including mixed terms. -/
theorem residual_le (H X : Operator D) (E : Operator 2) {J : Joint D} {B : Operator 2}
    (hc : CentredAt J B) (hb : IsDensityOperator B) (g τ : ℝ) :
    (secondStep (joint H E J g) B τ X - (X + (τ : ℂ) • generator H J B X)).traceNorm ≤
      (2 * τ ^ 2 * ‖free H E‖ * size H E J g +
        |τ ^ 2 * g ^ 2 - τ| * (2 * ‖J‖ ^ 2)) * X.traceNorm := by
  rw [residual H X E hc hb, add_mul]
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Matrix.traceNorm_smul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (remainder_le H X E J hb g) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  · rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (noise_le J X hb) (abs_nonneg _)

/-- Third and higher powers without an odd-order cancellation hypothesis. -/
theorem beyond_second {M : Joint D} (hm : M.IsHermitian)
    {B : Operator 2} (hb : IsDensityOperator B) {τ : ℝ} (ht : 0 ≤ τ)
    (X : Operator D) :
    (riStepFromHamiltonian M B τ X - secondStep M B τ X).traceNorm ≤
    ((2 * (τ * ‖M‖)) ^ 4 / 24 + (2 * (τ * ‖M‖)) ^ 3 / 6) * X.traceNorm := by
  refine (cubic_remainder hm hb τ X).trans ?_
  rw [add_mul, exponent_norm _ ht]
  refine add_le_add le_rfl ?_
  have h := (discard_le _).trans ((power_le (exponent M τ) (X ⊗ₖ B) 3).trans
    (mul_le_mul_of_nonneg_left (append_le hb X) (by positivity)))
  rw [exponent_norm _ ht] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Centred
