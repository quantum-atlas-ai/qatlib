/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CentredExpansion

@[expose] public section

/-!
# A finite `τ^(3/2)` one-step bound

In the general centred model the mixed terms and the pure interaction
cube are both retained. This gives the correct worst-case order.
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
open Thermal (Joint)

variable {D : ℕ}

/-- Limiting substitution from Eq. (17). -/
def limiting (H : Operator D) (E : Operator 2) (J : Joint D) (τ : ℝ) :=
  joint H E J (Real.sqrt τ)⁻¹

/-- Coefficient for the mixed second order. -/
def bias (H : Operator D) (E : Operator 2) (J : Joint D) :=
  2 * ‖free H E‖ * size H E J 1

/-- Coefficient beyond the second order, including the interaction cube. -/
def tail (H : Operator D) (E : Operator 2) (J : Joint D) :=
  size H E J 1 ^ 4 / 24 + size H E J 1 ^ 3 / 6

theorem size_nonneg (H : Operator D) (E : Operator 2) (J : Joint D) (g : ℝ) :
    0 ≤ size H E J g := by unfold size; positivity

theorem limiting_size (H : Operator D) (E : Operator 2) (J : Joint D)
    {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) :
    τ * size H E J (Real.sqrt τ)⁻¹ ≤ Real.sqrt τ * size H E J 1 := by
  have hx : τ ≤ Real.sqrt τ := by
    nlinarith [Real.sq_sqrt ht.le, Real.sqrt_le_one.mpr hs, Real.sqrt_nonneg τ]
  have he : τ * (Real.sqrt τ)⁻¹ = Real.sqrt τ := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  unfold size
  rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)), abs_one]
  linarith [mul_le_mul_of_nonneg_right hx (norm_nonneg (free H E)),
    congrArg (fun x : ℝ => 2 * x * ‖J‖) he]

theorem limiting_bias (H X : Operator D) (E : Operator 2) {J : Joint D} {B : Operator 2}
    (hc : CentredAt J B) (hb : IsDensityOperator B) {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) :
    (secondStep (limiting H E J τ) B τ X - (X + (τ : ℂ) • generator H J B X)).traceNorm ≤
      τ * Real.sqrt τ * bias H E J * X.traceNorm := by
  have he : τ ^ 2 * (Real.sqrt τ)⁻¹ ^ 2 = τ := by
    rw [inv_pow, Real.sq_sqrt ht.le]
    field_simp
  refine (residual_le H X E hc hb _ τ).trans ?_
  rw [he, sub_self, abs_zero, zero_mul, add_zero, bias]
  refine mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg _)
  linarith [mul_le_mul_of_nonneg_left (limiting_size H E J ht hs)
    (show 0 ≤ 2 * τ * ‖free H E‖ by positivity)]

theorem limiting_tail {H X : Operator D} {E B : Operator 2} {J : Joint D}
    (hh : H.IsHermitian) (he : E.IsHermitian) (hj : J.IsHermitian)
    (hb : IsDensityOperator B) {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) :
    (riStepFromHamiltonian (limiting H E J τ) B τ X -
      secondStep (limiting H E J τ) B τ X).traceNorm ≤
    τ * Real.sqrt τ * tail H E J * X.traceNorm := by
  let M := limiting H E J τ
  have hk : 2 * (τ * ‖M‖) ≤ Real.sqrt τ * size H E J 1 := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (joint_size H E J _) ht.le).trans (limiting_size H E J ht hs)
  refine (beyond_second (hermitian hh he hj _) hb ht.le X).trans
    (mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg X))
  have h : 0 ≤ 2 * (τ * ‖M‖) := by positivity
  refine (add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ h hk 4)
    (by norm_num : (0 : ℝ) ≤ 24)) (div_le_div_of_nonneg_right (pow_le_pow_left₀ h hk 3)
      (by norm_num : (0 : ℝ) ≤ 6))).trans ?_
  have h₄ := pow_le_pow_of_le_one (Real.sqrt_nonneg τ) (Real.sqrt_le_one.mpr hs)
    (by decide : 3 ≤ 4)
  rw [mul_pow, mul_pow, tail]
  have h₃ : Real.sqrt τ ^ 3 = τ * Real.sqrt τ := by rw [pow_succ, Real.sq_sqrt ht.le]
  linarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ size H E J 1 ^ 4 by positivity),
    congrArg (fun x : ℝ => x * size H E J 1 ^ 4) h₃,
    congrArg (fun x : ℝ => x * size H E J 1 ^ 3) h₃]

end Qatlib.Papers.RepeatedLind23.MainResults.Centred
