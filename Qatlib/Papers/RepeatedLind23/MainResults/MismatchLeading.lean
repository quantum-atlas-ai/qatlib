/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.MismatchBound

@[expose] public section

/-!
# The first-order term of the fixed-coupling mismatch

The coefficient is the actual reduced double-commutator map. The
remainder is uniform on the entire trace-norm unit ball.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Centred
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)

variable {D : ℕ}

/-- Remainder coefficient at a fixed, unscaled coupling. -/
def driftCost (H : Operator D) (E : Operator 2) (J : Joint D) (g : ℝ) :=
  tail H E J + tailBound (joint H E J g) 1 +
  (|g| + 1) * (4 * ‖free H E‖ * ‖J‖) + g ^ 2 * (2 * ‖J‖ ^ 2)

theorem driftCost_nonneg (H : Operator D) (E : Operator 2) (J : Joint D) (g : ℝ) :
    0 ≤ driftCost H E J g := by
  unfold driftCost tail tailBound size
  positivity

private theorem cross_coefficient (g : ℝ) {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) :
    |τ ^ 2 * g - τ * Real.sqrt τ| ≤ τ * Real.sqrt τ * (|g| + 1) := by
  have hk : τ ≤ Real.sqrt τ := by
    nlinarith [Real.sq_sqrt ht.le, Real.sqrt_le_one.mpr hs, Real.sqrt_nonneg τ]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg τ), abs_of_nonneg (by positivity :
    0 ≤ τ * Real.sqrt τ), mul_add, mul_one, sq]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ht.le)
    (abs_nonneg _)) _

theorem leading_map {H X : Operator D} {E B : Operator 2} {J : Joint D}
    (hh : H.IsHermitian) (he : E.IsHermitian) (hj : J.IsHermitian)
    (hc : CentredAt J B) (hb : IsDensityOperator B) (g : ℝ)
    {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) (hx : X.traceNorm ≤ 1) :
    (riStepFromHamiltonian (limiting H E J τ) B τ X -
      riStepFromHamiltonian (joint H E J g) B τ X -
      (τ : ℂ) • noise J B X).traceNorm ≤ τ * Real.sqrt τ * driftCost H E J g := by
  have hA := (limiting_tail (X := X) hh he hj hb ht hs).trans
    (mul_le_of_le_one_right (by unfold tail; have := size_nonneg H E J 1; positivity) hx)
  have hC := fixed_remainder (hermitian hh he hj g) hb ht.le hs hx
  rw [signed_difference _ _ _ hc hb g ht, add_sub_assoc, ← sub_smul, ← Complex.ofReal_sub,
    sub_right_comm τ (τ^2*g^2) τ, sub_self, zero_sub, driftCost]
  simp only [mul_add]
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Matrix.traceNorm_add_le _ _).trans
      (add_le_add ((triangle _ _).trans (add_le_add hA hC)) ?_)
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul (div_le_div_of_nonneg_right (cross_coefficient g ht hs)
      (by norm_num : (0 : ℝ) ≤ 2)) ((cross_bound (free H E) J hb X).trans
      (mul_le_of_le_one_right (by positivity) hx)) (Matrix.traceNorm_nonneg _)
      (by positivity)).trans ?_
    exact le_of_eq (by ring)
  · rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ τ^2*g^2)]
    have hk : τ ≤ Real.sqrt τ := by
      nlinarith [Real.sq_sqrt ht.le, Real.sqrt_le_one.mpr hs, Real.sqrt_nonneg τ]
    refine (mul_le_mul_of_nonneg_left ((noise_le J X hb).trans
      (mul_le_of_le_one_right (by positivity) hx)) (by positivity)).trans ?_
    rw [sq τ, mul_assoc (τ*τ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ht.le) (by positivity)

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
