/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.MismatchIdentity

@[expose] public section

/-!
# Finite two-tail comparison for centred interactions

The two higher-order terms are bounded at their respective couplings.
Taking the partial trace first makes each subsequent norm scalar.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Centred
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)

variable {D : ℕ}

/-- Uniform bound on a collision remainder of degree at least three. -/
def tailBound (M : Joint D) (τ : ℝ) :=
  (2 * (τ * ‖M‖)) ^ 4 / 24 + (2 * (τ * ‖M‖)) ^ 3 / 6

/-- Finite counterpart of Eq. (A12) for both signs of the ordinary coupling.
Keeping the signed differences inside the absolute values permits a tighter
estimate than bounding each pair separately. -/
theorem two_tails {H : Operator D} {E B : Operator 2} {J : Joint D}
    (hh : H.IsHermitian) (he : E.IsHermitian) (hj : J.IsHermitian)
    (hc : CentredAt J B) (hb : IsDensityOperator B) (g : ℝ) {τ : ℝ} (ht : 0 < τ) :
    let A := limiting H E J τ
    let C := joint H E J g
    distance B τ A C ≤ tailBound A τ + tailBound C τ +
      |τ ^ 2 * g - τ * Real.sqrt τ| * (4 * ‖free H E‖ * ‖J‖) +
      |τ - τ ^ 2 * g ^ 2| * (2 * ‖J‖ ^ 2) := by
  intro A C
  refine induced_le ?_
  intro X hx
  have h (a : ℝ) := (beyond_second (hermitian hh he hj a) hb ht.le X).trans
    (mul_le_of_le_one_right (by positivity) hx)
  rw [signed_difference _ _ _ hc hb _ ht]
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Matrix.traceNorm_add_le _ _).trans
      (add_le_add ((triangle _ _).trans (add_le_add (h _) (h _))) ?_)
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos
      (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left ((cross_bound (free H E) J hb X).trans
      (mul_le_of_le_one_right (by positivity) hx)) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  · rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((noise_le J X hb).trans
      (mul_le_of_le_one_right (by positivity) hx)) (abs_nonneg _)

theorem fixed_remainder {M : Joint D} {B : Operator 2}
    (hm : M.IsHermitian) (hb : IsDensityOperator B) {τ : ℝ} (ht : 0 ≤ τ) (hs : τ ≤ 1)
    {X : Operator D} (hx : X.traceNorm ≤ 1) :
    (higher M B τ X).traceNorm ≤ τ * Real.sqrt τ * tailBound M 1 := by
  have hk : τ ≤ Real.sqrt τ := by
    nlinarith [Real.sq_sqrt ht, Real.sqrt_le_one.mpr hs, Real.sqrt_nonneg τ]
  have h (n : ℕ) (hn : 2 ≤ n) :
      (2 * (τ * ‖M‖)) ^ n ≤ τ * Real.sqrt τ * (2 * (1 * ‖M‖)) ^ n := by
    rw [one_mul, mul_left_comm, mul_pow]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one ht hs hn).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hk ht)) (by positivity)
  refine ((beyond_second hm hb ht X).trans (mul_le_of_le_one_right (by positivity) hx)).trans ?_
  unfold tailBound
  linarith only [h 3 (by decide), h 4 (by decide)]

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
