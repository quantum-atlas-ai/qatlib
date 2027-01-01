/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Theorem1.GlobalApproximation
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Normalizing a QITE filter without a small-denominator assumption

For arXiv:1901.07653v3, pp. 7–8, let S be one Trotter factor.
The observable in the connected correlation is S†S. The denominator
is the squared norm of the actual filtered state. Bounding both S and
its inverse gives a factor below eight at step size at most one half.
After the fixed-purification estimate this gives the coefficient of
Equation (32), without assuming the intermediate bound in (29).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterScale

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual unnormalized imaginary-time filter. -/
def filterOp (H : Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-τ) • H)

/-- The observable on the initial state associated to the filter. -/
def effect (H : Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  (filterOp H τ)ᴴ * filterOp H τ

/-- Its expectation is the normalization denominator squared. -/
def weight (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) : ℝ :=
  ‖act (filterOp H τ) ψ‖ ^ 2

/-- The filter cannot annihilate a unit vector. -/
theorem weight_pos (H : Matrix ι ι ℂ) (τ : ℝ) {ψ : State ι} (hψ : ‖ψ‖ = 1) :
    0 < weight H τ ψ := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hne : ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [hψ]; norm_num)
  exact pow_pos (norm_pos_iff.mpr (act_ne_zero_of_isUnit (NormedSpace.isUnit_exp _) hne)) _

/-- The inverse filter has precisely the opposite exponent. -/
theorem invert (H : Matrix ι ι ℂ) (τ : ℝ) :
    filterOp H (-τ) * filterOp H τ = 1 := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  simp only [filterOp, neg_smul, neg_neg]
  rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

variable [Nonempty ι]

private theorem exp_bound (A : Matrix ι ι ℂ) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  have h := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A
  refine (norm_tsum_le_tsum_norm h).trans (Summable.tsum_le_tsum (fun i => ?_) h
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖A‖))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le A i) (by positivity)

/-- Uniform estimate for both signs of the filter. -/
theorem filter_norm {H : Matrix ι ι ℂ} (hH : ‖H‖ ≤ 1) {τ : ℝ} (ht : |τ| ≤ 1 / 2) :
    ‖filterOp H τ‖ ≤ Real.exp (1 / 2) := by
  refine (exp_bound _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, norm_neg, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hH (abs_nonneg _)).trans (by simpa using ht)

/-- The normalization penalty in the actual correlation identity is
bounded by `exp 2 < 8` at the step sizes in Equation (30). -/
theorem penalty {H : Matrix ι ι ℂ} (hH : ‖H‖ ≤ 1) {τ : ℝ} (ht : |τ| ≤ 1 / 2)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) :
    ‖effect H τ‖ ≤ Real.exp 2 * weight H τ ψ ∧
      Real.exp 2 * weight H τ ψ < 8 * weight H τ ψ := by
  have hmul : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h₀ : ‖effect H τ‖ ≤ Real.exp 1 := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, ← hmul]
    exact mul_self_le_mul_self (norm_nonneg _) (filter_norm hH ht)
  have h₁ : 1 ≤ Real.exp (1 / 2) * ‖act (filterOp H τ) ψ‖ := by
    have hl : ‖act (filterOp H (-τ)) (act (filterOp H τ) ψ)‖ ≤
        ‖filterOp H (-τ)‖ * ‖act (filterOp H τ) ψ‖ := Matrix.l2_opNorm_mulVec _ _
    rw [← act_mul, invert, act_one, hψ] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (filter_norm hH (by rwa [abs_neg]))
      (norm_nonneg _))
  have h₂ : 1 ≤ Real.exp 1 * weight H τ ψ := by
    have h := pow_le_pow_left₀ (by norm_num) h₁ 2
    rwa [one_pow, mul_pow, sq (Real.exp _), hmul] at h
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  constructor
  · have hl := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 1).le
    rw [mul_one, ← mul_assoc, ← he] at hl
    exact h₀.trans hl
  · apply mul_lt_mul_of_pos_right _ (weight_pos H τ hψ)
    rw [he]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

end Qatlib.Papers.QImagTime19.MainResults.FilterScale
