/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Mean
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The interval of angles and the finite degree dependence in Equation (50)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Signs

variable {n : ℕ}

open Readout Incidence
open Real (pi)
open scoped BigOperators

variable {T : Finset (Triple n)} {p q : Triple n}

variable {D : ℕ} {γ : ℝ}

/-- The source sandwich for nonnegative sine and cosine. This includes
the positive angle at which Section III uses the lower bound. -/
theorem equation50 (hb : bounded T D) (hs : 0 ≤ Real.sin γ) (hc : 0 ≤ Real.cos γ) :
    T.card / (2:ℝ) * Real.sin γ * Real.cos γ ^ (3*D) ≤ meanExp T (-γ) (pi/4) ∧
      meanExp T (-γ) (pi/4) ≤ T.card / (2:ℝ) * Real.sin γ := by
  rw [exact_mean]
  have hl := Real.cos_le_one γ
  constructor
  · calc
      _ = 1/2 * ∑ _p ∈ T, Real.sin γ * Real.cos γ ^ (3*D) := by
        rw [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ hs
        exact pow_le_pow_of_le_one hc hl (near_card hb hp)
  · calc
      _ ≤ 1/2 * ∑ _p ∈ T, Real.sin γ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum fun p _ => mul_le_of_le_one_right hs ?_
        exact pow_le_one₀ hc hl
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

/-- A negative angle can reverse the proposed upper bound. The exact
formula for the reverse sign follows without a monotonicity condition. -/
theorem mean_odd (T : Finset (Triple n)) (γ : ℝ) :
    meanExp T γ (pi/4) = -meanExp T (-γ) (pi/4) := by
  have h := exact_mean T (-γ)
  simp only [neg_neg,Real.sin_neg,Real.cos_neg,neg_mul,Finset.sum_neg_distrib] at h
  rw [h,exact_mean,mul_neg]

/-- Sharp lower end of (50) when every central term meets 3D
one-site neighbours, for instance in a regular linear system. -/
theorem sharp (T : Finset (Triple n)) (D : ℕ)
    (h : ∀ p ∈ T, (near T p).card = 3*D) (γ : ℝ) :
    meanExp T (-γ) (pi/4) =
      T.card / (2:ℝ) * Real.sin γ * Real.cos γ ^ (3*D) := by
  rw [exact_mean]
  calc
    _ = 1/2 * ∑ _p ∈ T, Real.sin γ * Real.cos γ ^ (3*D) := by
      congr 1
      exact Finset.sum_congr rfl fun p hp => by rw [h p hp]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul];ring

end Qatlib.Papers.QAOABddOcc14.MainResults.Signs
