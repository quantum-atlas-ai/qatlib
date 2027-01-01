/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Expansion.Sine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A two-sided remainder bound valid at positive and negative angles
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Expansion

open scoped BigOperators Nat

variable {n k D : ℕ}

open Set

/-- All derivatives of the real sine are bounded by one. -/
theorem sine_derivative (m : ℕ) (x : ℝ) :
    |iteratedDeriv m Real.sin x| ≤ 1 := by
  rcases Nat.even_or_odd m with h|h
  · obtain ⟨j,rfl⟩ := h
    rw [← two_mul,Real.iteratedDeriv_even_sin,Pi.mul_apply,Pi.pow_apply]
    simpa [abs_mul] using Real.abs_sin_le_one x
  · obtain ⟨j,rfl⟩ := h
    rw [Real.iteratedDeriv_odd_sin,Pi.mul_apply,Pi.pow_apply]
    simpa [abs_mul] using Real.abs_cos_le_one x

/-- Equation (28) for a scalar argument and both signs. At odd order
use the missing even power to keep the exponent k+2 in the error. -/
theorem sine_error (hk : Odd k) (x : ℝ) :
    |Real.sin x - approx k x| ≤ |x|^(k+2) / ((k+2)! : ℝ) := by
  by_cases hx : 0 = x
  · subst x
    rw [approx_zero,Real.sin_zero,sub_zero,abs_zero]
    positivity
  have hu := uniqueDiffOn_uIcc hx
  have hd : ContDiffOn ℝ (↑(k+1:ℕ)+1) Real.sin (uIcc 0 x) := Real.contDiff_sin.contDiffOn
  have hg : DifferentiableOn ℝ (iteratedDerivWithin (k+1) Real.sin (uIcc 0 x))
      (uIoo 0 x) := by
    refine (hd.differentiableOn_iteratedDerivWithin ?_ hu).mono uIoo_subset_uIcc_self
    exact_mod_cast Nat.lt_succ_self (k+1)
  obtain ⟨y,hy,h⟩ := taylor_mean_remainder_lagrange hx Real.contDiff_sin.contDiffOn hg
  rw [approx_eq hx,skip_even hk,iteratedDerivWithin_eq_iteratedDeriv hu
    Real.contDiff_sin.contDiffAt (uIoo_subset_uIcc_self hy),sub_zero] at h
  rw [h,abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((k+2)! : ℝ))]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (sine_derivative _ _)) (by positivity)

end Qatlib.Papers.QAOABddOcc14.MainResults.Expansion
