/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform exponential errors for one side of a row
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

variable {u v a b c d p m L : ℝ} {n : ℕ}

private theorem one_sided (hu : u ≤ L) (v : ℝ) :
    exp u-exp v ≤ exp L*|u-v| := by
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (v-u)) (exp_pos u).le
  rw [← exp_add,show u+(v-u) = v by ring] at ht
  have hh := mul_le_mul_of_nonneg_left (le_abs_self (u-v)) (exp_pos u).le
  exact le_trans (by linarith only [ht,hh])
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) (abs_nonneg _))

/-- Lipschitz estimate for the exponential of two slopes on a common bounded interval. -/
theorem exp_change (hu : |u| ≤ L) (hv : |v| ≤ L) :
    |exp u-exp v| ≤ exp L*|u-v| := by
  have h := one_sided ((abs_le.mp hv).2) u
  rw [abs_sub_comm v u] at h
  exact abs_le.mpr ⟨by linarith only [h],one_sided ((abs_le.mp hu).2) v⟩

/-- Contribution of a single kinetic neighbor in a ratio test.
The exponential factor may have either sign in its exponent. -/
theorem neighbor_change (ha : |a-b| ≤ c/n) (hb : |b| ≤ 2) (hu : |u| ≤ L) (hv : |v| ≤ L)
    (he : |u-v| ≤ L/n) :
    |a*exp u-b*exp v| ≤ ((c+2*L)*exp L)/n := by
  have h₁ : |(a-b)*exp u| ≤ c/n*exp L := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul ha (exp_le_exp.mpr (le_abs_self _ |>.trans hu)) (exp_pos _).le
      ((abs_nonneg _).trans ha)
  have h₂ : |b*(exp u-exp v)| ≤ 2*(exp L*(L/n)) := by
    rw [abs_mul]
    exact mul_le_mul hb ((exp_change hu hv).trans (mul_le_mul_of_nonneg_left he (exp_pos _).le))
      (abs_nonneg _) (by norm_num)
  rw [show a*exp u-b*exp v = (a-b)*exp u+b*(exp u-exp v) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The same error bound for both signs of the exponent. -/
theorem neighbor_signed (ha : |a-b| ≤ c/n) (hb : |b| ≤ 2) (hu : |u| ≤ L) (hv : |v| ≤ L)
    (he : |u-v| ≤ L/n) (hd : |d| = 1) :
    |a*exp (d*u)-b*exp (d*v)| ≤ ((c+2*L)*exp L)/n := by
  refine neighbor_change ha hb ?_ ?_ ?_
  · rwa [abs_mul,hd,one_mul]
  · rwa [abs_mul,hd,one_mul]
  rwa [← mul_sub,abs_mul,hd,one_mul]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
