/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Smoothing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The inverse hyperbolic sine integrates the slope correction exactly
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

variable {u v a b c d p m L : ℝ} {n : ℕ}

/-- Primitive of one smooth correction pole. -/
def logWeight (d a u : ℝ) := d^2*arsinh ((u-a)/d)

/-- Its derivative has order d at the turning point and inverse
distance times d² farther away. -/
theorem logWeight_deriv (hd : 0 < d) (a u : ℝ) :
    HasDerivAt (logWeight d a) (bump d (u-a)) u := by
  have he : √(1+((u-a)/d)^2) = modulus d (u-a)/d := by
    rw [show 1+((u-a)/d)^2 = (d^2+(u-a)^2)/d^2 by field_simp,
      sqrt_div' _ (sq_nonneg _),sqrt_sq hd.le,modulus]
  have hh := (hasDerivAt_arsinh ((u-a)/d)).comp u
    (((hasDerivAt_id' u).sub_const a).div_const d)
  convert hh.const_mul (d^2) using 1
  · rfl
  rw [he,bump]
  have hp := modulus_pos hd (u-a)
  field_simp

private theorem inverse_bound (hn : 3 ≤ n) (hu : |u| ≤ n) :
    |arsinh u| ≤ 2*log n := by
  have ht : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : |arsinh u| = arsinh |u| := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (arsinh_nonneg_iff.mpr h)]
    rw [abs_of_nonpos h,arsinh_neg,abs_of_nonpos (arsinh_nonpos_iff.mpr h)]
  rw [h₁,← show log ((n:ℝ)^2) = 2*log n by rw [log_pow];norm_num,
    ← exp_le_exp,exp_arsinh,exp_log (by positivity)]
  have hh : √(1+|u|^2) ≤ 1+|u| :=
    sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [abs_nonneg u]⟩
  nlinarith only [hh,ht,hu]

/-- At the scale d²=K/n and n sufficiently large, the logarithmic
bound multiplies by K after rescaling by the lattice size. -/
theorem logWeight_bound (hn : 3 ≤ n) (hd : 1/(n:ℝ) ≤ d) (hu : |u-a| ≤ 1) :
    |logWeight d a u| ≤ d^2*(2*log n) := by
  have hp := lt_of_lt_of_le (show 0 < 1/(n:ℝ) by positivity) hd
  have he : |(u-a)/d| ≤ n := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact hu.trans ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mp hd)
  rw [logWeight,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (inverse_bound hn he) (sq_nonneg _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
