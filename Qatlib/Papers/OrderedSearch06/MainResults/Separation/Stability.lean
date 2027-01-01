/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quadratic error bound for rounded cosine moments
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

variable {D : ℕ} {x : ℤ}

/-- The unit-circle recurrence for the real part of a power. -/
theorem mode_step {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    (z^(j+2)).re = 2 * z.re * (z^(j+1)).re - (z^j).re := by
  have hu : star z * z = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have he : z^(j+2) = ((2 * z.re : ℝ) : ℂ) * z^(j+1) - z^j := by
    rw [← Complex.add_conj]
    change _ = (z + star z) * _ - _
    rw [add_mul,pow_succ z (j+1),pow_succ z j,mul_comm (z^j) z,← mul_assoc (star z),hu]
    ring
  rw [he,Complex.sub_re,Complex.re_ofReal_mul]

/-- Error measured in the integer output units of the recurrence. -/
def discrepancy (D : ℕ) (x : ℤ) (j : ℕ) : ℝ :=
  sample D x j - D * (point D x ^ j).re

/-- For a second order recurrence, subtract the preceding error rotated
by the sampling point. Only one new rounding error is then accumulated. -/
theorem rotated_step {z : ℂ} (a b c : ℝ) :
    (c : ℂ) - z * b =
      star z * ((b : ℂ) - z * a) + ((c - 2*z.re*b + a : ℝ) : ℂ) +
      (star z*z - 1) * a := by
  rw [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,← Complex.add_conj,Complex.star_def]
  ring

/-- The rotated discrepancy stays below the number of rounding steps.
This bound has no small denominator when the sample is close to ±1. -/
theorem rotated_error (hd : 0 < D) (hx : |x| ≤ (D : ℤ)) (j : ℕ) :
    ‖(discrepancy D x (j+1) : ℂ) - point D x * (discrepancy D x j : ℂ)‖ ≤ j := by
  have hp : (D : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu : star (point D x) * point D x = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,point_norm]; norm_num
  induction j with
  | zero =>
    simp [discrepancy,sample,point_re hd hx,mul_div_cancel₀ _ hp]
  | succ j ih =>
    have h : |discrepancy D x (j+2) -
        2 * (point D x).re * discrepancy D x (j+1) + discrepancy D x j| ≤ 1 := by
      have he := mode_step (point_norm D x) j
      unfold discrepancy
      rw [he]
      convert step_error hd x j using 2
      rw [point_re hd hx]
      ring
    rw [rotated_step,hu,sub_self,zero_mul,add_zero]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_star,point_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      Nat.cast_succ]
    exact add_le_add ih h

/-- The total output error is bounded uniformly, with endpoints included. -/
theorem accuracy (hd : 0 < D) (hx : |x| ≤ (D : ℤ)) (j : ℕ) :
    |(sample D x j : ℝ) - D * (point D x ^ j).re| ≤ (j : ℝ)^2 := by
  change |discrepancy D x j| ≤ _
  induction j with
  | zero => simp [discrepancy,sample]
  | succ j ih =>
    have h := norm_le_norm_sub_add (discrepancy D x (j+1) : ℂ)
      (point D x * (discrepancy D x j : ℂ))
    rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,point_norm,one_mul,Complex.norm_real,
      Real.norm_eq_abs] at h
    refine h.trans ((add_le_add (rotated_error hd hx j) ih).trans ?_)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
