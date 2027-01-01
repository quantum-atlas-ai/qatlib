/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Turning fixed normalization factors into powers of the size
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

variable {u v a b c d p m L : ℝ} {n : ℕ}

open Filter

/-- Any fixed real loss is eventually no larger than one logarithmic unit. -/
theorem log_absorb (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

/-- Collect an integer power of n in an exponential with a logarithmic correction. -/
theorem power_exp (hn : 0 < n) (k : ℕ) (u v : ℝ) :
    (n:ℝ)^k*exp (u+v*log n) = exp (u+(v+k)*log n) := by
  have he : exp ((k:ℝ)*log n) = (n:ℝ)^k := by
    rw [← log_pow,exp_log (by positivity)]
  rw [← he,← exp_add]
  congr 1
  ring

private theorem inverse_loss (hu : 0 ≤ u) (hv : u ≤ 1) :
    u/2 ≤ 1-exp (-u) := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp u)
    (show 0 ≤ 1-u/2 by linarith only [hv])
  rw [exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith only [he,hu,hv]

/-- The loss in the zero-boundary comparison is polynomial. -/
theorem cut_factor (hn : 16 ≤ n) :
    1 ≤ (n:ℝ)^3*(1-exp (-(1/(2*(n:ℝ)))))^2 := by
  have hN : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  have hd : 1/(2*(n:ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith only [hN])
  have he := inverse_loss (by positivity) hd
  have hh : 1 ≤ 4*(n:ℝ)*(1-exp (-(1/(2*(n:ℝ))))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (show 0 ≤ 4*(n:ℝ) by positivity))
    rw [show 1/(2*(n:ℝ))/2 = 1/(4*n) by ring,mul_one_div]
    exact le_of_eq (div_self (by positivity)).symm
  have hk := pow_le_pow_left₀ zero_le_one hh 2
  rw [one_pow,mul_pow] at hk
  apply hk.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right hN (sq_nonneg (n:ℝ))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
