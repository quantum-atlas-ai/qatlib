/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Spread.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Numerical bounds for an instance with small sampling slack
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Spread

variable {n : ℕ}
open scoped BigOperators
open Readout Physical GridBound

variable {D m k : ℕ} {A : E3Instance n}

open Real (sqrt log)

variable (hd : 0 < D) (hx : 10^9 ≤ log D) (hm : slack D m < 2)

include hd hx hm in
/-- Small slack forces a definite upper bound on the equation count. -/
theorem few : (m:ℝ) < 40400 * sqrt D * log D := by
  have hl : 0 < log D := by linarith only [hx]
  unfold slack at hm
  linarith only [(div_lt_iff₀ (by positivity)).mp hm]

include hd hx hm in
/-- In this regime (45) asks for at most half a standard deviation of
the centered score under a uniform draw. -/
theorem modest : gain D m ≤ sqrt m / 4 := by
  have hl : 1 ≤ log D := by linarith only [hx]
  have hs : 1 ≤ sqrt D := Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1 ≤ D from hd))
  have hg : 100 ≤ sqrt D * log D := by
    nlinarith only [hx,mul_le_mul_of_nonneg_right hs (show 0 ≤ log D by linarith only [hl])]
  have h₁ : 4 * sqrt m ≤ 101 * sqrt D * log D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [few hd hx hm,hg,mul_le_mul_of_nonneg_right hg
      (show 0 ≤ sqrt D * log D by positivity)]
  unfold gain
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg (m:ℝ)),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]

include hd hx hm in
/-- All sampled phases remain close enough to preserve a positive fraction
of the mass of that tail. -/
theorem tiny {γ : ℝ} (hg : |γ| ≤ width D) : γ^2 / 4 * m ≤ 1/32768 := by
  have hl : 0 < log D := by linarith only [hx]
  have hs : 4000000 * log D ≤ sqrt D := by
    have hp : 0 < (D:ℝ) := by exact_mod_cast hd
    rw [← Real.exp_log hp, ← Real.exp_half, Real.log_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (log D/2) (by positivity) 2)
    norm_num [Nat.factorial]
    nlinarith only [hl,mul_le_mul_of_nonneg_right hx hl.le]
  have hi := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hi
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hi
    (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg (α := ℝ) m)) ?_
  unfold width
  field_simp
  nlinarith only [few hd hx hm,mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (D:ℝ)),
    mul_pos (Real.sqrt_pos_of_pos (show 0 < (D:ℝ) by positivity)) hl]

end Qatlib.Papers.QAOABddOcc14.MainResults.Spread
