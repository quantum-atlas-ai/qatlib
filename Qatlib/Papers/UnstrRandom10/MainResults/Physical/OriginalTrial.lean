/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.EnergyLimit
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.EndParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The literal coefficient and trial vector of equations (6) and (7)

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace PageEleven

open EndBand

/-- The unrounded threshold for the low-energy shell. -/
def cutoff (n : ℕ) := (1-fraction n)/2

/-- The page-eleven choice of λ, retaining the rounded integer k. -/
def coefficient (n : ℕ) := 1/((quota n:ℝ)-1)*factor (cutoff n) (critical n)

/-- Equation (6) in its original normalization. -/
def state (π : Equiv.Perm (Bits n)) := test (basin n) π (coefficient n*n) 1

/-- The factor k−1 is positive and never exceeds twice the square root. -/
theorem divisor (hn : 0 < n) :
    0 < (quota n:ℝ)-1 ∧ (quota n:ℝ)-1 ≤ 2*Real.sqrt n := by
  have hs : 1 ≤ Real.sqrt (n:ℝ) := by
    have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt ht
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 2*Real.sqrt (n:ℝ) by positivity)
  change (quota n:ℝ) < _ at hu
  constructor <;> linarith [quota_lower n]

/-- Exact cancellation used for the outside rows. -/
theorem balance (hn : 0 < n) (hs : fraction n ≤ 1/6) :
    (1-critical n)/2*(coefficient n*((quota n:ℝ)-1)+1) = critical n*cutoff n := by
  have h : coefficient n*((quota n:ℝ)-1) = factor (cutoff n) (critical n) := by
    rw [coefficient,mul_right_comm,one_div,inv_mul_cancel₀ (divisor hn).1.ne',one_mul]
  rw [h,factor_balance _ (show critical n < 1 by unfold critical;linarith)]

/-- A rational lower bound replaces the printed series expansion. -/
theorem factor_lower (hs : fraction n ≤ 1/6) :
    3*fraction n ≤ factor (cutoff n) (critical n) := by
  have ht : critical n < 1 := by unfold critical; linarith
  have ha := factor_balance (cutoff n) ht
  apply le_of_mul_le_mul_left _ (show 0 < (1-critical n)/2 by linarith)
  unfold critical cutoff at *
  nlinarith [sq_nonneg (fraction n)]

/-- The enhanced value times n^(−1/4) is at least 3/2. -/
theorem enhanced (hn : 0 < n) (hs : fraction n ≤ 1/6) :
    3/2 ≤ coefficient n*n*fraction n := by
  have h := (divisor hn).1
  have ht := fraction_pos hn
  have he := mul_le_mul_of_nonneg_right (factor_lower hs)
    (show 0 ≤ (n:ℝ)*fraction n by positivity)
  rw [coefficient,one_div,mul_assoc,mul_assoc,inv_mul_eq_div]
  rw [le_div_iff₀ h]
  nlinarith [fraction_sq hn,(divisor hn).2]

/-- The trial really does increase the weight of the designated shell. -/
theorem larger (hn : 0 < n) (hs : fraction n ≤ 1/6) : 1 < coefficient n*n := by
  have he := enhanced hn hs
  exact lt_of_mul_lt_mul_right (by linarith : 1*fraction n < coefficient n*n*fraction n)
    (fraction_pos hn).le

end PageEleven

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
