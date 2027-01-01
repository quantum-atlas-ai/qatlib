/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.CriticalScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cost of the finite union over sites and bit sets

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


open scoped Topology

/-- The event whose complement supplies a uniform upper bound on the local counts. -/
def largeBasin (n : ℕ) := crowded (basin n) (quota n)

/-- A finite exponential bound on a crowd at any root. -/
theorem crowd_exp (hn : 0 < n) :
    chance (largeBasin n) ≤
    Real.exp (n * Real.log 2 + quota n * Real.log n - n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := crowded_le (basin n) (quota n)
  have hc : (n.choose (quota n):ℝ) ≤ (n:ℝ)^(quota n) := by exact_mod_cast Nat.choose_le_pow _ _
  refine h.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity))
    (pow_le_pow_left₀ (show 0 ≤ density (basin n) by unfold density; positivity)
      (basin_density hn) (quota n)) (by unfold density; positivity) (by positivity)).trans ?_
  have ha : (2:ℝ)^n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have hb : (n:ℝ)^(quota n) = Real.exp (quota n * Real.log n) := by
    rw [Real.exp_nat_mul,Real.exp_log hp]
  rw [ha,hb,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [Real.sq_sqrt hp.le,mul_le_mul_of_nonneg_right (quota_lower n) (Real.sqrt_nonneg (n:ℝ))]

/-- Strictly positive reserve between the boundary exponent and the number of roots. -/
theorem reserve : 0 < 1-Real.log 2 := by
  have a := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)
  linarith

/-- The combinatorial prefactor contributes sublinear logarithm. -/
theorem quota_log : ∀ᶠ n : ℕ in atTop,
    (quota n:ℝ) * Real.log n ≤ ((1-Real.log 2)/2)*n := by
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have hh := ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < (1-Real.log 2)/6 from
    div_pos reserve (by norm_num))), eventually_gt_atTop 0] with n h hn
  change Real.log n/(n:ℝ)^(1/2:ℝ) < _ at h
  rw [← Real.sqrt_eq_rpow] at h
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := (div_lt_iff₀ (Real.sqrt_pos_of_pos hp)).mp h
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  calc
    _ ≤ 3*Real.sqrt n*((1-Real.log 2)/6*Real.sqrt n) :=
      mul_le_mul (quota_upper hn) he.le hl (by positivity)
    _ = _ := by
      rw [show 3*Real.sqrt n*((1-Real.log 2)/6*Real.sqrt n) =
        (1-Real.log 2)/2*(Real.sqrt n)^2 by ring,Real.sq_sqrt hp.le]

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
