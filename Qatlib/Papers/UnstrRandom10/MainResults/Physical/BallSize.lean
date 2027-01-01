/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Odds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cost of adding one Hamming layer

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace EndBand

variable {x y z : Bits n} {q r d μ : ℝ}


/-- The entropy decomposition on n coordinates. -/
theorem polynomial (h : Cut q) (n : ℕ) :
    (1+ratio q)^n = volume n * ratio q ^ ((n:ℝ)*q) := by
  have hq : 0 < q := by linarith [h.1]
  have hu : q < 1 := by linarith [h.2.1]
  rw [odds_formula hq hu,h.2.2,mul_pow,volume,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ) q,
    Real.rpow_mul_natCast h.ratio.1.le]

/-- The corrected original Hamming ball has cardinality at most 2^(0.49n). -/
theorem size (h : Cut q) (n : ℕ) : ((cheap n q).card:ℝ) ≤ volume n := by
  have e := cheap_moment n q h.ratio.1 h.ratio.2.1
  rw [polynomial h] at e
  exact le_of_mul_le_mul_right e (Real.rpow_pos_of_pos h.ratio.1 _)

/-- The same tilt pays only one inverse odds ratio for the extra layer. -/
theorem added_layer (h : Cut q) (n : ℕ) :
    ((widened n q).card:ℝ) ≤ 9*volume n := by
  have e := widened_moment n h
  rw [polynomial h,Real.rpow_add h.ratio.1,Real.rpow_one,mul_comm (_ ^ (_:ℝ))
    (ratio q),← mul_assoc] at e
  have eh := le_of_mul_le_mul_right e (Real.rpow_pos_of_pos h.ratio.1 _)
  calc
    _ ≤ ((widened n q).card:ℝ)*(9*ratio q) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) h.ratio.2.2
    _ = 9*(((widened n q).card:ℝ)*ratio q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left eh (by norm_num)

/-- The failure probability contains the same geometric factor for both events. -/
def decay (n : ℕ) := ((2:ℝ)^(-(1/50:ℝ)))^n

/-- Evaluating the two-site entropy bound. -/
theorem scaled_volume (n : ℕ) : (volume n)^2 / (2:ℝ)^n = decay n := by
  have h : (0:ℝ) < 2 := by norm_num
  unfold volume decay
  rw [← Real.rpow_mul_natCast h.le _ 2,← Real.rpow_mul_natCast h.le _ n,
    ← Real.rpow_natCast 2 n,← Real.rpow_sub h]
  congr 1
  ring

/-- Normalize the two-site bound without rounding the number of choices. -/
theorem two_cost (M : Finset (Bits n)) {a b : ℝ} (ha : 0 ≤ a)
    (h : (M.card:ℝ) ≤ b*volume n) :
    (2:ℝ)^n*a*(density M)^2 ≤ a*b^2*decay n := by
  have hp : 0 < (2:ℝ)^n := by positivity
  rw [← scaled_volume,density]
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  field_simp
  linarith [mul_le_mul_of_nonneg_left hh ha]

end EndBand

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
