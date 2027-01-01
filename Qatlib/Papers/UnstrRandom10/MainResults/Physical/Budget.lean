/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.GapCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite tail inequality for the minimum gap

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace Crossing

variable {x y z : Bits n} {g d r : ℝ}


/-- For every positive test scale through one, the large-gap probability
times the volume and the cube of the scale has a polynomial upper bound. -/
theorem budget (hn : 0 < n) (hg : 0 < g) (h1 : g ≤ 1) :
    ((2:ℝ)^n*g^3) * chance (fun π : Equiv.Perm (Bits n) => g < minGap π) ≤
      144*(n:ℝ)^4 := by
  have he := mul_le_mul_of_nonneg_right (grid_cost hn hg h1)
    (by positivity : (0:ℝ)≤16*g)
  have hc := (le_div_iff₀ hg).mp (cuts_upper hn hg h1)
  have hh := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 16*(n:ℝ)^3)
  linarith

/-- The exponential scale from Theorem 2 with the polynomial prefactor removed. -/
def thin (n : ℕ) : ℝ := (2:ℝ)^(-(n:ℝ)/6)

/-- Exact conversion of the cubic threshold to a square-root volume factor. -/
theorem inverse_scale (n : ℕ) :
    ((2:ℝ)^n*thin n^3) * ((2:ℝ)^(-(1/2:ℝ)))^n = 1 := by
  have h : (0:ℝ) < 2 := by norm_num
  unfold thin
  rw [← Real.rpow_mul_natCast h.le _ 3,← Real.rpow_mul_natCast h.le _ n,
    ← Real.rpow_natCast 2 n,← Real.rpow_add h,← Real.rpow_add h]
  convert! Real.rpow_zero (2:ℝ) using 2
  ring

/-- Quantitative large-gap estimate at the smaller exponential threshold. -/
theorem thin_tail (hn : 0 < n) :
    chance (fun π : Equiv.Perm (Bits n) => thin n < minGap π) ≤
      144*(n:ℝ)^4 * ((2:ℝ)^(-(1/2:ℝ)))^n := by
  have hp : 0 < thin n := by unfold thin; positivity
  have h1 : thin n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (2:ℝ)^n*thin n^3)
  rw [mul_left_comm _ (144*(n:ℝ)^4),inverse_scale,mul_one]
  exact budget hn hp h1

end Crossing

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
