/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.EndParameters
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.TermSites
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three row bounds on the stronger graph event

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


/-- Lower estimate in the low layer, retaining exactly the prescribed coefficient. -/
theorem low_row (h : Cut q) (hs : 9/10 ≤ s) (ht : s < 1)
    (hd : 1 ≤ d) (hr : 0 ≤ r) :
    ((1-s)/2*r+margin q s)*(factor q s*r) ≤
      ((1-s)/2*r+s*d)*(factor q s*r) - (1-s)/2*r := by
  have hp : 0 < factor q s := by linarith [factor_bound h hs ht]
  have ha : (s-margin q s)*factor q s = (1-s)/2 := by
    rw [margin_eq h hs ht,sub_sub_cancel,div_mul_cancel₀ _ hp.ne']
  have he := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ s*factor q s*r from mul_nonneg (mul_nonneg (by linarith) hp.le) hr)
  linarith [congrArg (fun a : ℝ => a*r) ha]

/-- Intermediate layer. There is no enhanced neighbor anywhere in this layer. -/
theorem middle_row (h : Cut q) (hs : 9/10 ≤ s) (ht : s < 1)
    (hd : r*q ≤ d) (hr : 25 ≤ r) :
    (1-s)/2*r+margin q s ≤ (1-s)/2*r+s*d - (1-s)/2*r := by
  have hb := mul_le_mul_of_nonneg_left h.1.le (by linarith : 0 ≤ s)
  have hw : 1/25 ≤ s*q-(1-s)/2 := by linarith
  have hu := mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ r)
  have hv := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ s)
  linarith [(margin_bounds h hs ht).2]

/-- Outside the enlarged set the additional unit of cost absorbs the
high-row deficit of (13), even with an enhanced neighbor. -/
theorem outer_row (h : Cut q) (hs : 9/10 ≤ s) (ht : s < 1)
    (hd : r*q+1 ≤ d) (hy : E ≤ r+factor q s*r) :
    (1-s)/2*r+margin q s ≤ (1-s)/2*r+s*d - (1-s)/2*E := by
  have hv := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ s)
  have hw := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ (1-s)/2)
  have hu : (1-s)/2*(r+factor q s*r) = s*q*r := by
    linear_combination r * factor_balance q ht
  linarith [(margin_bounds h hs ht).2]

end EndBand

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
