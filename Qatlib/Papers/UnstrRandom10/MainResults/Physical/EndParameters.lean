/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.EndEvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The time dependent coefficient in equations (13) and (14)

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


/-- Trial enhancement coefficient of page 15, used below s=1. -/
def factor (q s : ℝ) := 2*s*q/(1-s)-1

/-- The rational lower bound on page 16, defined at s=1 as well. -/
def margin (q s : ℝ) := (s^2*(1+4*q)-1)/(2*s*(1+2*q)-2)

/-- The chosen coefficient is positive throughout its domain. -/
theorem factor_bound (h : Cut q) (hs : 9/10 ≤ s) (ht : s < 1) :
    4/5 ≤ factor q s := by
  have hq := mul_le_mul_of_nonneg_left h.1.le (by linarith : 0 ≤ s)
  rw [factor,le_sub_iff_add_le,le_div_iff₀ (by linarith : 0 < 1-s)]
  linarith

/-- Cancellation of the large-order terms, and the source of the
missing bound when only the original threshold is used. -/
theorem factor_balance (q : ℝ) (ht : s < 1) :
    (1-s)/2*(factor q s+1) = s*q := by
  rw [factor,sub_add_cancel]
  field_simp

/-- The printed high-row estimate itself gives only (1−s)/2. -/
theorem high_row_value (q m : ℝ) (ht : s < 1) :
    s*m*q-(1-s)/2*(m*(factor q s+1)-1) = (1-s)/2 := by
  linear_combination -m * factor_balance q ht

/-- Equation (14) gives the other row class. -/
theorem margin_eq (h : Cut q) (hs : 9/10 ≤ s) (ht : s < 1) :
    margin q s = s-(1-s)/2/factor q s := by
  have hm : 0 < factor q s := by linarith [factor_bound h hs ht]
  have hh : 0 < 2*s*(1+2*q)-2 := by
    nlinarith [mul_le_mul_of_nonneg_left h.1.le (by linarith : 0 ≤ s)]
  have hv := factor_balance q ht
  have hd : 2*s*(1+2*q)-2 = 2*(1-s)*factor q s := by linarith
  have hx : (1-s)/2/factor q s * (2*s*(1+2*q)-2) = (1-s)^2 := by
    rw [hd, mul_comm (2*(1-s)),← mul_assoc,div_mul_cancel₀ _ hm.ne']
    ring
  rw [margin,div_eq_iff hh.ne',sub_mul,hx]
  ring

/-- The claimed lower bound exceeds the desired constant uniformly. -/
theorem margin_bounds (h : Cut q) (hs : 9/10 ≤ s) (ht : s < 1) :
    67/80 ≤ margin q s ∧ margin q s ≤ s := by
  have hm := factor_bound h hs ht
  have hp : 0 < factor q s := by linarith
  rw [margin_eq h hs ht]
  have hd : (1-s)/2/factor q s ≤ 1/16 := by
    rw [div_le_iff₀ hp]
    linarith
  exact ⟨by linarith, sub_le_self _ (div_nonneg (by linarith) hp.le)⟩

/-- At the endpoint the rational expression is well defined and equals the true gap. -/
theorem margin_end (h : Cut q) : margin q 1 = 1 := by
  rw [margin,div_eq_iff (by linarith [h.1] : 2*1*(1+2*q)-2 ≠ 0)]
  ring

end EndBand

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
