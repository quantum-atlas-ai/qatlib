/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapResonance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strict curvature margin for the right well
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Set
variable {s p D : ℝ}

/-- Loss from the negative curvature of the cubic after subtracting
its tangent, on weights at least three sevenths of the size. -/
def loss (p : ℝ) := max 0 (2-7*p/3)

/-- Possible excess of the product-state mean above the value of
the cubic evaluated at its mean weight, at order n squared. -/
def excess (p : ℝ) := max 0 ((7*p-5)/2)*p*(1-p)

/-- The curvature loss is nonnegative. -/
theorem loss_nonneg (p : ℝ) : 0 ≤ loss p := le_max_left _ _

/-- The excess estimate is nonnegative for physical biases. -/
theorem excess_nonneg (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ excess p :=
  mul_nonneg (mul_nonneg (le_max_left _ _) hp.1.le) (sub_nonneg.mpr hp.2.le)

private theorem total_loss (hp : p ∈ Ico (1/2:ℝ) 1) :
    (2*p-1)*(3/2*loss p+excess p) ≤ 5/6*fall p := by
  have hr : 0 ≤ 2*p-1 := by linarith [hp.1]
  have hq := sub_pos.mpr hp.2
  by_cases ha : 2-7*p/3 ≤ 0
  · have hb : max 0 ((7*p-5)/2)*p ≤ 1 :=
      (mul_le_mul_of_nonneg_right (max_le (by norm_num : (0:ℝ) ≤ 1) (by linarith [hp.2]))
        (by linarith [hp.1] : 0 ≤ p)).trans (by simpa using hp.2.le)
    have hc := mul_le_mul_of_nonneg_right hb hq.le
    rw [loss,max_eq_left ha,mul_zero,zero_add,excess,fall]
    linarith only [mul_le_mul_of_nonneg_left hc hr,sq_nonneg (1-p),mul_nonneg hr hq.le]
  rw [loss,max_eq_right (le_of_not_ge ha),excess,fall]
  by_cases hb : (7*p-5)/2 ≤ 0
  · rw [max_eq_left hb]
    linarith only [sq_nonneg (49*p-32)]
  rw [max_eq_right (le_of_not_ge hb)]
  have hc : (7*p-5)/2*p*(1-p) ≤ (7*p-5)/8 := by
    linarith only [mul_nonneg (le_of_not_ge hb) (sq_nonneg (p-1/2))]
  linarith only [mul_le_mul_of_nonneg_left hc hr,sq_nonneg (112*p-77)]

/-- Together the binomial uncertainty loss and product-state excess
use at most five sixths of the one-particle level spacing. -/
theorem Matched.allowance (h : Matched s p D) (hs : s ∈ Ico (0:ℝ) 1) :
    s*(3/2*loss p+excess p) ≤ 5/6*D := by
  rcases h.1.1.eq_or_lt with he|he
  · have hz : s = 0 := by
      have hh := h.2.2
      rw [← he,fall] at hh
      linarith
    have hd := h.positive hs.2
    rw [hz,zero_mul]
    positivity
  apply le_of_mul_le_mul_right _ (show 0 < 2*p-1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left (total_loss h.1) hs.1,h.2.2]

/-- The form comparison retains a positive coefficient on the
kinetic term after paying for the cubic remainder. -/
theorem Matched.loss_bound (h : Matched s p D) (hs : s ∈ Ico (0:ℝ) 1) :
    s*loss p ≤ 5/9*D := by
  linarith only [h.allowance hs,mul_nonneg hs.1 (excess_nonneg h.interior)]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
