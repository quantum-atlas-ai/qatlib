/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Correlation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Certifying a Laurent polynomial by an integer residual bound
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}



/-- Real multiplier of one Laurent coefficient on the unit circle. -/
def weight (j : ℕ) (z : ℂ) : ℝ :=
  if j = 0 then 1 else (z^(j:ℤ) + z^(-(j:ℤ))).re

theorem real_sum (q : Fin n → ℝ) (z : ℂ) :
    (laurentEval q z).re = ∑ i, q i * weight i.val z := by
  unfold laurentEval
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val = 0 <;> simp [h,weight]

/-- Nonconstant terms contribute at most twice the absolute coefficient. -/
theorem weight_bound {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    |weight j z| ≤ 2 := by
  unfold weight
  split
  · norm_num
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  norm_num [hz]

/-- The coefficient discrepancy at zero covers the sum of the worst
possible discrepancies at all other frequencies. -/
theorem dominate [NeZero n] (q r : Fin n → ℝ) {e : ℝ} (he : 0 ≤ e)
    (h0 : 2*(n:ℝ)*e ≤ q 0-r 0)
    (hh : ∀ i : Fin n, i.val ≠ 0 → |q i-r i| ≤ e)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (laurentEval r z).re ≤ (laurentEval q z).re := by
  rw [real_sum,real_sum,← sub_nonneg,← sum_sub_distrib]
  let f := fun i : Fin n => (if i = 0 then 2*(n:ℝ)*e else 0) - 2*e
  have hf : (∑ i, f i) = 0 := by
    simp [f,sum_sub_distrib]
    ring
  apply le_trans hf.ge
  apply sum_le_sum
  intro i _
  by_cases h : i = 0
  · subst i
    simp [f,weight]
    linarith
  have hv : i.val ≠ 0 := fun he => h (Fin.ext he)
  have ht : |(q i-r i)*weight i.val z| ≤ e*2 := by
    rw [abs_mul]
    exact mul_le_mul (hh i hv) (weight_bound hz _) (abs_nonneg _) he
  rw [show f i = 0-2*e by simp only [f,ite_eq_right h]]
  linarith only [(abs_le.mp ht).1]

/-- Positive scaling does not change the sign of an evaluation. -/
theorem scaled {d : ℝ} (hd : 0 < d) (q : Fin n → ℝ) (z : ℂ)
    (h : 0 ≤ (laurentEval (fun j => d * q j) z).re) :
    0 ≤ (laurentEval q z).re := by
  rw [real_sum] at h ⊢
  simp_rw [mul_assoc] at h
  rw [← mul_sum] at h
  exact nonneg_of_mul_nonneg_right h hd

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
