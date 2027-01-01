/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.LowSites
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A centered Hamming moment bound without a normal approximation

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- The exact exponential moment of the centered weight under counting. -/
theorem signed_moment (n : ℕ) (t : ℝ) :
    (∑ x : Bits n, Real.exp (t*(n-2*weight x))) =
    (2:ℝ)^n * (Real.cosh t)^n := by
  have step (x : Bits n) : Real.exp (t*(n-2*weight x)) =
      Real.exp (n*t) * Real.exp (-2*t) ^ weight x := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  simp_rw [step]
  rw [← Finset.mul_sum,weight_poly,Real.exp_nat_mul,← mul_pow,← mul_pow]
  congr 1
  rw [mul_add,mul_one,← Real.exp_add,show t + -2*t = -t by ring,Real.cosh_eq]
  ring

/-- A uniform upper bound on the cardinality of the low Hamming ball. -/
theorem cheap_count (n : ℕ) (ht : 0 ≤ t) :
    ((cheap n ((1-t)/2)).card:ℝ) ≤ (2:ℝ)^n * Real.exp (-(n*t^2)/2) := by
  let S := cheap n ((1-t)/2)
  have hh : (S.card:ℝ) * Real.exp (n*t^2) ≤ (2:ℝ)^n * Real.exp (n*(t^2/2)) := by
    calc
      _ = ∑ _x ∈ S, Real.exp (n*t^2) := by simp
      _ ≤ ∑ x ∈ S, Real.exp (t*(n-2*weight x)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hc : (weight x:ℝ) ≤ n*((1-t)/2) := (Finset.mem_filter.mp hx).2
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hc ht]
      _ ≤ ∑ x : Bits n, Real.exp (t*(n-2*weight x)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
      _ ≤ _ := by
        rw [signed_moment,Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq t) _) (by positivity)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (n*t^2))
  rw [mul_assoc,← Real.exp_add,show -(n*t^2)/2 + n*t^2 = (n:ℝ)*(t^2/2) by ring]
  exact hh

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
