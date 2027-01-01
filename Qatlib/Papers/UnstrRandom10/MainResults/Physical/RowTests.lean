/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Ansatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform estimates on both sides of the Hamming threshold

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- Low-cost row. The upper bound on the hopping row sum pays at most
the permitted relative error times the amplified entry. -/
theorem inside_row (d m w t : ℝ) (hm : 0 ≤ m) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hs : t ≤ 1/6) (hd : d ≤ m*(2*t)+3*(2*(m*t^2))) :
    (1-(1/2+t))/2*(m-m*t)*3 ≤
    ((1-(1/2+t))/2*m+(1/2+t)*w)*3 - (1-(1/2+t))/2*d := by
  have h : d ≤ 3*m*t := by
    nlinarith [mul_nonneg (mul_nonneg hm ht) (show 0 ≤ 1-6*t by linarith)]
  have h' : 0 ≤ (1-(1/2+t))/2 := by linarith
  linarith [mul_le_mul_of_nonneg_left h h',mul_nonneg (by linarith : 0 ≤ 1/2+t) hw]

/-- Outside the low set, the diagonal potential covers even the maximal
number of high-amplitude neighbors allowed by the same event. -/
theorem outside_row (d m w t : ℝ) (hm : 0 ≤ m) (hw : m*((1-t)/2) ≤ w) (ht : 0 ≤ t)
    (hs : t ≤ 1/6) (hd : d ≤ m*(2*t)+3*(2*(m*t^2))) :
    (1-(1/2+t))/2*(m-m*t)*(2*t) ≤
    ((1-(1/2+t))/2*m+(1/2+t)*w)*(2*t) - (1-(1/2+t))/2*d := by
  have h' : 0 ≤ (1-(1/2+t))/2 := by linarith
  have he := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (1/2+t)*(2*t))
  have hp := mul_nonneg (mul_nonneg hm (sq_nonneg t)) (by positivity : 0 ≤ 1/2+t)
  linarith [mul_le_mul_of_nonneg_left hd h']

/-- Rescale (6) to values 3 and 2t to avoid denominators near t=0. -/
def criticalTest (π : Equiv.Perm (Bits n)) := test (basin n) π 3 (2*fraction n)

/-- The true field satisfies the desired inequality at every coordinate. -/
theorem critical_rows (hn : 0 < n) (hs : fraction n ≤ 1/6) (hπ : ¬largeBasin n π)
    (x : Bits n) :
    (1-critical n)/2*(n-n*fraction n)*criticalTest π x ≤
      (model π (critical n) *ᵥ criticalTest π) x := by
  have ht := fraction_pos hn
  have he := test_sum_le (basin n) π (by norm_num : (0:ℝ)≤3)
    (by positivity : 0 ≤ 2*fraction n) x (basin_neighbors hπ x)
  rw [← fraction_sq hn] at he
  rw [model,field_action]
  by_cases hx : π.symm x ∈ basin n
  · have hu : criticalTest π x = 3 := by simp [criticalTest,test,hx]
    rw [hu]
    exact inside_row _ _ _ _ (Nat.cast_nonneg n) (cost_range π x).1 ht.le hs he
  · have hu : criticalTest π x = 2*fraction n := by simp [criticalTest,test,hx]
    have hw := lt_of_not_ge (mt (cheap_cost π x ((1-fraction n)/2)).mpr hx)
    rw [hu]
    exact outside_row _ _ _ _ (Nat.cast_nonneg n) hw.le ht.le hs he

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
