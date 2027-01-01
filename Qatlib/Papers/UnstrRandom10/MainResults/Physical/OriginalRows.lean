/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.OriginalTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounding the two physical row classes with the original coefficient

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

/-- The inner rows can be controlled without excluding a second bad event. -/
theorem inner_sum (hn : 0 < n) (hs : fraction n ≤ 1/6) (hπ : ¬largeBasin n π)
    (x : Bits n) :
    (∑ i, state π (turn i x)) ≤ coefficient n*n*(n*fraction n) := by
  have hu := larger hn hs
  have he := test_sum_le (basin n) π (by linarith : 0 ≤ coefficient n*n)
    (by norm_num : (0:ℝ) ≤ 1) x (basin_neighbors hπ x)
  rw [← fraction_sq hn] at he
  have ht : 1 ≤ coefficient n*n*fraction n * (1-2*fraction n) := by
    have hp : (2:ℝ)/3 ≤ 1-2*fraction n := by linarith
    have hm := mul_le_mul (enhanced hn hs) hp (by norm_num)
      (by linarith [enhanced hn hs] : 0 ≤ coefficient n*n*fraction n)
    linarith
  refine he.trans ?_
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

/-- Keep the rounded quantity k−1 for the outside rows. -/
theorem outer_sum (hn : 0 < n) (hs : fraction n ≤ 1/6) (hπ : ¬largeBasin n π)
    (x : Bits n) :
    (∑ i, state π (turn i x)) ≤ n*(coefficient n*((quota n:ℝ)-1)+1) := by
  have hu := larger hn hs
  have hlt := few_neighbors (M := basin n) (k := quota n) hπ x
  have hc : ((closeBits (basin n) π x).card:ℝ) + 1 ≤ quota n := by exact_mod_cast hlt
  have hh : ((closeBits (basin n) π x).card:ℝ) ≤ (quota n:ℝ)-1 := by linarith
  refine (test_sum_le (basin n) π (by linarith : 0 ≤ coefficient n*n)
    (by norm_num : (0:ℝ) ≤ 1) x hh).trans ?_
  exact le_of_eq (by ring)

/-- The trial satisfies the requested inequality pointwise for the same random instance. -/
theorem original_rows (hn : 0 < n) (hs : fraction n ≤ 1/6) (hπ : ¬largeBasin n π)
    (x : Bits n) :
    (1-critical n)/2*(n-n*fraction n)*state π x ≤
      (model π (critical n) *ᵥ state π) x := by
  have ht := fraction_pos hn
  have hu : 0 ≤ (1-critical n)/2 := by unfold critical;linarith
  have hc : 0 < critical n := by unfold critical;positivity
  rw [model,field_action]
  by_cases hx : π.symm x ∈ basin n
  · have hv : state π x = coefficient n*n := by simp [state,test,hx]
    have hp : 0 ≤ coefficient n*n := by linarith [larger hn hs]
    rw [hv]
    linarith [mul_le_mul_of_nonneg_left (inner_sum hn hs hπ x) hu,
      mul_nonneg (mul_nonneg hc.le (cost_range π x).1) hp]
  have hv : state π x = 1 := by simp [state,test,hx]
  have hw : (n:ℝ)*cutoff n < cost π x :=
    lt_of_not_ge (mt (cheap_cost π x (cutoff n)).mpr hx)
  have hm := mul_le_mul_of_nonneg_left (outer_sum hn hs hπ x) hu
  have he := congrArg (fun z : ℝ => (n:ℝ)*z) (balance hn hs)
  rw [hv]
  linarith [mul_lt_mul_of_pos_left hw hc,mul_nonneg hu
    (mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) ht.le)]

end PageEleven

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
