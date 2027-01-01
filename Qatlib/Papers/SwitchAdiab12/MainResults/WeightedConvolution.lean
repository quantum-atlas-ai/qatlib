/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.Weights
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-!
# Convolution on unequal Gevrey orders

The two exponents can carry different shifts, as happens for the diagonal
part of (II.2b) in [ElgartHagedorn2012SwitchAdiab]. At the ends of an
unshifted convolution the corresponding weights both include order zero.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Weights

open Finset

/-- The finite geometric sum with ratio between zero and one is bounded uniformly in
the number of terms. -/
theorem geometric (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ range n, q ^ j ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq n)) (sub_nonneg.mpr hq1.le)

/-- For a geometric weight on the smaller of two shifted indices, summing over all
splittings costs at most the sum of the two infinite geometric tails. -/
theorem min_sum (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (k u v : ℕ) :
    (∑ i ∈ range (k + 1), q ^ min (i + u) (k - i + v)) ≤ (q ^ u + q ^ v) / (1 - q) := by
  calc
    _ ≤ ∑ i ∈ range (k + 1), (q ^ i * q ^ u + q ^ (k - i) * q ^ v) := by
      refine sum_le_sum fun i _ => ?_
      rw [← pow_add, ← pow_add]
      rcases le_total (i + u) (k - i + v) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg hq _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg hq _)
    _ = (∑ i ∈ range (k + 1), q ^ i) * (q ^ u + q ^ v) := by
      have h : (∑ i ∈ range (k + 1), q ^ (k - i)) = ∑ i ∈ range (k + 1), q ^ i := by
        simpa using sum_range_reflect (fun i => q ^ i) (k + 1)
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, h, mul_add]
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right (geometric q hq hq1 (k + 1))
          (by positivity : 0 ≤ q ^ u + q ^ v) using 1
      ring

private theorem shifted (β : ℝ) (hβ : 1 ≤ β) (i j n : ℕ) :
    ((i + j).choose i : ℝ) * growth β (i + n) * growth β j ≤
      ((4 : ℝ) ^ (-(β - 1))) ^ min (i + n) j * growth β (i + j + n) := by
  by_cases hn : n = 0
  · simpa only [hn, Nat.add_zero] using pair β hβ i j
  have h := SourceLemmaV1.lemma_V1 β hβ i j n (by omega)
  rw [← Nat.cast_add_choose, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)] at h
  exact h

/-- The full binomial convolution with one shift includes both end terms. It is
bounded by twice the geometric sum times the weight at the combined order. -/
theorem shifted_sum (β : ℝ) (hβ : 1 < β) (k n : ℕ) :
    (∑ i ∈ range (k + 1), (k.choose i : ℝ) * growth β (i + n) * growth β (k - i)) ≤
      (2 / (1 - (4 : ℝ) ^ (-(β - 1)))) * growth β (k + n) := by
  let q := (4 : ℝ) ^ (-(β - 1))
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  calc
    _ ≤ ∑ i ∈ range (k + 1), q ^ min (i + n) (k - i + 0) * growth β (k + n) := by
      refine sum_le_sum fun i hi => ?_
      have hk := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
      simpa only [hk, Nat.add_zero] using shifted β hβ.le i (k - i) n
    _ ≤ _ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ((min_sum q hq.le hq1 k n 0).trans ?_)
        (growth_pos _ _).le
      refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hq1.le)
      rw [pow_zero]
      linarith [pow_le_one₀ hq.le hq1.le (n := n)]

/-- When both shifted indices are positive, their binomial coefficient and weights
fit within half of the geometric bound at the smaller shifted index. -/
theorem shifted_interior (β : ℝ) (hβ : 2 ≤ β) (k i u v : ℕ) (hi : i ≤ k)
    (hu : 1 ≤ i + u) (hv : 1 ≤ k - i + v) :
    (k.choose i : ℝ) * growth β (i + u) * growth β (k - i + v) ≤
      1 / 2 * (1 / 4 : ℝ) ^ min (i + u) (k - i + v) * growth β (k + (u + v)) := by
  have h := ConvCor.chooseGrow i (k - i) u v
  rw [Nat.add_sub_of_le hi] at h
  have he := interior β hβ (i + u) (k - i + v) hu hv
  have hd : i + u + (k - i + v) = k + (u + v) := by omega
  conv_rhs at he => rw [hd]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (growth_pos _ _).le)
    (growth_pos _ _).le) he

end Qatlib.Papers.SwitchAdiab12.MainResults.Weights
