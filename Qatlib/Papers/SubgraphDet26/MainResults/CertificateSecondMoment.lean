/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# The second-moment step for certificate presence

Section 2.3, Lemma 2.2, concludes with a Cauchy–Schwarz bound on the
probability of a positive certificate count. This module proves that step
for finite nonnegative weights by restricting the first moment to positive
counts and applying Cauchy–Schwarz with square roots of the weights.
For Bernoulli inputs, the unit first moment and the overlap-dependent
second-moment bound enter as hypotheses.

[Fixed preprint, pp. 13–14](https://arxiv.org/pdf/2609.40263v1#page=13)
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace Qatlib.Papers.SubgraphDet26.MainResults

/-- Unit mean and second moment at most `2 + W` give a lower bound on positive-count mass. -/
theorem certificate_presence_mass_ge {Ω : Type*} [Fintype Ω]
    (weight count : Ω → ℝ) (hw : ∀ x, 0 ≤ weight x) (hc : ∀ x, 0 ≤ count x)
    (hmean : ∑ x, weight x * count x = 1) {W : ℝ} (hW : 0 ≤ W)
    (hsecond : ∑ x, weight x * count x ^ 2 ≤ 2 + W) :
    1 / (2 + W) ≤ ∑ x ∈ univ.filter (fun x => 0 < count x), weight x := by
  classical
  let S := univ.filter (fun x => 0 < count x)
  have hsupport : ∑ x ∈ S, weight x * count x = 1 := by
    rw [← hmean]
    simp only [S, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < count x
    · simp [hx]
    · simp [le_antisymm (le_of_not_gt hx) (hc x)]
  have hprod (x : Ω) :
      √(weight x) * (√(weight x) * count x) = weight x * count x := by
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw x)]
  have hsq (x : Ω) : (√(weight x) * count x) ^ 2 = weight x * count x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hw x)]
  have hroot (x : Ω) : (√(weight x)) ^ 2 = weight x := Real.sq_sqrt (hw x)
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun x => √(weight x))
    (fun x => √(weight x) * count x)
  simp only [hprod, hsq, hroot, hsupport, one_pow] at hcs
  have hs : ∑ x ∈ S, weight x * count x ^ 2 ≤ 2 + W := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => ?_).trans hsecond
    exact mul_nonneg (hw x) (sq_nonneg _)
  have hwS : 0 ≤ ∑ x ∈ S, weight x := sum_nonneg fun x _ => hw x
  apply (div_le_iff₀ (by linarith : 0 < 2 + W)).2
  exact hcs.trans (mul_le_mul_of_nonneg_left hs hwS)

end Qatlib.Papers.SubgraphDet26.MainResults
