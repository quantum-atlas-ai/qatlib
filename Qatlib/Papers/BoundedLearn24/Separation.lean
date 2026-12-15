/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Testing.PoolSignatures.Decoding
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Degree dependence of separating samples

In [FerberHardiman24], Lemma 2.6, for a fixed nonedge the candidate belongs
to a random sample and all true neighbors are absent with probability
`p * (1 - p)^t` under independent inclusion, where `t ≤ d`. This calculation
gives an explicit one-trial lower bound at `p = 1/(3*d)`. The square-root
cost for each recovered hit vector is supplied by quantum group testing.
The [locked paper](https://arxiv.org/pdf/2402.18714v1) uses these components
inside a larger randomized partition-and-merge algorithm.
-/

open scoped BigOperators

namespace Qatlib.Papers.BoundedLearn24.Separation

/-- The probability product for including the nonneighbor and excluding all true neighbors. -/
noncomputable def separatesProbability (p : ℝ) (neighbors : ℕ) : ℝ :=
  p * (1 - p) ^ neighbors

/-- The elementary lower bound on the probability of excluding `k` independent vertices. -/
theorem exclusion_probability_lower (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp')
    rw [Nat.cast_succ, pow_succ]
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hp hp)]

/-- When the row degree is at most `d`, one sample separates a fixed nonedge with
probability at least `2/(9*d)` under independent Bernoulli inclusion. -/
theorem separation_probability_lower (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) :
    2 / (9 * (d : ℝ)) ≤ separatesProbability (1 / (3 * (d : ℝ))) k := by
  let D : ℝ := d
  let p : ℝ := 1 / (3 * D)
  have hD : 0 < D := by
    change 0 < (d : ℝ)
    exact_mod_cast hd
  have hDone : 1 ≤ D := by
    change 1 ≤ (d : ℝ)
    exact_mod_cast (show 1 ≤ d from hd)
  have hp : 0 < p := div_pos zero_lt_one (by linarith only [hD])
  have hp' : p ≤ 1 := (div_le_iff₀ (by linarith only [hD] : 0 < 3 * D)).mpr
    (by linarith only [hDone])
  have hDp : D * p = 1 / 3 := by
    dsimp only [p]
    field_simp
  have hkp : (k : ℝ) * p ≤ 1 / 3 := by
    rw [← hDp]
    have hk' : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right hk' hp.le
  have hpow : (2 / 3 : ℝ) ≤ (1 - p) ^ k := by
    linarith only [hkp, exclusion_probability_lower p hp.le hp' k]
  calc
    _ = p * (2 / 3) := by unfold p D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hp.le

/-- Independent repeated trials multiply the one-trial failure probabilities. This bound
compares the product to the maximum allowed per-trial failure. -/
theorem repeated_failure_le (q lower : ℝ) (hlo : lower ≤ q) (hq : q ≤ 1) (N : ℕ) :
    (1 - q) ^ N ≤ (1 - lower) ^ N :=
  pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_sub_left hlo 1) N

/-- If each hit set has size at most the number of crossing edges, the total supplied
group-testing charge is at most the number of trials times the square root of that count. -/
theorem pooled_cost_bound {I : Type*} (trials : Finset I) (hitCount : I → ℕ)
    (charge : I → ℝ) (edges : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hsize : ∀ i ∈ trials, hitCount i ≤ edges)
    (hcharge : ∀ i ∈ trials, charge i ≤ C * Real.sqrt (hitCount i)) :
    ∑ i ∈ trials, charge i ≤ (trials.card : ℝ) * (C * Real.sqrt edges) := by
  calc
    _ ≤ ∑ _i ∈ trials, C * Real.sqrt edges := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hcharge i hi).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast hsize i hi)) hC)
    _ = _ := by simp [nsmul_eq_mul]

end Qatlib.Papers.BoundedLearn24.Separation
