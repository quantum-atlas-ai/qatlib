/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Ground
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Symmetric
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Outcome
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Runtime quantifiers for the reference [3] example

An assertion covering every positive schedule of zero logarithmic
rate includes arbitrarily short evolutions. On one such schedule
the evolved distribution remains around the initial density 1/2
and the mass in the upper quarter tends to zero. This example
does not address regimes with durations tending to infinity.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Filter Topology
open Qatlib.Papers.AdiabVsAnn02.MainResults (hammingWeight)

/-- Probability of a measurement in the final quarter of the weight range. -/
def high (n : ℕ) (T : ℝ) :=
  ∑ x : Fin n → Bool with 3*n ≤ 4*hammingWeight x, mass n T 1 x

/-- The upper quarter is outside the central window of radius n/4. -/
theorem high_le (n : ℕ) (T : ℝ) : high n T ≤ offCenter n T (1/2) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    have hw : 3*(n:ℝ) ≤ 4*hammingWeight x := by exact_mod_cast (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    apply le_trans _ (neg_le_abs _)
    unfold deviation
    linarith
  · exact fun _ _ _ => sq_nonneg _

/-- The mass near the false endpoint tends to zero on this schedule. -/
theorem high_zero : Tendsto (fun n => high n (duration n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun n => high_le n (duration n)) (centered (by norm_num : (0:ℝ) < 1/2))

/-- Probability of a measurement in the first quarter of the weight range. -/
def low (n : ℕ) (T : ℝ) :=
  ∑ x : Fin n → Bool with 4*hammingWeight x ≤ n, mass n T 1 x

/-- The short schedule also fails to reach the true minimum with
appreciable probability. Its success at avoiding the opposite endpoint
does not translate to success at minimization. -/
theorem low_zero : Tendsto (fun n => low n (duration n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    (centered (by norm_num : (0:ℝ) < 1/2))
  intro n
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    have hw : 4 * (hammingWeight x:ℝ) ≤ n := by exact_mod_cast (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    apply le_trans _ (le_abs_self _)
    unfold deviation
    linarith
  · exact fun _ _ _ => sq_nonneg _

/-- A strictly positive zero-logarithmic-rate runtime sequence,
with explicit short-time behavior of the real Schrödinger evolution. -/
theorem short_counterexample :
    ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧
      Tendsto (fun n => Real.log (T n) / n) atTop (𝓝 0) ∧
      Tendsto T atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => offCenter n (T n) ε) atTop (𝓝 0)) ∧
      Tendsto (fun n => high n (T n)) atTop (𝓝 0) :=
  ⟨duration,duration_pos,logarithmic_rate,duration_zero,fun _ h => centered h,high_zero⟩

/-- Literal universal trapping in the upper quarter fails if short
positive runs are included. -/
theorem not_universal :
    ¬∀ T : ℕ → ℝ, (∀ n, 0 < T n) →
      Tendsto (fun n => Real.log (T n) / n) atTop (𝓝 0) →
      Tendsto (fun n => high n (T n)) atTop (𝓝 1) := by
  intro h
  exact zero_ne_one (tendsto_nhds_unique high_zero (h duration duration_pos logarithmic_rate))

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
