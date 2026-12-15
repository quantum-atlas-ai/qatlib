/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Summaries of finite benchmark cohorts

Each finite set contains observation identifiers, so equal scores retain their multiplicity.
Geometric means allow zero scores, and paired ratios require positive baseline scores.
Median summaries use the mean of the two middle observations for even sample sizes.
The results describe the supplied observations and require no sampling law.
-/

@[expose] public section

namespace Qatlib.Foundations.ProbabilityCore.EmpiricalStats

open scoped BigOperators NNReal

variable {ι κ : Type*}

/-- The geometric mean of scores over the given cohort, with empty product convention one. -/
noncomputable def geometricMean (cohort : Finset ι) (score : ι → ℝ≥0) : ℝ≥0 :=
  (∏ i ∈ cohort, score i) ^ (cohort.card : ℝ)⁻¹

/-- A geometric mean of positive scores is positive. -/
theorem geometric_mean_pos (cohort : Finset ι) {score : ι → ℝ≥0}
    (h : ∀ i ∈ cohort, 0 < score i) : 0 < geometricMean cohort score :=
  NNReal.rpow_pos (Finset.prod_pos h)

/-- Pointwise score comparison on the same cohort is preserved by the geometric mean. -/
theorem geometric_mean_le (cohort : Finset ι) {x y : ι → ℝ≥0}
    (h : ∀ i ∈ cohort, x i ≤ y i) : geometricMean cohort x ≤ geometricMean cohort y :=
  NNReal.rpow_le_rpow (Finset.prod_le_prod h) (by positivity)

/-- Raising the geometric mean on a nonempty cohort to its cardinality recovers the product. -/
theorem geometric_mean_pow_card {cohort : Finset ι} (hc : cohort.Nonempty)
    (score : ι → ℝ≥0) : geometricMean cohort score ^ cohort.card = ∏ i ∈ cohort, score i := by
  unfold geometricMean
  rw [← NNReal.rpow_mul_natCast, inv_mul_cancel₀, NNReal.rpow_one]
  exact Nat.cast_ne_zero.mpr hc.card_ne_zero

/-- The geometric mean of paired ratios equals the ratio of geometric means on the
common cohort, with nonnegative-real division totalized at zero. -/
theorem geometric_mean_div (cohort : Finset ι) (x y : ι → ℝ≥0) :
    geometricMean cohort (fun i => x i / y i) =
      geometricMean cohort x / geometricMean cohort y := by
  unfold geometricMean
  rw [Finset.prod_div_distrib, NNReal.div_rpow]

/-- With the same number of starts per instance, the geometric mean of the instance
geometric means equals the geometric mean of all instance–start pairs. -/
theorem geometric_mean_product (instances : Finset ι) (starts : Finset κ)
    (score : ι → κ → ℝ≥0) :
    geometricMean instances (fun i => geometricMean starts (score i)) =
      geometricMean (instances ×ˢ starts) (fun p => score p.1 p.2) := by
  unfold geometricMean
  rw [NNReal.finsetProd_rpow, ← NNReal.rpow_mul, Finset.card_product, Finset.prod_product]
  simp only [Nat.cast_mul, mul_inv_rev]

/-- The median of real scores, retaining repeated observations. An empty list has
value zero by convention. For even length the two central order statistics are averaged. -/
noncomputable def median (observations : List ℝ) : ℝ :=
  let sorted := observations.mergeSort (fun x y => decide (x ≤ y))
  (sorted.getD ((sorted.length - 1) / 2) 0 + sorted.getD (sorted.length / 2) 0) / 2

/-- Relisting the same observations in any order leaves the median unchanged. -/
theorem median_eq_of_perm {xs ys : List ℝ} (h : xs.Perm ys) : median xs = median ys := by
  unfold median
  have hp := (List.mergeSort_perm xs (fun x y => decide (x ≤ y))).trans
    (h.trans (List.mergeSort_perm ys (fun x y => decide (x ≤ y))).symm)
  have he := hp.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) xs)
    (List.pairwise_mergeSort' (· ≤ ·) ys)
  rw [he]

/-- If all observations of a nonempty sample lie in a closed interval, so does its median. -/
theorem median_mem_interval {xs : List ℝ} (hn : xs ≠ []) {lo hi : ℝ}
    (h : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) : lo ≤ median xs ∧ median xs ≤ hi := by
  let ys := xs.mergeSort (fun x y => decide (x ≤ y))
  have hp : ys.Perm xs := List.mergeSort_perm _ _
  have hlen : ys.length = xs.length := hp.length_eq
  have hn' : 0 < ys.length := by
    rw [hlen]
    exact List.length_pos_iff.mpr hn
  have hl : (ys.length - 1) / 2 < ys.length := by omega
  have hu : ys.length / 2 < ys.length := by omega
  have hlo := h _ (hp.mem_iff.mp (List.getElem_mem hl))
  have hhi := h _ (hp.mem_iff.mp (List.getElem_mem hu))
  change lo ≤ (ys.getD ((ys.length - 1) / 2) 0 + ys.getD (ys.length / 2) 0) / 2 ∧
    (ys.getD ((ys.length - 1) / 2) 0 + ys.getD (ys.length / 2) 0) / 2 ≤ hi
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hu]
  constructor <;> linarith [hlo.1, hlo.2, hhi.1, hhi.2]

/-- The strict paired wins for a lower-is-better metric, using the same observation
identifiers in both columns. Ties contribute no wins. -/
noncomputable def pairedWins (cohort : Finset ι) (candidate baseline : ι → ℝ) : Finset ι :=
  cohort.filter (fun i => candidate i < baseline i)

/-- A row is counted precisely when it belongs to the cohort and is a strict win. -/
theorem mem_paired_wins {cohort : Finset ι} {candidate baseline : ι → ℝ} {i : ι} :
    i ∈ pairedWins cohort candidate baseline ↔ i ∈ cohort ∧ candidate i < baseline i :=
  Finset.mem_filter

/-- The arithmetic mean over the supplied observation identifiers. -/
noncomputable def arithmeticMean (cohort : Finset ι) (score : ι → ℝ) : ℝ :=
  (∑ i ∈ cohort, score i) / cohort.card

/-- A single bound on the norm of each paired change bounds the change in the average norm.
For gradients in a Euclidean space this uses the Euclidean norm of each gradient. -/
theorem abs_mean_norm_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {cohort : Finset ι} (hc : cohort.Nonempty) {x y : ι → E} {δ : ℝ}
    (h : ∀ i ∈ cohort, ‖x i - y i‖ ≤ δ) :
    |arithmeticMean cohort (fun i => ‖x i‖) - arithmeticMean cohort (fun i => ‖y i‖)| ≤ δ := by
  have hcard : 0 < (cohort.card : ℝ) := by exact_mod_cast hc.card_pos
  unfold arithmeticMean
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard,
    div_le_iff₀ hcard]
  calc
    _ ≤ ∑ i ∈ cohort, |‖x i‖ - ‖y i‖| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ cohort, δ := Finset.sum_le_sum fun i hi =>
      (abs_norm_sub_norm_le (x i) (y i)).trans (h i hi)
    _ = δ * cohort.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Qatlib.Foundations.ProbabilityCore.EmpiricalStats
