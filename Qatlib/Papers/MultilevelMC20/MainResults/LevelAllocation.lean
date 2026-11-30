/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Quantum multilevel error and cost allocation

For the level estimates and query-cost model of [AnEtAlMultilevel20], §3.2,
the telescoping error splits into bias and the sum of level errors. For positive
level costs and standard-deviation bounds, the optimal continuous allocation is
proportional to the square root of their product. Integer ceilings add at most
one sample's cost per level. This treats the allocation after a level estimator
and its variance information are available.

[Fixed preprint](https://arxiv.org/html/2012.06283v2#S3.SS2)
-/

@[expose] public section

open Finset

namespace Qatlib.Papers.MultilevelMC20.MainResults

/-- The telescoping contribution and terminal bias give the error bound in equation (3.9). -/
theorem multilevel_estimate_error (L : ℕ) (mean estimate budget : ℕ → ℝ) (target : ℝ)
    (hLevel : ∀ i < L, |estimate i - (mean (i + 1) - mean i)| ≤ budget i) :
    |mean 0 + (∑ i ∈ Finset.range L, estimate i) - target| ≤
      |mean L - target| + ∑ i ∈ Finset.range L, budget i := by
  have hTel : (∑ i ∈ Finset.range L, (mean (i + 1) - mean i)) = mean L - mean 0 :=
    Finset.sum_range_sub mean L
  have hSplit :
      mean 0 + (∑ i ∈ Finset.range L, estimate i) - target =
        (mean L - target) + ∑ i ∈ Finset.range L, (estimate i - (mean (i + 1) - mean i)) := by
    rw [Finset.sum_sub_distrib, hTel]
    ring
  rw [hSplit]
  exact (abs_add_le ..).trans (add_le_add_right
    ((Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun i hi ↦ hLevel i (Finset.mem_range.mp hi))) _)

variable {ι : Type*} [Fintype ι]

/-- The sum of the square-root weights in the multilevel work allocation. -/
noncomputable def levelWeightSum (σ cost : ι → ℝ) : ℝ :=
  ∑ i, Real.sqrt (σ i * cost i)

/-- The continuous allocation assigns this fraction of the total tolerance to a level. -/
noncomputable def levelTolerance (σ cost : ι → ℝ) (ε : ℝ) (i : ι) : ℝ :=
  ε * Real.sqrt (σ i * cost i) / levelWeightSum σ cost

/-- Any positive allocation meeting the total tolerance has continuous work at least
the squared sum of the square-root weights divided by the tolerance. -/
theorem multilevel_continuous_work_lower (σ cost e : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hσ : ∀ i, 0 ≤ σ i) (hc : ∀ i, 0 ≤ cost i) (he : ∀ i, 0 < e i)
    (hBudget : ∑ i, e i ≤ ε) :
    (levelWeightSum σ cost) ^ 2 / ε ≤ ∑ i, cost i * (σ i / e i) := by
  let f (i : ι) := Real.sqrt (cost i * (σ i / e i))
  let g (i : ι) := Real.sqrt (e i)
  have hf (i : ι) : f i ^ 2 = cost i * (σ i / e i) := by
    exact Real.sq_sqrt (mul_nonneg (hc i) (div_nonneg (hσ i) (he i).le))
  have hg (i : ι) : g i ^ 2 = e i := Real.sq_sqrt (he i).le
  have hfg (i : ι) : f i * g i = Real.sqrt (σ i * cost i) := by
    dsimp [f, g]
    rw [← Real.sqrt_mul (mul_nonneg (hc i) (div_nonneg (hσ i) (he i).le))]
    congr 1
    rw [mul_assoc, div_mul_cancel₀ _ (he i).ne', mul_comm]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp_rw [hfg, hf, hg] at h
  apply (div_le_iff₀ hε).2
  exact h.trans (mul_le_mul_of_nonneg_left hBudget
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (div_nonneg (hσ i) (he i).le)))

/-- The square-root allocation uses exactly the total tolerance, attains the
continuous optimum, and incurs at most the sum of the costs in rounding overhead. -/
theorem multilevel_optimal_allocation [Nonempty ι] (σ cost : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hσ : ∀ i, 0 < σ i) (hc : ∀ i, 0 < cost i) :
    (∀ i, 0 < levelTolerance σ cost ε i) ∧
    (∑ i, levelTolerance σ cost ε i) = ε ∧
    (∑ i, cost i * (σ i / levelTolerance σ cost ε i)) =
      (levelWeightSum σ cost) ^ 2 / ε ∧
    (∑ i, cost i * (⌈σ i / levelTolerance σ cost ε i⌉ : ℝ)) ≤
      (levelWeightSum σ cost) ^ 2 / ε + ∑ i, cost i := by
  have hw (i : ι) : 0 < Real.sqrt (σ i * cost i) := Real.sqrt_pos.2 (mul_pos (hσ i) (hc i))
  have hW : 0 < levelWeightSum σ cost := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hTol (i : ι) : 0 < levelTolerance σ cost ε i := div_pos (mul_pos hε (hw i)) hW
  have hTotal : (∑ i, levelTolerance σ cost ε i) = ε := by
    calc
      _ = ∑ i, (ε / levelWeightSum σ cost) * Real.sqrt (σ i * cost i) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold levelTolerance
        ring
      _ = ε := by
        rw [← Finset.mul_sum, ← levelWeightSum]
        exact div_mul_cancel₀ _ hW.ne'
  have hWork : (∑ i, cost i * (σ i / levelTolerance σ cost ε i)) =
      (levelWeightSum σ cost) ^ 2 / ε := by
    calc
      _ = ∑ i, (levelWeightSum σ cost / ε) * Real.sqrt (σ i * cost i) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold levelTolerance
        have hSq := Real.sq_sqrt (mul_pos (hσ i) (hc i)).le
        rw [div_div_eq_mul_div]
        calc
          _ = (σ i * cost i) *
              (levelWeightSum σ cost / (ε * Real.sqrt (σ i * cost i))) := by ring
          _ = Real.sqrt (σ i * cost i) ^ 2 *
              (levelWeightSum σ cost / (ε * Real.sqrt (σ i * cost i))) :=
            congrArg (fun a ↦ a * (levelWeightSum σ cost / (ε * Real.sqrt (σ i * cost i)))) hSq.symm
          _ = _ := by
            field_simp [hε.ne', (hw i).ne']
      _ = _ := by rw [← Finset.mul_sum, ← levelWeightSum]; ring
  refine ⟨hTol, hTotal, hWork, ?_⟩
  rw [← hWork, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_add, mul_one] using
    mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one (σ i / levelTolerance σ cost ε i)).le (hc i).le

end Qatlib.Papers.MultilevelMC20.MainResults
