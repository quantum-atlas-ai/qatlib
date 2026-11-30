/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Finite multilevel mean estimation

[GibbsExpect26], Theorem 5, combines unbiased level estimates with a truncation
bias and allocates their standard deviations to bound the total query budget.
This module proves the finite Euclidean mean-square error bound without
independence, and the allocation under explicit per-level cost bounds. The
quantum mean-estimation oracle and infinite randomized debiasing are separate
inputs to the paper's algorithm.

See [arXiv:2604.00656v1](https://arxiv.org/abs/2604.00656v1).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Finset
open scoped BigOperators RealInnerProductSpace

namespace Qatlib.Papers.GibbsExpect26.MeanEstimation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {d : ℕ}

/-- The square of the Bochner `L²` norm is the integrated squared Euclidean norm. -/
private theorem lp_norm_sq (X : Ω → EuclideanSpace ℝ (Fin d)) (hX : MemLp X 2 μ) :
    ‖hX.toLp X‖ ^ 2 = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  exact integral_congr_ae (hX.coeFn_toLp.mono fun _ hω =>
    congrArg (fun x => ‖x‖ ^ 2) hω)

variable [IsProbabilityMeasure μ]

/-- Squared error about a target splits into centered error and squared bias. -/
private theorem mse_eq_of_integral_zero (X : Ω → EuclideanSpace ℝ (Fin d))
    (hX : MemLp X 2 μ) (hmean : (∫ ω, X ω ∂μ) = 0) (b : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, ‖X ω + b‖ ^ 2 ∂μ) = (∫ ω, ‖X ω‖ ^ 2 ∂μ) + ‖b‖ ^ 2 := by
  have hint := hX.integrable (by norm_num)
  have hcross : Integrable (fun ω => 2 * inner ℝ b (X ω)) μ :=
    (hint.const_inner b).const_mul 2
  have hconst : Integrable (fun _ : Ω => ‖b‖ ^ 2) μ := integrable_const _
  have hsum : Integrable (fun ω => ‖b‖ ^ 2 + 2 * inner ℝ b (X ω)) μ :=
    hconst.add hcross
  simp_rw [add_comm (X _) b, norm_add_sq_real]
  rw [integral_add hsum (hX.integrable_norm_pow (by decide)),
    integral_add hconst hcross, integral_const, integral_const_mul,
    integral_inner hint, hmean]
  simp [add_comm]

/-- Unbiased successive-level estimates yield a finite multilevel estimator with
mean-square error bounded by the square of the sum of the level standard-deviation
budgets plus the squared truncation bias. The level estimates may be dependent. -/
theorem multilevel_mse_le (n : ℕ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (m : ℕ → EuclideanSpace ℝ (Fin d)) (target : EuclideanSpace ℝ (Fin d))
    (σ : ℕ → ℝ) (hY : ∀ i < n, MemLp (Y i) 2 μ)
    (hmean : ∀ i < n, (∫ ω, Y i ω ∂μ) = m (i + 1) - m i)
    (hm₀ : m 0 = 0) (hσ : ∀ i < n, 0 ≤ σ i)
    (hvar : ∀ i < n, (∫ ω, ‖Y i ω - (m (i + 1) - m i)‖ ^ 2 ∂μ) ≤ σ i ^ 2) :
    (∫ ω, ‖(∑ i ∈ range n, Y i ω) - target‖ ^ 2 ∂μ) ≤
      (∑ i ∈ range n, σ i) ^ 2 + ‖m n - target‖ ^ 2 := by
  let Z (i : ℕ) (ω : Ω) := Y i ω - (m (i + 1) - m i)
  have hZ : ∀ i ∈ range n, MemLp (Z i) 2 μ :=
    fun i hi => (hY i (mem_range.mp hi)).sub (memLp_const _)
  have hZsum := memLp_finsetSum (range n) hZ
  have hZmean : (∫ ω, ∑ i ∈ range n, Z i ω ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun i hi => (hZ i hi).integrable (by norm_num))]
    refine sum_eq_zero fun i hi => ?_
    have hy := (hY i (mem_range.mp hi)).integrable (by norm_num)
    dsimp [Z]
    rw [integral_sub hy (integrable_const _), hmean i (mem_range.mp hi), integral_const]
    simp
  have htel : (∑ i ∈ range n, (m (i + 1) - m i)) = m n := by
    rw [Finset.sum_range_sub, hm₀, sub_zero]
  have hdecomp (ω : Ω) :
      (∑ i ∈ range n, Y i ω) - target = (∑ i ∈ range n, Z i ω) + (m n - target) := by
    simp only [Z, sum_sub_distrib, htel]
    abel
  have hnorm (i : ℕ) (hi : i ∈ range n) : ‖(hZ i hi).toLp (Z i)‖ ≤ σ i := by
    apply (sq_le_sq₀ (norm_nonneg _) (hσ i (mem_range.mp hi))).mp
    rw [lp_norm_sq]
    exact hvar i (mem_range.mp hi)
  let z (i : ℕ) : Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
    if hi : i ∈ range n then (hZ i hi).toLp (Z i) else 0
  have hz : hZsum.toLp _ = ∑ i ∈ range n, z i := by
    apply Lp.ext
    filter_upwards [hZsum.coeFn_toLp, Lp.coeFn_fun_finsetSum (range n) z,
      ae_all_iff.mpr (fun i : range n => (hZ i i.property).coeFn_toLp)] with ω hω hs hi
    rw [hω, hs]
    exact sum_congr rfl fun i hi' => by
      simpa [z, mem_range.mp hi'] using (hi ⟨i, hi'⟩).symm
  have hsum : ‖hZsum.toLp _‖ ≤ ∑ i ∈ range n, σ i := by
    rw [hz]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => by
      simpa [z, mem_range.mp hi] using hnorm i hi)
  simp_rw [hdecomp]
  rw [mse_eq_of_integral_zero _ hZsum hZmean, ← lp_norm_sq _ hZsum]
  exact add_le_add_left
    ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun i hi => hσ i (mem_range.mp hi))).mpr hsum) _

/-- A geometric cost envelope `A · q^(2i) / σᵢ` admits positive standard-deviation
budgets with sum `τ` and total cost at most `A · (∑ q^i)² / τ`. The same
coefficient `A` applies to all levels and all requested precisions. -/
theorem exists_geometric_allocation (n : ℕ) (hn : 0 < n) {A q τ : ℝ}
    (hq : 0 < q) (hτ : 0 < τ) (cost : ℕ → ℝ → ℝ)
    (hcost : ∀ i < n, ∀ σ > 0, cost i σ ≤ A * (q ^ i) ^ 2 / σ) :
    ∃ σ : ℕ → ℝ, (∀ i, 0 < σ i) ∧ (∑ i ∈ range n, σ i) = τ ∧
      (∑ i ∈ range n, cost i (σ i)) ≤ A * (∑ i ∈ range n, q ^ i) ^ 2 / τ := by
  let S := ∑ i ∈ range n, q ^ i
  have hS : 0 < S := sum_pos (fun i _ => pow_pos hq i) ⟨0, mem_range.mpr hn⟩
  let σ (i : ℕ) := τ * q ^ i / S
  have hσ (i : ℕ) : 0 < σ i := div_pos (mul_pos hτ (pow_pos hq i)) hS
  refine ⟨σ, hσ, ?_, ?_⟩
  · simp only [σ, ← sum_div, ← mul_sum]
    change τ * S / S = τ
    exact mul_div_cancel_right₀ _ hS.ne'
  · calc
      _ ≤ ∑ i ∈ range n, A * (q ^ i) ^ 2 / σ i :=
        sum_le_sum fun i hi => hcost i (mem_range.mp hi) _ (hσ i)
      _ = ∑ i ∈ range n, (A * S / τ) * q ^ i := by
        refine sum_congr rfl fun i _ => ?_
        dsimp [σ]
        field_simp [hS.ne', hτ.ne', (pow_pos hq i).ne']
      _ = _ := by rw [← mul_sum]; change A * S / τ * S = A * S ^ 2 / τ; ring

/-- In the regime where the geometric ratio of the square-root cost weights
is below one, allocated total cost has a level-count-independent bound. -/
theorem exists_uniform_cost_allocation {A q τ : ℝ}
    (hA : 0 ≤ A) (hq : 0 < q) (hq₁ : q < 1) (hτ : 0 < τ)
    (cost : ℕ → ℝ → ℝ)
    (hcost : ∀ i, ∀ σ > 0, cost i σ ≤ A * (q ^ i) ^ 2 / σ) :
    ∀ n : ℕ, 0 < n → ∃ σ : ℕ → ℝ, (∀ i, 0 < σ i) ∧ (∑ i ∈ range n, σ i) = τ ∧
      (∑ i ∈ range n, cost i (σ i)) ≤ A / ((1 - q) ^ 2 * τ) := by
  intro n hn
  obtain ⟨σ, hσ, hsum, hbound⟩ :=
    exists_geometric_allocation n hn hq hτ cost (fun i _ => hcost i)
  refine ⟨σ, hσ, hsum, hbound.trans ?_⟩
  have hgeom : (∑ i ∈ range n, q ^ i) ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq₁), geom_sum_mul_neg]
    linarith [pow_nonneg hq.le n]
  calc
    _ ≤ A * (1 / (1 - q)) ^ 2 / τ := by
      have hS : 0 ≤ ∑ i ∈ range n, q ^ i := sum_nonneg fun i _ => pow_nonneg hq.le i
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hS (by positivity)).mpr hgeom) hA) hτ.le
    _ = _ := by
      field_simp [(sub_pos.mpr hq₁).ne', hτ.ne']

end Qatlib.Papers.GibbsExpect26.MeanEstimation
