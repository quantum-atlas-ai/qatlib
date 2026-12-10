/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RandDepth24.MainResults.BinomialAnalytic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# The mean qDRIFT channel and its Taylor domain

For the channel mixture of Eq. (16) in [RandDepth24], the first
derivative of the one-step mean is the weighted generator. The
divided difference extends through zero and the binomial
interpolation agrees with the actual channel at every reciprocal
integer. It is analytic near zero with the exact generated evolution
as its constant term.
-/

set_option autoImplicit false
set_option warningAsError true

open Filter Metric
open scoped BigOperators

namespace Qatlib.Papers.RandDepth24.MainResults

variable {A J : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Fintype J]

/-- One qDRIFT step averaged over the normalized term weights. -/
noncomputable def meanChannelStep (p : J → ℂ) (H : J → A) (z : ℂ) : A :=
  ∑ j, p j • NormedSpace.exp (z • H j)

/-- The repeated-step mean channel, interpolated through zero step size. -/
noncomputable def meanChannelFamily (p : J → ℂ) (H : J → A) (z : ℂ) : A :=
  binomialChannel z (dslope (meanChannelStep p H) 0 z)

private theorem mean_channel_step_zero (p : J → ℂ) (H : J → A) (hp : ∑ j, p j = 1) :
    meanChannelStep p H 0 = 1 := by
  simp only [meanChannelStep, zero_smul, NormedSpace.exp_zero, ← Finset.sum_smul, hp, one_smul]

/-- At each positive integer depth the interpolated value is exactly
the power of the mean channel at that depth. -/
theorem mean_channel_grid (p : J → ℂ) (H : J → A) (hp : ∑ j, p j = 1)
    (n : ℕ) (hn : 0 < n) :
    meanChannelFamily p H ((n : ℂ)⁻¹) = (meanChannelStep p H ((n : ℂ)⁻¹))^n := by
  rw [meanChannelFamily, binomial_channel_grid n hn]
  have h := sub_smul_dslope (meanChannelStep p H) 0 ((n : ℂ)⁻¹)
  rw [sub_zero, mean_channel_step_zero p H hp] at h
  rw [h, add_comm, sub_add_cancel]

variable [CompleteSpace A]

/-- The derivative of the averaged step is the average of the
generated derivatives, with each term evolved at the given step. -/
theorem mean_channel_step_derivative (p : J → ℂ) (H : J → A) (z : ℂ) :
    HasDerivAt (meanChannelStep p H)
      (∑ j, p j • (NormedSpace.exp (z • H j) * H j)) z := by
  unfold meanChannelStep
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_exp_smul_const (H j) z).const_smul (p j)

/-- The interpolated mean at zero step size is exact evolution under
the weighted generator, as required for the constant Richardson term. -/
theorem mean_channel_at_zero (p : J → ℂ) (H : J → A) :
    meanChannelFamily p H 0 = NormedSpace.exp (∑ j, p j • H j) := by
  rw [meanChannelFamily, binomial_channel_zero, dslope_same, (mean_channel_step_derivative p H 0).deriv]
  simp only [zero_smul, NormedSpace.exp_zero, one_mul]

variable [NormOneClass A]

/-- The actual repeated qDRIFT means and the ideal evolution are
values of one analytic function on a positive disk around zero. -/
theorem mean_channel_analytic (p : J → ℂ) (H : J → A) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ (meanChannelFamily p H) (ball 0 r) := by
  let G := dslope (meanChannelStep p H) 0
  have hStep : Differentiable ℂ (meanChannelStep p H) :=
    fun z => (mean_channel_step_derivative p H z).differentiableAt
  have hG : ContinuousAt G 0 := continuousAt_dslope_same.mpr (hStep 0)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hG 1 zero_lt_one
  let M := ‖G 0‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let r := min δ (1 / (4 * M))
  have hr : 0 < r := lt_min hδ (by positivity)
  have hsmall : M * r ≤ 1 / 4 := by
    calc
      _ ≤ M * (1 / (4 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = _ := by field_simp [hM.ne']
  have hb (z : ℂ) (hz : z ∈ ball 0 r) : ‖G z‖ ≤ M := by
    have ht := hclose (show dist z 0 < δ from lt_of_lt_of_le hz (min_le_left _ _))
    rw [dist_eq_norm] at ht
    exact (norm_le_norm_sub_add (G z) (G 0)).trans (by dsimp [M]; linarith)
  refine ⟨r, hr, binomial_channel_analytic G r M hr.le hM.le hsmall hb ?_⟩
  exact (Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ hr)).mpr hStep.differentiableOn

end Qatlib.Papers.RandDepth24.MainResults
