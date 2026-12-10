/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RandDepth24.MainResults.MeanChannel
public import Qatlib.Papers.RandDepth24.MainResults.IntegerNodes

@[expose] public section

/-!
# Actual extrapolation bias at the integer-depth qDRIFT nodes

A fixed analytic disk for the mean channel gives a uniform geometric
Taylor remainder on an interior disk. The integer-depth design
cancels all lower Taylor terms, so its deterministic bias obeys the
same geometric bound times the absolute Richardson weight mass.
-/

set_option autoImplicit false
set_option warningAsError true

open Metric Set
open Qatlib.Papers.CommutLCHS26.MainResults.ChebyshevNodes
open scoped BigOperators ENNReal NNReal

namespace Qatlib.Papers.RandDepth24.MainResults

variable {A J : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Fintype J]

private theorem scalar_taylor_term (P : FormalMultilinearSeries ℂ ℂ A) (k : ℕ) (z : ℂ) :
    (P k) (fun _ => z) = z^k • (P k) (fun _ => 1) := by
  simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using (P k).map_smul_univ (fun _ => z) (fun _ => 1)

private theorem matching_partial_sum {f : ℂ → A} {P : FormalMultilinearSeries ℂ ℂ A}
    {R : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f P 0 R)
    (m : ℕ) (hm : 0 < m) (a x : Fin m → ℂ)
    (hmom : ∀ k < m, (∑ i, a i * x i ^ k) = (0 : ℂ)^k) :
    (∑ i, a i • P.partialSum m (x i)) = f 0 := by
  simp only [FormalMultilinearSeries.partialSum, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hcollapse (k : ℕ) :
      (∑ i, a i • P k (fun _ => x i)) = (∑ i, a i * x i ^ k) • P k (fun _ => 1) := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl (fun i _ => by rw [scalar_taylor_term, mul_smul])
  simp_rw [hcollapse]
  rw [Finset.sum_eq_single 0]
  · rw [hmom 0 hm, pow_zero, one_smul]
    exact hf.coeff_zero _
  · intro k hk hn
    rw [hmom k (Finset.mem_range.mp hk), zero_pow hn, zero_smul]
  · simp [hm]

private theorem geometric_extrapolation {f : ℂ → A} {P : FormalMultilinearSeries ℂ ℂ A}
    {R : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f P 0 R) {r : ℝ≥0} (hr : (r : ℝ≥0∞) < R) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ (m : ℕ) (a x : Fin m → ℂ), 0 < m →
      (∀ i, x i ∈ ball 0 r) →
      (∀ k < m, (∑ i, a i * x i ^ k) = (0 : ℂ)^k) →
      ‖(∑ i, a i • f (x i)) - f 0‖ ≤ C * q^m * ∑ i, ‖a i‖ := by
  obtain ⟨q, hq, C, hC, ht⟩ := hf.uniform_geometric_approx hr
  refine ⟨q, hq, C, hC, fun m a x hm hx hmom => ?_⟩
  rw [← matching_partial_sum hf m hm a x hmom, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  calc
    _ ≤ ∑ i : Fin m, ‖a i • (f (x i) - P.partialSum m (x i))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, C * q^m * ‖a i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa only [zero_add] using ht (x i) (hx i) m) (norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

variable [CompleteSpace A] [NormOneClass A]

/-- A conditioned design of actual qDRIFT depths has exponentially
small deterministic bias in its interpolation order, up to the
logarithmic Richardson weight mass, at fixed generators and weights. -/
theorem conditioned_mean_channel_error (p : J → ℂ) (H : J → A) (hp : ∑ j, p j = 1) :
    ∃ scale : ℕ, 0 < scale ∧ ∃ q ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ m : ℕ, 0 < m →
      ‖(∑ i : Fin m, (weight m i : ℂ) •
          (meanChannelStep p H ((conditionedDepth scale m i : ℂ)⁻¹)) ^ conditionedDepth scale m i)
        - NormedSpace.exp (∑ j, p j • H j)‖ ≤
      C * q^m * ((2 + 2 / Real.log 2) * Real.log ((m : ℝ) + 1)) := by
  obtain ⟨r', hr', ha⟩ := mean_channel_analytic p H
  obtain ⟨P, R, hP⟩ := ha (0 : ℂ) (mem_ball_self hr')
  obtain ⟨r, hrpos, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  have hrpos' : 0 < (r : ℝ) := by exact_mod_cast hrpos
  obtain ⟨scale, hs⟩ := exists_nat_gt (max 1 (1 / (r : ℝ)))
  have hspos' : 0 < (scale : ℝ) := (zero_lt_one.trans_le (le_max_left _ _)).trans hs
  have hspos : 0 < scale := by exact_mod_cast hspos'
  obtain ⟨q, hq, C, hC, hbound⟩ := geometric_extrapolation hP hr
  refine ⟨scale, hspos, q, hq, C, hC, fun m hm => ?_⟩
  let x (i : Fin m) : ℂ := (conditionedDepth scale m i : ℂ)⁻¹
  let a (i : Fin m) : ℂ := weight m i
  have hn (i : Fin m) : 0 < conditionedDepth scale m i := conditioned_depth_pos scale m hspos hm i
  have hx (i : Fin m) : x i ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    have hi' : 1 ≤ node m i ^ 2 := Nat.succ_le_iff.mpr (pow_pos (node_pos m hm i) _)
    have hdepth : (scale : ℝ) ≤ (conditionedDepth scale m i : ℝ) := by
      exact_mod_cast (show scale ≤ conditionedDepth scale m i from by
        unfold conditionedDepth
        exact Nat.le_mul_of_pos_right scale (Nat.succ_le_iff.mp hi'))
    have hineq : 1 / (r : ℝ) < (conditionedDepth scale m i : ℝ) :=
      ((le_max_right _ _).trans_lt hs).trans_le hdepth
    have hpos : 0 < (conditionedDepth scale m i : ℝ) := by exact_mod_cast hn i
    simpa only [x, norm_inv, Complex.norm_natCast] using
      (inv_lt_iff_one_lt_mul₀' hpos).mpr ((div_lt_iff₀ hrpos').mp hineq)
  have hmom (k : ℕ) (hk : k < m) : (∑ i, a i * x i ^ k) = (0 : ℂ)^k := by
    have h := congrArg Complex.ofReal (conditioned_depth_moments scale m hm k hk)
    simpa [a, x] using h
  have h := hbound m a x hm hx hmom
  have hmass := conditioned_depth_mass m hm
  simp only [a, Complex.norm_real, Real.norm_eq_abs] at h
  have hreal := h.trans (mul_le_mul_of_nonneg_left hmass (mul_nonneg hC.le (pow_nonneg hq.1.le _)))
  have hgrid (i : Fin m) := mean_channel_grid p H hp _ (hn i)
  simp only [x, hgrid, mean_channel_at_zero] at hreal
  exact hreal

end Qatlib.Papers.RandDepth24.MainResults
