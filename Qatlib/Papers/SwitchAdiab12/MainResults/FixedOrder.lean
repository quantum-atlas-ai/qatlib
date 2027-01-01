/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.TruncatedSeries

@[expose] public section

/-!
# Uniform fixed-order asymptotics

For any smooth switching branch, (II.6) gives a genuine asymptotic expansion
in the sense of [ElgartHagedorn2012SwitchAdiab, (I.7)] for the transported
spectral projection. The constants here may depend on the branch and order.
The estimates on shrinking gaps require the separate Gevrey argument.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Evolution Filter Set Finset

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : Branch E) (hs : Function.support (deriv A.H) ⊆ Icc (0 : ℝ) 1)

include hs

private theorem all_times (τ : ℝ) (n : ℕ) {s : ℝ} (ht : 0 ≤ s) :
    ‖∫ r in (0 : ℝ)..s, propagator A.H τ s r * deriv (A.B n) r * propagator A.H τ r s‖ ≤
      ∫ r in (0 : ℝ)..1, ‖deriv (A.B n) r‖ := by
  have hu := unitary_propagator A.smooth.continuous (fun t => (A.isolated t).hermitian) τ
  have hc := (contDiff_infty_iff_deriv.mp (A.smooth_B n)).2.continuous
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
  have he (r : ℝ) : ‖propagator A.H τ s r * deriv (A.B n) r * propagator A.H τ r s‖ =
      ‖deriv (A.B n) r‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (hu r s), CStarRing.norm_mem_unitary_mul _ (hu s r)]
  simp only [he]
  rcases le_total s 1 with hl | hr
  · exact intervalIntegral.integral_mono_interval le_rfl ht hl
      (Eventually.of_forall (fun _ => norm_nonneg _)) (hc.norm.intervalIntegrable _ _)
  have hz : (∫ r in (1 : ℝ)..s, ‖deriv (A.B n) r‖) = 0 := by
    have he' : EqOn (fun r => ‖deriv (A.B n) r‖) (fun _ => (0 : ℝ)) (uIcc 1 s) := by
      intro r h
      rw [uIcc_of_le hr] at h
      have hh := A.flat hs n 1 (by omega) r (Or.inr h.1)
      rwa [iteratedDeriv_one, ← norm_eq_zero] at hh
    rw [intervalIntegral.integral_congr he']
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.norm.intervalIntegrable 0 1)
    (hc.norm.intervalIntegrable 1 s), hz, add_zero]

/-- For each fixed smooth switch, truncation through N has a uniform
O(τ^(−N−1)) operator-norm error on the whole nonnegative half-line. -/
theorem fixed_order (N : ℕ) :
    ∃ C : ℝ, ∀ τ > 0, ∀ s ≥ 0,
      ‖transport A.H τ (A.P 0) s - A.truncation τ N s‖ ≤ (τ⁻¹) ^ (N + 1) * C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (A.smooth_B (N + 1)).continuous.continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨M + ∫ r in (0 : ℝ)..1, ‖deriv (A.B (N + 1)) r‖, ?_⟩
  intro τ hτ s ht
  have hB : ‖A.B (N + 1) s‖ ≤ M := by
    rcases le_total s 1 with h | h
    · exact hM s ⟨ht, h⟩
    have hz := A.flat hs (N + 1) 0 (by omega) s (Or.inr h)
    rw [iteratedDeriv_zero] at hz
    rwa [hz, norm_zero]
  have he : A.truncation τ (N + 1) s =
      A.truncation τ N s + (τ⁻¹) ^ (N + 1) • A.B (N + 1) s := by
    rw [truncation, sum_range_succ, truncation]
  rw [A.equation_II_6 hs hτ.ne' (N + 1) s, he, sub_right_comm, add_sub_cancel_left,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add hB (A.all_times hs τ (N + 1) ht))) (by positivity)

/-- The inverse-time series is asymptotic to every order, uniformly for
all s ≥ 0, without assuming a Gevrey growth rate. -/
theorem asymptotic_series (N : ℕ) :
    TendstoUniformlyOn (fun τ s => τ ^ N *
      ‖transport A.H τ (A.P 0) s - A.truncation τ N s‖) (fun _ => (0 : ℝ)) atTop (Ici 0) := by
  obtain ⟨C, hc⟩ := A.fixed_order hs N
  have h : Tendsto (fun τ : ℝ => τ⁻¹ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_inv_atTop_zero.mul_const C)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (gt_mem_nhds hε)] with τ hτ hC
  intro s ht
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hc τ hτ s ht) (by positivity : 0 ≤ τ ^ N)).trans_lt ?_
  rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hτ.ne',
    one_pow, one_mul]
  exact hC

/-- After switching the transported spectral projection differs from the
instantaneous projection by o(τ⁻ᴺ) uniformly for all s ≥ 1 and all fixed N. -/
theorem long_time (N : ℕ) :
    TendstoUniformlyOn (fun τ s => τ ^ N * ‖transport A.H τ (A.P 0) s - A.P s‖)
      (fun _ => (0 : ℝ)) atTop (Ici 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (A.asymptotic_series hs N) ε hε] with τ hτ
  intro s ht
  have he : A.truncation τ N s = A.P s := by
    unfold truncation
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj
      have hz := A.flat hs j 0 (by omega) s (Or.inr ht)
      rw [iteratedDeriv_zero] at hz
      rw [hz, smul_zero]
    · simp
  rw [← he]
  exact hτ s (zero_le_one.trans ht)

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
