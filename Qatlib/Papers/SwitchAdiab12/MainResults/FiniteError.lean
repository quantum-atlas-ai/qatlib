/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.TruncatedSeries
public import Qatlib.Papers.SwitchAdiab12.MainResults.GevreyEstimate

@[expose] public section

/-!
# Uniform error before optimizing the integer order

This is the operator estimate [ElgartHagedorn2012SwitchAdiab, (IV.1)].
It also controls the state error for any initial unit vector in the
selected eigenspace. Both use the constructed Schrödinger propagator.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Evolution Finset Majorant

private theorem remainder_norm (τ : ℝ) (N : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖∫ r in (0 : ℝ)..s, propagator A.H τ s r * deriv (A.B N) r * propagator A.H τ r s‖ ≤
      ∫ r in (0 : ℝ)..1, ‖deriv (A.B N) r‖ := by
  have hu := unitary_propagator A.smooth.continuous (fun t => (A.isolated t).hermitian) τ
  have hc := (contDiff_infty_iff_deriv.mp (A.smooth_B N)).2.continuous
  refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
  have he (r : ℝ) : ‖propagator A.H τ s r * deriv (A.B N) r * propagator A.H τ r s‖ =
      ‖deriv (A.B N) r‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (hu r s), CStarRing.norm_mem_unitary_mul _ (hu s r)]
  simp only [he]
  exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Eventually.of_forall (fun _ => norm_nonneg _)) (hc.norm.intervalIntegrable _ _)

private theorem series_norm {τ : ℝ} (hτ : 0 < τ) (N : ℕ) (s : ℝ) :
    ‖A.truncation τ N s - A.P s‖ ≤
      ∑ j ∈ range N, (τ⁻¹) ^ (j + 1) * ‖A.B (j + 1) s‖ := by
  unfold truncation
  rw [sum_range_succ', pow_zero, one_smul, B_zero, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Equation (IV.1) for every positive duration, integer truncation order
and rescaled time in [0,1]. The last term uses the full interval integral. -/
theorem equation_IV_1 (hs : Function.support (deriv A.H) ⊆ Icc (0 : ℝ) 1)
    {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {s : ℝ} (ht : s ∈ Icc (0 : ℝ) 1) :
    ‖transport A.H τ (A.P 0) s - A.P s‖ ≤
      (∑ j ∈ range N, (τ⁻¹) ^ (j + 1) * ‖A.B (j + 1) s‖) +
      (τ⁻¹) ^ N * ∫ r in (0 : ℝ)..1, ‖deriv (A.B N) r‖ := by
  rw [A.equation_II_6 hs hτ.ne' N s, sub_right_comm]
  refine (norm_sub_le _ _).trans (add_le_add (A.series_norm hτ N s) ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (A.remainder_norm τ N ht) (by positivity)

/-- The finite scalar error envelope for duration τ and truncation order N.
The first N terms measure the uniform instantaneous correction and the last
term controls the integrated derivative. -/
def envelope (α ρ g τ : ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ range N, (τ⁻¹) ^ (j + 1) * bound α ρ g (j + 1) 0) +
    (τ⁻¹) ^ N * bound α ρ g N 1

/-- For a Gevrey switching Hamiltonian, the transported projection stays within
the scalar error envelope at all times in [0,1], including both endpoints. -/
theorem finite_projection_error {α C R τ : ℝ} (hα : 1 ≤ α) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hg : A.gap ≤ 1) (h : A.expansion.IsGevrey α C R) (hτ : 0 < τ) (N : ℕ)
    {s : ℝ} (ht : s ∈ Icc (0 : ℝ) 1) :
    ‖transport A.H τ (A.P 0) s - A.P s‖ ≤ envelope α (2 * C * R) A.gap τ N := by
  refine (A.equation_IV_1 h.2.2.1 hτ N ht).trans (add_le_add ?_ ?_)
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [iteratedDeriv_zero] using A.gevrey_bound hα hC hR hg h (j + 1) 0 s
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hc := (contDiff_infty_iff_deriv.mp (A.smooth_B N)).2.continuous
    let M := bound α (2 * C * R) A.gap N 1
    have hi (r : ℝ) (_ : r ∈ Icc (0 : ℝ) 1) : ‖deriv (A.B N) r‖ ≤ M := by
      simpa only [M, iteratedDeriv_one] using A.gevrey_bound hα hC hR hg h N 1 r
    have hx := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (hc.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hi
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hx

/-- The same finite envelope bounds the distance of the actual evolved state
to the entire eigenspace for any normalized starting eigenvector. -/
theorem finite_state_error {α C R τ : ℝ} (hα : 1 ≤ α) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hg : A.gap ≤ 1) (h : A.expansion.IsGevrey α C R) (hτ : 0 < τ) (N : ℕ)
    {v : E} (hv : ‖v‖ = 1) (he : A.H 0 v = A.energy 0 • v)
    {s : ℝ} (ht : s ∈ Icc (0 : ℝ) 1) :
    Metric.infDist (state A.H τ v s) (Set.range (A.P s)) ≤
      envelope α (2 * C * R) A.gap τ N :=
  (A.state_error_le hv he τ s).trans (A.finite_projection_error hα hC hR hg h hτ N ht)

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
