/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.PhysicalTime

@[expose] public section

/-!
# Executing a switch for the stated duration

The bound in [ElgartHagedorn2012SwitchAdiab, Theorem I.2 and (IV.3)]
is a sufficient continuous-time budget. Both the threshold itself and
every longer run are covered on their respective physical time windows.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Evolution Branch Truncation Filter Set

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {α C R τ : ℝ}

/-- The explicit gap-independent constant also satisfies K > 2 in Section IV. -/
theorem constant_gt_two (hα : 1 ≤ α) (C R : ℝ) : 2 < timeConstant α C R := by
  have h : (1 : ℝ) ≤ 2 * max 1 C * max 1 R :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left _ _)) (le_max_left _ _)
  have he : (1 : ℝ) ≤ (4 : ℝ) ^ (6 * α) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  unfold timeConstant threshold
  exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 9) (by
    simpa only [mul_one] using
      mul_le_mul (mul_le_mul_of_nonneg_left (one_le_pow₀ h (n := 3)) (by norm_num : (0 : ℝ) ≤ 9))
        he zero_le_one (by positivity))

/-- Physical duration sufficient for a switch with the given Gevrey
parameters and certified gap g. -/
def duration (α C R g : ℝ) : ℝ :=
  timeConstant α C R * (g⁻¹) ^ 2 * |Real.log g| ^ (6 * α)

/-- In the small-gap regime the execution budget is strictly positive. -/
theorem duration_pos {g : ℝ} (hg : 0 < g) (hL : 1 ≤ -Real.log g) (α C R : ℝ) :
    0 < duration α C R g := by
  have hk := timeConstant_pos α C R
  have ha := abs_pos.mpr (ne_of_lt (by linarith : Real.log g < 0))
  unfold duration
  positivity

/-- At exactly the sufficient duration the physical state reaches the final
spectral subspace up to the explicit gap-dependent error. -/
theorem Branch.duration_error (A : Branch E) (hα : 1 ≤ α) (h : A.expansion.IsGevrey α C R)
    (hL : 1 ≤ -Real.log A.gap) {v : E} (hv : ‖v‖ = 1) (he : A.H 0 v = A.energy 0 • v) :
    let T := duration α C R A.gap
    0 < T ∧ A.schedule T T = A.H 1 ∧
    Metric.infDist (A.trajectory T v T) (Set.range (A.P 1)) ≤
      error α (2 * max 1 C * max 1 R) A.gap := by
  have ht := duration_pos A.gap_pos hL α C R
  refine ⟨ht, (A.schedule_properties h.2.2.1 ht).2.2.2.2 _ le_rfl, ?_⟩
  rw [(A.trajectory_properties ht v).2.2.2]
  exact A.state_error hα h hL le_rfl hv he ⟨zero_le_one, le_rfl⟩

/-- Any solution run for at least the sufficient duration satisfies the
error estimate throughout the physical interval [0,τ]. -/
theorem Branch.elapsed_error (A : Branch E) (hα : 1 ≤ α) (h : A.expansion.IsGevrey α C R)
    (hL : 1 ≤ -Real.log A.gap) (hτ : duration α C R A.gap ≤ τ)
    {ψ : ℝ → E} (hv : ‖ψ 0‖ = 1) (he : A.H 0 (ψ 0) = A.energy 0 • ψ 0)
    (hψ : ∀ t, HasDerivAt ψ ((-Complex.I) • A.schedule τ t (ψ t)) t)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    Metric.infDist (ψ t) (Set.range (A.P (t / τ))) ≤
      error α (2 * max 1 C * max 1 R) A.gap := by
  have hp := (duration_pos A.gap_pos hL α C R).trans_le hτ
  rw [A.trajectory_unique hp hψ t]
  exact A.state_error hα h hL hτ hv he (rescale_time hp ht)

variable {ι : Type*} {p : Filter ι} {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]

/-- For any target tolerance, all sufficiently small gaps along a family
admit physical runs of duration K g⁻² |log g|^(6α). Every longer duration
also meets the tolerance at every physical time in the run, simultaneously
for every normalized initial eigenvector and every Schrödinger solution. -/
theorem physical_guarantee (A : ∀ i, Branch (V i)) (hα : 1 ≤ α)
    (hg : Tendsto (fun i => (A i).gap) p (𝓝 0))
    (hH : ∀ᶠ i in p, (A i).expansion.IsGevrey α C R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in p, 0 < duration α C R (A i).gap ∧
      ∀ τ ≥ duration α C R (A i).gap, ∀ ψ : ℝ → V i,
        ‖ψ 0‖ = 1 → (A i).H 0 (ψ 0) = (A i).energy 0 • ψ 0 →
        (∀ t, HasDerivAt ψ ((-Complex.I) • (A i).schedule τ t (ψ t)) t) →
        ∀ t ∈ Icc 0 τ, Metric.infDist (ψ t) (Set.range ((A i).P (t / τ))) < ε := by
  have ht : Tendsto (fun i => (A i).gap) p (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg, Eventually.of_forall fun i => (A i).gap_pos⟩
  have hl : Tendsto (fun i => -Real.log (A i).gap) p atTop :=
    tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp ht)
  filter_upwards [hH, hl.eventually (eventually_ge_atTop 1),
    ((error_tendsto α (2 * max 1 C * max 1 R)).comp ht).eventually (gt_mem_nhds hε)]
    with i hi hL hn
  exact ⟨duration_pos (A i).gap_pos hL α C R, fun _ hτ _ hv he hψ _ ht =>
    ((A i).elapsed_error hα hi hL hτ hv he hψ ht).trans_lt hn⟩

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
