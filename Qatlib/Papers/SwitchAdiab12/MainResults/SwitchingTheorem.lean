/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.RuntimeEnvelope

@[expose] public section

/-!
# Uniform adiabatic convergence at small gaps

This is [ElgartHagedorn2012SwitchAdiab, Theorem I.2] for a continuous
choice of isolated energy. The Hamiltonian, Hilbert space, spectral
multiplicity, input vector and runtime may all vary with the index.
The exponent α and the constants C, R are held fixed as required for a
gap-independent threshold.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Filter Set Evolution Branch Truncation

open scoped Topology

variable {ι : Type*} {p : Filter ι} {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
  (A : ∀ i, Branch (V i)) (τ : ι → ℝ) {α C R : ℝ}

private theorem small (hg : Tendsto (fun i => (A i).gap) p (𝓝 0))
    (α C R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in p, 1 ≤ -Real.log (A i).gap ∧
      error α (2 * max 1 C * max 1 R) (A i).gap < ε := by
  have ht : Tendsto (fun i => (A i).gap) p (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg, Eventually.of_forall fun i => (A i).gap_pos⟩
  have hl : Tendsto (fun i => -Real.log (A i).gap) p atTop :=
    tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp ht)
  exact (hl.eventually (eventually_ge_atTop 1)).and
    (((error_tendsto α (2 * max 1 C * max 1 R)).comp ht).eventually (gt_mem_nhds hε))

/-- For fixed Gevrey constants, if the gaps tend to zero and the runtime is
eventually at least K g⁻² |log g|^(6α), the transported projection converges
in operator norm uniformly on [0,1]. The Hilbert spaces may vary. -/
theorem uniform_projection (hα : 1 ≤ α)
    (hg : Tendsto (fun i => (A i).gap) p (𝓝 0))
    (hH : ∀ᶠ i in p, (A i).expansion.IsGevrey α C R)
    (ht : ∀ᶠ i in p, timeConstant α C R * ((A i).gap⁻¹) ^ 2 *
      |Real.log (A i).gap| ^ (6 * α) ≤ τ i) :
    TendstoUniformlyOn
      (fun i s => ‖transport (A i).H (τ i) ((A i).P 0) s - (A i).P s‖)
      (fun _ => (0 : ℝ)) p (Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [small A hg α C R hε, hH, ht] with i hi hh hτ
  intro s hs
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)]
  exact ((A i).projection_error hα hh hi.1 hτ hs).trans_lt hi.2

/-- Theorem I.2 for continuously tracked isolated energies and the actual
Schrödinger evolution. With α, C and R fixed and positive gaps tending to zero,
any durations eventually above K g⁻² |log g|^(6α) give uniformly vanishing
distance to the instantaneous eigenspaces on [0,1] for unit initial eigenvectors. -/
theorem theorem_I_2 (v : ∀ i, V i) (hα : 1 ≤ α)
    (hg : Tendsto (fun i => (A i).gap) p (𝓝 0))
    (hH : ∀ᶠ i in p, (A i).expansion.IsGevrey α C R)
    (ht : ∀ᶠ i in p, timeConstant α C R * ((A i).gap⁻¹) ^ 2 *
      |Real.log (A i).gap| ^ (6 * α) ≤ τ i)
    (hv : ∀ᶠ i in p, ‖v i‖ = 1 ∧ (A i).H 0 (v i) = (A i).energy 0 • v i) :
    TendstoUniformlyOn
      (fun i s => Metric.infDist (state (A i).H (τ i) (v i) s) (Set.range ((A i).P s)))
      (fun _ => (0 : ℝ)) p (Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (uniform_projection A τ hα hg hH ht) ε hε, hv] with i hi h
  intro s hs
  have he := hi s hs
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)] at he
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg Metric.infDist_nonneg]
  exact ((A i).state_error_le h.1 h.2 (τ i) s).trans_lt he

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
