/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.IntervalData
public import Qatlib.Papers.SwitchAdiab12.MainResults.SwitchingTheorem

@[expose] public section

/-!
# The switching theorem from a spectral gap above the ground energy

This version of [ElgartHagedorn2012SwitchAdiab, (I.1), Theorem I.2]
takes only the input Hamiltonians, their regularity and the gap above
the bottom of each spectrum. It applies to every solution starting in
a normalized ground state, including at infinite multiplicity.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Filter Set Evolution Branch

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The spectral data used in the expansion have genuine orthogonal projections
and a two-sided resolvent on every gap circle, as required in (III.4). -/
theorem Branch.expansion_spectral (A : Branch E) :
    A.expansion.IsProjection ∧ A.expansion.ResolventBound := by
  refine ⟨fun t => (A.isolated t).idempotent, A.gap_pos, ?_⟩
  intro t _ z hz
  obtain ⟨hl, hr, he⟩ := (A.isolated t).circle_resolvent (z := z) hz
  exact ⟨_, hl, hr, he.le⟩

variable {ι : Type*} {p : Filter ι} {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
  [∀ i, Nontrivial (V i)]

/-- Theorem I.2 for the ground state. For fixed Gevrey parameters, a positive
excitation gap tending to zero, and runtimes eventually above the stated
threshold, the distance of any solution of (I.1) to the full ground eigenspace
tends to zero uniformly in rescaled time. Only interval spectral data are used. -/
theorem ground_switch (H : ∀ i, ℝ → (V i →L[ℂ] V i)) (g τ : ι → ℝ) (ψ : ∀ i, ℝ → V i)
    {α C R : ℝ} (hα : 1 < α) (hC : 0 < C) (hR : 0 < R)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (H i))
    (hsupp : ∀ i, Function.support (deriv (H i)) ⊆ Icc (0 : ℝ) 1)
    (hG : ∀ᶠ i in p, ∀ k : ℕ, 1 ≤ k → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv k (H i) s‖ ≤ C * R ^ k * (k : ℝ) ^ (α * k))
    (hh : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H i s))
    (hpos : ∀ i, 0 < g i) (hg : Tendsto g p (𝓝 0))
    (hgap : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ spectrum ℝ (H i s), x ≠ groundEnergy (H i s) →
      groundEnergy (H i s) + g i ≤ x)
    (ht : ∀ᶠ i in p, timeConstant α C R * ((g i)⁻¹) ^ 2 * |Real.log (g i)| ^ (6 * α) ≤ τ i)
    (hv : ∀ᶠ i in p, ‖ψ i 0‖ = 1 ∧ H i 0 (ψ i 0) = groundEnergy (H i 0) • ψ i 0)
    (hψ : ∀ i s, HasDerivAt (ψ i) ((-Complex.I * (τ i : ℂ)) • H i s (ψ i s)) s) :
    TendstoUniformlyOn
      (fun i s => Metric.infDist (ψ i s) {x | H i s x = groundEnergy (H i s) • x})
      (fun _ => (0 : ℝ)) p (Icc 0 1) := by
  let A (i : ι) := ground (H i) (g i) (hsmooth i) (hsupp i) (hh i) (hpos i) (hgap i)
  have hG' : ∀ᶠ i in p, (A i).expansion.IsGevrey α C R :=
    hG.mono fun i hi => ⟨hC, hR, hsupp i, hi⟩
  have he (i : ι) (s : ℝ) : ψ i s = state (H i) (τ i) (ψ i 0) s :=
    determined (hsmooth i).continuous (fun t => ((A i).isolated t).hermitian) (hψ i) s
  have hr (i : ι) (s : ℝ) :
      {x | H i s x = groundEnergy (H i s) • x} = Set.range ((A i).P s) :=
    ((A i).isolated s).range_proj.symm
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (theorem_I_2 A τ (fun i => ψ i 0) hα.le hg hG' ht hv) ε hε] with i hi
  intro s hs
  rw [hr, he i s]
  exact hi s hs

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
