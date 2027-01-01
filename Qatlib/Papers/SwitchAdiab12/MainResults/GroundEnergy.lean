/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.GapResolvent
public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralComparison

@[expose] public section

/-!
# Tracking the ground energy without any branch regularity assumption

The ground state formulation on pages 2 and 9 of
[ElgartHagedorn2012SwitchAdiab] singles out the least spectral value.
We derive its continuity from the Hamiltonian by an inverse estimate,
with no differentiability assumption on eigenvalues or eigenvectors.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Filter Set

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The bottom of the real spectrum of a bounded self-adjoint Hamiltonian. -/
def groundEnergy (H : (E →L[ℂ] E)) : ℝ := sInf (spectrum ℝ H)

variable {H K : (E →L[ℂ] E)} {e f g g' : ℝ}

/-- On a nonzero complex Hilbert space the ground energy belongs to the spectrum
and is its least real value for every bounded self-adjoint H. -/
theorem ground_isLeast [Nontrivial E] (h : IsSelfAdjoint H) :
    IsLeast (spectrum ℝ H) (groundEnergy H) := by
  have hc : IsCompact (spectrum ℝ H) := ContinuousFunctionalCalculus.isCompact_spectrum H
  exact hc.isLeast_sInf (ContinuousFunctionalCalculus.spectrum_nonempty H h)

/-- A positive lower bound on the excitation energies isolates the spectral bottom.
No eigenprojection or ground-state basis needs to be provided. -/
theorem isolated_ground [Nontrivial E] (h : IsSelfAdjoint H) (hg : 0 < g)
    (hgap : ∀ x ∈ spectrum ℝ H, x ≠ groundEnergy H → groundEnergy H + g ≤ x) :
    Isolated H (groundEnergy H) g := by
  refine ⟨h, (ground_isLeast h).1, hg, fun x hx hn => ?_⟩
  exact le_trans (by linarith [hgap x hx hn]) (le_abs_self _)

namespace Isolated

private theorem energy_le (h : Isolated H e g) (h' : Isolated K f g')
    (hm : ∀ x ∈ spectrum ℝ H, e ≤ x) : e - f ≤ ‖H - K‖ := by
  by_cases he : e ≤ f
  · exact (sub_nonpos.mpr he).trans (norm_nonneg _)
  have hd := sub_pos.mpr (lt_of_not_ge he)
  have hb (x : ℝ) (hx : x ∈ spectrum ℝ H) : e - f ≤ ‖(x : ℂ) - (f : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (show e - f ≤ x - f by linarith [hm x hx]).trans (le_abs_self _)
  obtain ⟨_, hr, ht⟩ := resolvent_of_distance h.hermitian hd hb
  have hp : (H - (f : ℂ) • (1 : (E →L[ℂ] E))) * proj K f = (H - K) * proj K f := by
    rw [sub_mul, sub_mul, smul_mul_assoc, one_mul, h'.mul_proj, Complex.coe_smul]
  have hx : proj K f = sourceResolvent H f * ((H - K) * proj K f) := by
    rw [← hp, ← mul_assoc, hr, one_mul]
  have hy : 1 ≤ (e - f)⁻¹ * ‖H - K‖ := by
    calc
      _ = ‖proj K f‖ := h'.proj_norm.symm
      _ = ‖sourceResolvent H f * ((H - K) * proj K f)‖ := congrArg norm hx
      _ ≤ (e - f)⁻¹ * (‖H - K‖ * ‖proj K f‖) :=
        (norm_mul_le _ _).trans (mul_le_mul ht (norm_mul_le _ _) (norm_nonneg _) (by positivity))
      _ = _ := by rw [h'.proj_norm, mul_one]
  rwa [← div_eq_inv_mul, le_div_iff₀ hd, one_mul] at hy

/-- Two isolated lowest energies differ by at most the operator norm of the
Hamiltonian change. The Hamiltonians may have different gap lower bounds. -/
theorem ground_change (h : Isolated H e g) (h' : Isolated K f g')
    (hm : ∀ x ∈ spectrum ℝ H, e ≤ x) (hm' : ∀ x ∈ spectrum ℝ K, f ≤ x) :
    |e - f| ≤ ‖H - K‖ := by
  rw [abs_sub_le_iff]
  exact ⟨h.energy_le h' hm, (h'.energy_le h hm').trans_eq (norm_sub_rev K H)⟩

end Isolated

/-- On any set of rescaled times, a continuous Hamiltonian and isolated least
energies give a continuous energy function. No smoothness of that function is assumed. -/
theorem ground_continuousOn {F : ℝ → (E →L[ℂ] E)} {a : ℝ → ℝ} {S : Set ℝ}
    (hc : ContinuousOn F S) (hi : ∀ s ∈ S, Isolated (F s) (a s) g)
    (hm : ∀ s ∈ S, ∀ x ∈ spectrum ℝ (F s), a s ≤ x) :
    ContinuousOn a S := by
  intro s hs
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.mp (hc s hs))
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_eq_abs]
  exact (hi t ht).ground_change (hi s hs) (hm t ht) (hm s hs)

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
