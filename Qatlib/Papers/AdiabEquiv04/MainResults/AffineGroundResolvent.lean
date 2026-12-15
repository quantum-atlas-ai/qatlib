/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockGroundEnergy
public import Qatlib.Papers.AdiabEquiv04.MainResults.GroundBandData
public import Qatlib.Papers.AdiabEquiv04.MainResults.ReducedClockResolvent
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError

@[expose] public section

/-!
# Complementary resolvent along a finite affine Hamiltonian path

The corrected analysis of [AharonovEtAl2007Adiabatic], Theorem 3.15,
uses a uniformly gapped affine path on the full physical space. A
positive pointwise gap gives smooth ground-band data and an inverse-gap
bound on the complementary resolvent.
-/

set_option autoImplicit false
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ContDiff
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_one_le)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The matrix of the affine path is initial matrix plus parameter times drive. -/
theorem affine_matrix_eq {n : ℕ} (H₀ H₁ : Hamiltonian (Fin n)) (s : ℝ) :
    (H₀.path H₁ s).mat = H₀.mat + s • (H₁.mat - H₀.mat) := by
  ext i j
  simp [Hamiltonian.path, Hamiltonian.add, Hamiltonian.realSmul, Matrix.smul_apply,
    Complex.real_smul]
  ring

/-- The operator norm of the affine drive is a Lipschitz constant for
each ordered eigenvalue, counting multiplicity. -/
theorem affine_eigenvalues_lipschitz {n : ℕ} (H₀ H₁ : Hamiltonian (Fin n))
    (j : Fin (Fintype.card (Fin n))) :
    LipschitzWith ‖H₁.mat - H₀.mat‖₊ (fun s => (H₀.path H₁ s).herm.eigenvalues₀ j) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := (ordered_hermitian_weyl_and_hoffman_wielandt (Fin n)
    (H₀.path H₁ s).mat (H₀.path H₁ t).mat (H₀.path H₁ s).herm (H₀.path H₁ t).herm).1 j
  have hdiff : (H₀.path H₁ s).mat - (H₀.path H₁ t).mat =
      (s - t) • (H₁.mat - H₀.mat) := by
    rw [affine_matrix_eq, affine_matrix_eq, sub_smul]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_comm] at h
  simpa only [orderedHermitianValues, Real.dist_eq, coe_nnnorm] using h

/-- A positive gap of the affine path persists in a real neighbourhood of the gapped point. -/
theorem affine_gap_eventually_positive {n : ℕ} (H₀ H₁ : Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n)) (s : ℝ) (hgap : 0 < spectralGap (H₀.path H₁ s) h2) :
    ∀ᶠ t in 𝓝 s, 0 < spectralGap (H₀.path H₁ t) h2 := by
  let j₁ : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 2, by omega⟩
  let j₀ : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1, by omega⟩
  have hcont : Continuous (fun t => spectralGap (H₀.path H₁ t) h2) :=
    (affine_eigenvalues_lipschitz H₀ H₁ j₁).continuous.sub
      (affine_eigenvalues_lipschitz H₀ H₁ j₀).continuous
  exact hcont.continuousAt (Ioi_mem_nhds hgap)

/-- The derivative of the energy-shifted Hamiltonian has norm at most twice
the affine drive, by the same Lipschitz estimate for the ground energy. -/
theorem affine_shift_derivative {n : ℕ} (H₀ H₁ : Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n)) (s eDot : ℝ)
    (he : HasDerivAt (fun t => groundEnergy (H₀.path H₁ t) (by omega)) eDot s) :
    let B := H₁.mat - H₀.mat
    let Adot := B - (eDot : ℂ) • 1
    HasDerivAt (fun t => (H₀.path H₁ t).mat - (groundEnergy (H₀.path H₁ t) (by omega) : ℂ) • 1)
      Adot s ∧ ‖Adot‖ ≤ 2 * ‖B‖ := by
  intro B Adot
  let j : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1, by omega⟩
  have heNorm : ‖eDot‖ ≤ ‖B‖ := by
    simpa only [coe_nnnorm] using he.le_of_lipschitz (affine_eigenvalues_lipschitz H₀ H₁ j)
  have hH : HasDerivAt (fun t => (H₀.path H₁ t).mat) B s := by
    simp_rw [affine_matrix_eq]
    simpa using ((hasDerivAt_id s).smul_const B).const_add H₀.mat
  have hE := he.ofReal_comp.smul_const (1 : Matrix (Fin n) (Fin n) ℂ)
  refine ⟨hH.sub hE, ?_⟩
  change ‖B - (eDot : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ _
  calc
    _ ≤ ‖B‖ + ‖(eDot : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖B‖ + ‖B‖ := by
      rw [norm_smul, Complex.norm_real]
      exact add_le_add le_rfl
        ((mul_le_of_le_one_right (norm_nonneg eDot) l2_norm_one_le).trans heNorm)
    _ = _ := by ring

/-- The complementary inverse associated with the canonical ground-state projection. -/
def affineReducedResolvent {n : ℕ} (H₀ H₁ : Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n)) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  reducedResolventOfProjection
    ((H₀.path H₁ s).mat - (groundEnergy (H₀.path H₁ s) (by omega) : ℂ) • 1)
    (adjugateGroundProjection (H₀.path H₁ s) (by omega))

/-- A positive gap gives smooth projection and resolvent data together with
the complementary inverse identities and the inverse-gap norm bound. -/
theorem affine_resolvent_data {n : ℕ} (H₀ H₁ : Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n)) (s γ : ℝ) (hγ : 0 < γ)
    (hgap : γ ≤ spectralGap (H₀.path H₁ s) h2) :
    let E := fun t => groundEnergy (H₀.path H₁ t) (by omega)
    let P := fun t => adjugateGroundProjection (H₀.path H₁ t) (by omega)
    let A := fun t => (H₀.path H₁ t).mat - (E t : ℂ) • 1
    let R := affineReducedResolvent H₀ H₁ h2
    ContDiffAt ℝ ∞ E s ∧ ContDiffAt ℝ ∞ P s ∧ ContDiffAt ℝ ∞ R s ∧ ‖R s‖ ≤ 1 / γ ∧
      (∀ᶠ t in 𝓝 s, A t * R t = 1 - P t ∧ R t * A t = 1 - P t ∧
        P t * R t = 0 ∧ R t * P t = 0) := by
  intro E P A R
  have hPoint (t g : ℝ) (hg : 0 < g) (hle : g ≤ spectralGap (H₀.path H₁ t) h2) :
      IsUnit (A t + P t) ∧ A t * R t = 1 - P t ∧ R t * A t = 1 - P t ∧
      P t * R t = 0 ∧ R t * P t = 0 ∧ ‖R t‖ ≤ 1 / g := by
    obtain ⟨D, hm, hDg, hrank, hlam⟩ := ground_band_data_of_gap (H₀.path H₁ t) h2 g hg hle
    have hP := adjugate_ground_projection_spec (H₀.path H₁ t) h2 (hg.trans_le hle)
    have h := reduced_resolvent_of_rank_one_band (H₀.path H₁ t).mat (P t) (E t)
      D hm hrank hlam ⟨hP.2.1, hP.2.2.1⟩ hP.2.2.2.1 hP.2.2.2.2.1
    have hR : R t = reducedResolventOfProjection (A t) (P t) := rfl
    rw [hR]
    dsimp only [A]
    simpa only [hDg] using h
  have hpos : 0 < spectralGap (H₀.path H₁ s) h2 := hγ.trans_le hgap
  have hnow := hPoint s γ hγ hgap
  have hH : ContDiffAt ℝ ∞ (fun t => (H₀.path H₁ t).mat) s := by
    simp_rw [affine_matrix_eq]
    fun_prop
  have hE : ContDiffAt ℝ ∞ E s :=
    ground_energy_contDiffAt_of_gap (H₀.path H₁) h2 s hH hpos
  have heC : ContDiffAt ℝ ∞ (fun t => (E t : ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffAt.fun_comp s hE
  have hA : ContDiffAt ℝ ∞ A s := hH.sub (heC.smul contDiffAt_const)
  have hP : ContDiffAt ℝ ∞ P s :=
    ground_projection_contDiffAt_of_gap (H₀.path H₁) h2 s hH hpos
  have hR : ContDiffAt ℝ ∞ R s := reduced_resolvent_contDiffAt A P s hA hP hnow.1
  have hNear : ∀ᶠ t in 𝓝 s, A t * R t = 1 - P t ∧ R t * A t = 1 - P t ∧
      P t * R t = 0 ∧ R t * P t = 0 := by
    filter_upwards [affine_gap_eventually_positive H₀ H₁ h2 s hpos] with t ht
    have h := hPoint t (spectralGap (H₀.path H₁ t) h2) ht le_rfl
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  exact ⟨hE, hP, hR, hnow.2.2.2.2.2, hNear⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
