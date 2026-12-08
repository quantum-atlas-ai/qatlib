/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.AffineAdiabaticWave
public import Qatlib.Papers.AdiabEquiv04.MainResults.IntervalKato
public import Qatlib.Papers.AdiabEquiv04.MainResults.AdiabaticEndpoint
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh

@[expose] public section

/-!
# Endpoint accuracy of a finite affine adiabatic sweep

For the corrected inverse-time bound used with [AharonovEtAl2007Adiabatic],
Theorem 3.15, the comparison evolution transports the rank-one ground band.
The wave-operator estimate then bounds the phase-adjusted state error.
-/

set_option autoImplicit false
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
open Qatlib.Papers.AdiabBounds06.MainResults
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A normalized Rayleigh minimizer is an eigenvector at the lowest energy. -/
theorem ground_vector_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Hamiltonian ι) (hc : 0 < Fintype.card ι) (x : Vector ι) (hx : IsGroundVector H x) :
    H.mat *ᵥ x = (groundEnergy H hc : ℂ) • x := by
  calc
    _ = ∑ j, ((H.herm.eigenvalues j : ℂ) *
        ((star (eigVec H.mat H.herm j)) ⬝ᵥ x)) • eigVec H.mat H.herm j :=
      mulVec_spectral_sum H.mat H.herm x
    _ = (groundEnergy H hc : ℂ) •
        ∑ j, ((star (eigVec H.mat H.herm j)) ⬝ᵥ x) • eigVec H.mat H.herm j := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : groundEnergy H hc < H.herm.eigenvalues j
      · rw [groundVector_coeffs_vanish H hc x hx j h, mul_zero, zero_smul, smul_zero]
      · have he : H.herm.eigenvalues j = groundEnergy H hc :=
          le_antisymm (le_of_not_gt h) (groundEnergy_le_eigenvalues H hc j)
        rw [he, smul_smul]
    _ = _ := by rw [← eigVec_expansion H.mat H.herm x]

/-- Every actual ground vector is fixed by the canonical ground projection at a gapped point. -/
theorem affine_projection_fixes_ground {n : ℕ} (H₀ H₁ : Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n)) (s γ : ℝ) (hγ : 0 < γ)
    (hgap : γ ≤ spectralGap (H₀.path H₁ s) h2) (x : Vector (Fin n))
    (hx : IsGroundVector (H₀.path H₁ s) x) :
    adjugateGroundProjection (H₀.path H₁ s) (by omega) *ᵥ x = x := by
  let P := adjugateGroundProjection (H₀.path H₁ s) (by omega)
  let E := groundEnergy (H₀.path H₁ s) (by omega)
  let A := (H₀.path H₁ s).mat - (E : ℂ) • 1
  let R := affineReducedResolvent H₀ H₁ h2 s
  have hAx : A *ᵥ x = 0 := by
    dsimp only [A]
    rw [sub_mulVec, smul_mulVec, one_mulVec, ground_vector_mulVec _ (by omega) x hx, sub_self]
  have hRA : R * A = 1 - P :=
    (affine_resolvent_data H₀ H₁ h2 s γ hγ hgap).2.2.2.2.self_of_nhds.2.1
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M *ᵥ x) hRA
  simp only [← mulVec_mulVec, hAx, mulVec_zero, sub_mulVec, one_mulVec] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- For a gapped affine path, the same comparison evolution used by
the wave bound transports the initial canonical ground projection. -/
private theorem affine_kato {n : ℕ} (H₀ H₁ : Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n))
    (τ γ : ℝ) (hγ : 0 < γ) (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ ≤ spectralGap (H₀.path H₁ s) h2) :
    let clip := fun u : ℝ => (Set.projIcc 0 1 (by norm_num) u : ℝ)
    let H := fun u => (H₀.path H₁ u).mat
    let P := fun u => adjugateGroundProjection (H₀.path H₁ u) (by omega)
    let V := affineProjectionVelocity H₀ H₁ h2
    let W := UτA τ H (P ∘ clip) (V ∘ clip) 1
    W ∈ unitaryGroup (Fin n) ℂ ∧ W * P 0 = P 1 * W := by
  intro clip H P V W
  have hAt (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :=
    affine_adiabatic_point H₀ H₁ h2 u γ hγ (hgap u hu)
  have hSpec (u : ℝ) (hu : 0 < spectralGap (H₀.path H₁ u) h2) :=
    adjugate_ground_projection_spec (H₀.path H₁ u) h2 hu
  have hClipMem (u : ℝ) : clip u ∈ Set.Icc 0 1 :=
    (Set.projIcc (0 : ℝ) 1 (by norm_num) u).property
  have hClipEq (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : clip u = u := by
    change (Set.projIcc (0 : ℝ) 1 (by norm_num) u : ℝ) = u
    rw [Set.projIcc_of_mem _ hu]
  have hClip : Continuous clip := continuous_subtype_val.comp continuous_projIcc
  have hHc : Continuous H := by
    change Continuous (fun u => (H₀.path H₁ u).mat)
    simp_rw [affine_matrix_eq]
    fun_prop
  have hP : ContinuousOn P (Set.Icc 0 1) := fun u hu =>
    (hAt u hu).1.continuousAt.continuousWithinAt
  have hV : ContinuousOn V (Set.Icc 0 1) := fun u hu =>
    (hAt u hu).2.2.2.1.continuousAt.continuousWithinAt
  have hPc : Continuous (P ∘ clip) := hP.comp_continuous hClip hClipMem
  have hVc : Continuous (V ∘ clip) := hV.comp_continuous hClip hClipMem
  have hPh (u : ℝ) : ((P ∘ clip) u)ᴴ = (P ∘ clip) u :=
    (hAt (clip u) (hClipMem u)).2.1
  have hVh (u : ℝ) : ((V ∘ clip) u)ᴴ = (V ∘ clip) u :=
    (hAt (clip u) (hClipMem u)).2.2.2.2.1
  refine ⟨UτA_mem_unitary τ H _ _ (fun u => (H₀.path H₁ u).herm) hPh hVh hHc hPc hVc 1, ?_⟩
  apply adiabatic_intertwining_on_interval τ 1 (by norm_num) H P _ _
    (fun u => (H₀.path H₁ u).herm) hPh hVh hHc hPc hVc
  · intro u hu
    change P (clip u) = P u
    rw [hClipEq u hu]
  · intro u hu
    change HasDerivAt P (V (clip u)) u
    rw [hClipEq u hu]
    exact (hAt u hu).2.2.1
  · intro u hu
    have h := hSpec u (hγ.trans_le (hgap u hu))
    exact h.2.2.2.2.1.trans h.2.2.2.2.2.symm
  · intro u hu
    filter_upwards [affine_gap_eventually_positive H₀ H₁ h2 u (hγ.trans_le (hgap u hu))]
      with v hv
    exact (hSpec v hv).2.1

/-- The exact ordered evolution on a gapped affine path prepares the terminal
normalized ground state up to phase, with explicit inverse-time error. -/
theorem affine_sweep_phase_error {n : ℕ} (H₀ H₁ : Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n)) (τ γ : ℝ) (hτ : τ ≠ 0) (hγ : 0 < γ)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ ≤ spectralGap (H₀.path H₁ s) h2)
    (x y : Vector (Fin n)) (hx : IsGroundVector (H₀.path H₁ 0) x)
    (hy : IsGroundVector (H₀.path H₁ 1) y) :
    let H := fun u => (H₀.path H₁ u).mat
    let d := ‖H₁.mat - H₀.mat‖
    PhaseClose (Uτ τ H 1 *ᵥ x) y
      ((2 * (d / γ ^ 2) + (30 * d ^ 2 / γ ^ 3 + (2 * d / γ) * (d / γ ^ 2))) / |τ|) := by
  intro H d
  let clip := fun u : ℝ => (Set.projIcc 0 1 (by norm_num) u : ℝ)
  let P := fun u => adjugateGroundProjection (H₀.path H₁ u) (by omega)
  let V := affineProjectionVelocity H₀ H₁ h2
  let U := Uτ τ H 1
  let W := UτA τ H (P ∘ clip) (V ∘ clip) 1
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hPX : P 0 *ᵥ x = x := affine_projection_fixes_ground H₀ H₁ h2 0 γ hγ (hgap 0 h0) x hx
  have hPY : P 1 *ᵥ y = y := affine_projection_fixes_ground H₀ H₁ h2 1 γ hγ (hgap 1 h1) y hy
  have hRank : (P 1).rank = 1 :=
    (adjugate_ground_projection_spec (H₀.path H₁ 1) h2 (hγ.trans_le (hgap 1 h1))).2.2.2.1
  obtain ⟨hUnit, hKato⟩ := affine_kato H₀ H₁ h2 τ γ hγ hgap
  obtain ⟨z, hz, hErr⟩ := phase_close_of_wave_operator U W (P 0) (P 1) hUnit hRank hKato
    x y hx.1 hy.1 hPX hPY
  refine ⟨z, hz, hErr.trans ?_⟩
  change ‖waveOperator τ H (P ∘ clip) (V ∘ clip) 1 - 1‖ ≤ _
  have hw := affine_wave_operator_bound H₀ H₁ h2 τ γ 1 hτ hγ h1 hgap
  change ‖waveOperator τ H (P ∘ clip) (V ∘ clip) 1 - 1‖ ≤
    ((2 * (d / γ ^ 2) + 1 * (30 * d ^ 2 / γ ^ 3 + (2 * d / γ) * (d / γ ^ 2))) / |τ|) at hw
  rwa [one_mul] at hw

end Qatlib.Papers.AdiabEquiv04.MainResults
