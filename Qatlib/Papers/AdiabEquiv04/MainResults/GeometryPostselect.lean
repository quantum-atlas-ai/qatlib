/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.BlockEncoding.Postselection
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryAccept

@[expose] public section

/-!
# Stability of the late-shape postselection

The physical shape measurement of [AharonovEtAl2007Adiabatic],
§4.5, is applied to a state close to the padded history. This
module controls the success probability and the normalized
accepted state in the same physical-to-logical coordinates.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Concepts.BlockEncoding.Postselection (stateVector normalize_error_of_gap norm_sq_error)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation (normSq_smul_complex)

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Coordinate squared norm agrees with the Euclidean squared norm. -/
theorem geometry_euclidean_sq {I : Type} [Fintype I] (ψ : Vector I) :
    ‖stateVector ψ‖ ^ 2 = normSq ψ := by
  simpa only [stateVector, normSq, Complex.normSq_eq_norm_sq] using
    (EuclideanSpace.norm_sq_eq (stateVector ψ))

/-- Coordinate Euclidean distance agrees with the norm of the corresponding vector difference. -/
theorem geometry_euclidean_dist {I : Type} [Fintype I] (ψ φ : Vector I) :
    ‖stateVector ψ - stateVector φ‖ = l2Dist ψ φ := by
  rw [show stateVector ψ - stateVector φ = stateVector (ψ - φ) by rfl]
  unfold l2Dist
  rw [← geometry_euclidean_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Normalize the accepted shape amplitudes in the decoded joint basis. -/
def geometryPostselect {n R : ℕ} (k : Fin (clockLength n R + 1)) (ψ : Vector (Basis n R)) :
    Vector (AcceptedBasis k) :=
  WithLp.ofLp (NormedSpace.normalize (stateVector (geometryAcceptVector k ψ)))

/-- A nonzero accepted branch gives a normalized postselected state. -/
theorem geometry_postselect_normalized {n R : ℕ} (k : Fin (clockLength n R + 1))
    (ψ : Vector (Basis n R)) (h : 0 < normSq (geometryAcceptVector k ψ)) :
    IsNormalized (geometryPostselect k ψ) := by
  have hn : stateVector (geometryAcceptVector k ψ) ≠ 0 := by
    intro hz
    rw [← geometry_euclidean_sq, hz, norm_zero, zero_pow (by decide)] at h
    exact (lt_irrefl _ h)
  change normSq (geometryPostselect k ψ) = 1
  rw [← geometry_euclidean_sq]
  change ‖NormedSpace.normalize (stateVector (geometryAcceptVector k ψ))‖ ^ 2 = 1
  rw [NormedSpace.norm_normalize hn, one_pow]

/-- A physical vector error controls both success mass and the conditional vector error. -/
theorem geometry_postselect_stability {n R : ℕ} (hn : 0 < n) (k : Fin (clockLength n R + 1))
    (ψ φ : Vector (Basis n R)) (hφ : IsNormalized φ) (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (he : l2Dist ψ φ ≤ d) (hg : d < Real.sqrt (normSq (geometryAcceptVector k φ))) :
    0 < normSq (geometryAcceptVector k ψ) ∧
      normSq (geometryAcceptVector k φ) - 3 * d ≤ normSq (geometryAcceptVector k ψ) ∧
      l2Dist (geometryPostselect k ψ) (geometryPostselect k φ) ≤
        2 * d / Real.sqrt (normSq (geometryAcceptVector k φ)) := by
  let X := stateVector (geometryAcceptVector k φ)
  let Y := stateVector (geometryAcceptVector k ψ)
  have hX : ‖X‖ = Real.sqrt (normSq (geometryAcceptVector k φ)) := by
    rw [← geometry_euclidean_sq, Real.sqrt_sq (norm_nonneg _)]
  have hX₁ : ‖X‖ ≤ 1 := by
    rw [hX]
    apply Real.sqrt_le_iff.mpr
    exact ⟨zero_le_one, by rw [one_pow]; exact (geometry_accept_norm_le hn k φ).trans hφ.le⟩
  have hnorm : ‖Y - X‖ ≤ d := by
    rw [geometry_euclidean_dist]
    exact (geometry_accept_dist_le hn k ψ φ).trans he
  have hgap : d < ‖X‖ := hX ▸ hg
  obtain ⟨hY, herr⟩ := normalize_error_of_gap hnorm hgap
  have hsq := norm_sq_error hnorm
  have hdif : |‖Y‖ ^ 2 - ‖X‖ ^ 2| ≤ 3 * d :=
    hsq.trans (by nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [hX₁, hd'] : 2 * ‖X‖ + d ≤ 3) hd])
  refine ⟨?_, ?_, ?_⟩
  · rw [← geometry_euclidean_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hY)
  · rw [← geometry_euclidean_sq, ← geometry_euclidean_sq]
    linarith only [(abs_le.mp hdif).1]
  · rw [← geometry_euclidean_dist]
    change ‖NormedSpace.normalize Y - NormedSpace.normalize X‖ ≤ _
    rwa [hX] at herr

/-- A global phase does not change the physical probability of acceptance. -/
theorem geometry_accept_phase {n R : ℕ} (k : Fin (clockLength n R + 1)) (ψ : Vector (Basis n R))
    (z : ℂ) (hz : Complex.normSq z = 1) :
    normSq (geometryAcceptVector k (z • ψ)) = normSq (geometryAcceptVector k ψ) := by
  change normSq (z • geometryAcceptVector k ψ) = _
  exact (normSq_smul_complex z (geometryAcceptVector k ψ)).trans (by rw [hz, one_mul]; rfl)

/-- Phase adjustment commutes with normalizing the accepted amplitudes. -/
theorem geometry_postselect_phase {n R : ℕ} (k : Fin (clockLength n R + 1)) (ψ : Vector (Basis n R))
    (z : ℂ) (hz : Complex.normSq z = 1) :
    geometryPostselect k (z • ψ) = z • geometryPostselect k ψ := by
  have hNorm : ‖z‖ = 1 := by rw [Complex.norm_def, hz, Real.sqrt_one]
  change WithLp.ofLp (NormedSpace.normalize (z • stateVector (geometryAcceptVector k ψ))) =
    z • WithLp.ofLp (NormedSpace.normalize (stateVector (geometryAcceptVector k ψ)))
  simp only [NormedSpace.normalize, norm_smul, hNorm, one_mul, WithLp.ofLp_smul]
  exact smul_comm _ _ _

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
