module

import Qatlib.Concepts.QuantumDmd.SingularPhase
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Concepts.QuantumDmd
open scoped Matrix.Norms.L2Operator
open Matrix

example (X : Matrix (Fin 2) (Fin 3) ℂ) (u : Fin 2 → ℂ) (v : Fin 3 → ℂ)
    (σ scale : ℝ) (hu : X *ᵥ v = (σ : ℂ) • u) (hv : Xᴴ *ᵥ u = (σ : ℂ) • v) :
    let D := Qatlib.Concepts.CoherentSim.CoherentOAA.hermitianDilation X
    NormedSpace.exp ((Complex.I * (scale : ℂ)⁻¹) • D) *ᵥ signedSingularPair u v (-1) =
      Complex.exp ((Complex.I * (scale : ℂ)⁻¹) * (-1 * (σ : ℂ))) •
        signedSingularPair u v (-1) :=
  signed_singular_phase X u v σ scale (-1) (by simp) hu hv

private def unitMatrix : Matrix (Fin 1) (Fin 1) ℂ := 1

example :
    (1 / 4 : ℝ) ≤ reconstructedModeMass unitMatrix unitMatrix (fun _ => 1) (fun _ => 1) 2 ∧
      reconstructedModeMass unitMatrix unitMatrix (fun _ => 1) (fun _ => 1) 2 = 1 / 4 := by
  let ray : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  have hnorm : ‖ray‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ray]
  have hmode :
      (WithLp.toLp 2 (reconstructedMode unitMatrix unitMatrix (fun _ => 1) (fun _ => 1)) :
        EuclideanSpace ℂ (Fin 1)) = ray := by
    simp [reconstructedMode, unitMatrix, ray]
  have herr :
      ‖(WithLp.toLp 2 (reconstructedMode unitMatrix unitMatrix (fun _ => 1) (fun _ => 1)) :
        EuclideanSpace ℂ (Fin 1)) - (1 : ℂ) • ray‖ ≤ 0 := by
    rw [hmode]
    simp
  have hbound := reconstructed_mode_mass_lower unitMatrix unitMatrix (fun _ => 1)
    (fun _ => 1) ray 1 0 2 hnorm (norm_nonneg _) herr
  refine ⟨?_, ?_⟩
  · convert hbound using 1
    norm_num
  · rw [reconstructedModeMass, hmode, hnorm]
    norm_num

example :
    (max 0 (1 - 2) : ℝ) ^ 2 / 2 ^ 2 ≤
      reconstructedModeMass (0 : Matrix (Fin 1) (Fin 1) ℂ) unitMatrix
        (fun _ => 1) (fun _ => 1) 2 := by
  apply reconstructed_mode_mass_lower_of_norm_error
  norm_num [reconstructedMode]
