/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TensorPCA19.MainResults.OccupationRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Consumer checks for the occupation-space Tensor PCA estimates

Two sites with two levels admit a normalized superposition of the fully planted and fully
unoccupied configurations. The recovery and detection examples include a nonzero diagonal
perturbation.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Qatlib.Papers.TensorPCA19.MainResults
open scoped BigOperators RealInnerProductSpace

private abbrev Config := Fin 2 → Fin 2
private abbrev State := EuclideanSpace ℝ Config

/-- A unit vector with nonzero amplitudes on both fully occupied and empty configurations. -/
private def ψ : State :=
  PiLp.single 2 (fun _ => 0) (3 / 5) + PiLp.single 2 (fun _ => 1) (4 / 5)

/-- A nonzero uniform spectral perturbation of the four-dimensional Hamiltonian. -/
private def perturbation : State →L[ℝ] State :=
  Matrix.toEuclideanCLM (n := Config) (𝕜 := ℝ) (Matrix.diagonal fun _ => 1 / 4)

/-- The two constant configurations are distinct. -/
private theorem full_ne_empty : (fun _ : Fin 2 => (0 : Fin 2)) ≠ fun _ => 1 := by
  intro h
  have he := congrFun h (0 : Fin 2)
  norm_num at he

/-- The two distinct configuration vectors are orthogonal in the Euclidean norm. -/
private theorem state_norm : ‖ψ‖ = 1 := by
  have hsq : ‖ψ‖ ^ 2 = 1 := by
    unfold ψ
    rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)]
    · norm_num
    · simp [EuclideanSpace.inner_single_left, full_ne_empty]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp (hsq.trans (by norm_num))

/-- The spike contributes only on the fully occupied component of the superposition. -/
private theorem state_energy : (spikeHamiltonian (0 : Fin 2) 2 4).rayleighQuotient ψ = 36 / 25 := by
  rw [spike_rayleigh_eq _ _ _ _ state_norm, Finset.sum_eq_single (fun _ => 0)]
  · norm_num [ψ, full_ne_empty, signalOccupation]
  · intro x _ hx
    by_cases hy : x = fun _ => 1
    · subst x
      norm_num [signalOccupation]
    · simp [ψ, hx, hy]
  · simp

open scoped Matrix.Norms.L2Operator in
/-- The uniform diagonal perturbation has spectral norm one quarter. -/
private theorem perturbation_norm : ‖perturbation‖ = 1 / 4 := by
  rw [perturbation, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal, pi_norm_const]
  norm_num [Real.norm_eq_abs]

example :
    oneParticleOverlap (0 : Fin 2) ψ =
      (∑ j : Fin 2, ∑ x : Config, if x j = 0 then ψ x ^ 2 else 0) / 2 :=
  one_particle_overlap_eq_average _ _

example :
    (spikeHamiltonian (n := 2) (0 : Fin 2) 2 4).rayleighQuotient (plantedState (0 : Fin 2)) = 4 := by
  norm_num [planted_spike_energy]

example : 36 / 25 ≤ (4 * (2 : ℕ).choose 2) * oneParticleOverlap (0 : Fin 2) ψ := by
  rw [← state_energy]
  exact spike_energy_le_one_particle_overlap _ (by decide) (by norm_num) (by decide) _ state_norm

example : (1 - 1 / 4) / (4 * (2 : ℕ).choose 2) ≤ oneParticleOverlap (0 : Fin 2) ψ := by
  apply one_particle_overlap_of_high_energy (k := 2) _ (by decide) (by decide) (by norm_num)
    perturbation perturbation_norm.le ψ state_norm
  rw [ContinuousLinearMap.rayleighQuotient_add, state_energy]
  have hb := perturbation.rayleighQuotient_le_norm ψ
  rw [perturbation_norm, abs_le] at hb
  linarith [hb.1]

example :
    (⨆ v : {v : State // v ≠ 0}, perturbation.rayleighQuotient v) < 2 ∧
      2 ≤ ⨆ v : {v : State // v ≠ 0},
        (spikeHamiltonian (0 : Fin 2) 2 4 + perturbation).rayleighQuotient v := by
  apply spectral_detection_of_planted_energy _ _ _ perturbation perturbation (signalError := 1 / 4)
  · rw [perturbation_norm]
    norm_num
  · have hb := perturbation.rayleighQuotient_le_norm (plantedState (n := 2) (0 : Fin 2))
    rw [perturbation_norm, abs_le] at hb
    exact hb.1
  · norm_num

#print axioms one_particle_overlap_eq_average
#print axioms spike_rayleigh_eq
#print axioms planted_spike_energy
#print axioms spike_energy_le_one_particle_overlap
#print axioms one_particle_overlap_of_high_energy
#print axioms spectral_detection_of_planted_energy
