/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.UnitarySpace16.MainResults.InverseStability
import Qatlib.Papers.UnitarySpace16.MainResults.MixedWitness
import Qatlib.Papers.UnitarySpace16.MainResults.PhaseGap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consumer tests for inverse outputs and phase and mixed-witness acceptance thresholds. -/

set_option autoImplicit false
set_option warningAsError true

open Matrix Qatlib.Papers.UnitarySpace16.MainResults
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexInnerProductSpace ComplexOrder

private noncomputable def contraction : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 / 2 : ℂ), 1]

private noncomputable def approximateInverse : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 / 4 : ℂ), 0] + contraction⁻¹

private noncomputable def firstState : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 1

private noncomputable def superposition : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (![3 / 5, 4 / 5] : Fin 2 → ℂ)

/-- A two-dimensional contraction with two distinct diagonal entries and a nonzero
inverse perturbation satisfies all three output error bounds on a unit superposition. -/
theorem perturbed_inverse_outputs :
    let x := toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) contraction⁻¹ superposition
    let y := toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) approximateInverse superposition
    ‖NormedSpace.normalize y‖ = 1 ∧
      ‖NormedSpace.normalize y - NormedSpace.normalize x‖ ≤ 1 / 2 ∧
      |‖y‖ - ‖x‖| ≤ 1 / 4 ∧ |‖⟪firstState, y⟫_ℂ‖ - ‖⟪firstState, x⟫_ℂ‖| ≤ 1 / 4 := by
  have hdet : IsUnit contraction.det := by
    rw [contraction, Matrix.det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]
    norm_num
  have hH : ‖contraction‖ ≤ 1 := by
    rw [contraction, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num [Complex.norm_div]
  have hB : ‖approximateInverse - contraction⁻¹‖ ≤ (1 / 4 : ℝ) := by
    rw [approximateInverse, add_sub_cancel_right, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num [Complex.norm_div]
  have hu : ‖firstState‖ = 1 := by simp [firstState]
  have hu' : ‖superposition‖ = 1 := by
    have hsq : ‖superposition‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [superposition, PiLp.toLp_apply, Complex.norm_div]
    rw [← Real.sqrt_sq (norm_nonneg superposition), hsq, Real.sqrt_one]
  simpa only [show (2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num] using
    inverse_outputs_stable contraction approximateInverse hdet hH
      (by norm_num : (1 / 4 : ℝ) < 1) hB firstState superposition hu hu'

/-- The ideal phase test on the distinct phases π/3 and 2π/3 accepts a unit
witness with probability at least 3/4. -/
theorem two_phase_completeness :
    ∃ ψ : EuclideanSpace ℂ (Fin 2),
      ‖ψ‖ = 1 ∧ 3 / 4 ≤ phaseTestAcceptance ![Real.pi / 3, 2 * Real.pi / 3] ψ := by
  let θ : Fin 2 → ℝ := ![Real.pi / 3, 2 * Real.pi / 3]
  have h₀ : ∀ i, 0 ≤ θ i := by
    intro i
    fin_cases i <;> simp [θ] <;> positivity
  have hπ : ∀ i, θ i ≤ Real.pi := by
    intro i
    fin_cases i <;> simp [θ] <;> linarith [Real.pi_pos]
  obtain ⟨ψ, hψ, h⟩ := (phase_test_spectral_thresholds θ h₀ hπ
    (a := Real.pi / 3) (b := 0) (by linarith [Real.pi_pos]) le_rfl).1 ⟨0, le_rfl⟩
  rw [Real.cos_pi_div_three] at h
  exact ⟨ψ, hψ, by linarith⟩

/-- At distinct interior angles π/3 and 2π/3, the uniform quadratic bound
certifies a positive gap between probabilities 3/4 and 1/4. -/
theorem two_phase_gap :
    (1 / Real.pi ^ 2) * (2 * Real.pi / 3 - Real.pi / 3) ^ 2 ≤ 3 / 4 - (1 / 4 : ℝ) := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  simpa using phase_test_gap (a := Real.pi / 3) (b := 2 * Real.pi / 3) (ε := 0)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (p := 3 / 4) (q := 1 / 4)
    (by rw [Real.cos_pi_div_three]; norm_num) (by rw [hcos]; norm_num)

/-- A one-qubit acceptance effect with nonzero eigenvalues exactly at the
soundness threshold still has mixed-witness acceptance at most 1/8. -/
theorem mixed_witness_soundness_at_threshold :
    mixedWitnessAcceptance ((1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤ 1 / 8 := by
  let Q := (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hQ : Q.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : 0 ≤ (1 / 8 : ℝ))
  have hsmall : ∀ i, hQ.isHermitian.eigenvalues i ≤
      1 / (4 * (Fintype.card (Fin 2) : ℝ)) := by
    intro i
    rw [hQ.isHermitian.eigenvalues_eq, dotProduct_comm]
    simp only [Q, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct,
      ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hQ.isHermitian.eigenvectorBasis.orthonormal.1 i]
    norm_num [Complex.smul_re]
  have h := (mixed_witness_thresholds hQ).2 hsmall
  norm_num [Q] at h
  exact h
