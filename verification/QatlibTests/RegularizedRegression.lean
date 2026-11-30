/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QRegularLS22.MainResults.AugmentedRegression
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Consumers of the regularized least-squares reductions

The data matrix couples two coordinates, the penalty is the identity, and the
input has both entries nonzero. Weighted and generalized regression use the
same nonidentity metric through a weight matrix and an inverse covariance.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QRegularLS22.MainResults
open Qatlib.Papers.QRegularLS22.MainResults
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LocalMachine.LocalTransport

namespace QatlibTests.RegularizedRegression

private def A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 3]
private def L : Matrix (Fin 2) (Fin 2) ℂ := 1
private def b : Fin 2 → ℂ := ![1, 2]
private def D : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
private def W : Matrix (Fin 2) (Fin 2) ℂ := (4 : ℂ) • 1
private def Ω : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℂ) • 1

/-- The entries of the coupled data matrix are real. -/
private theorem adjoint_data : Aᴴ = Aᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]

/-- The identity penalty has real entries. -/
private theorem adjoint_penalty : Lᴴ = Lᵀ := by simp [L]

/-- Squaring the whitening factor gives the weight matrix. -/
private theorem whitening_factor : Dᴴ * D = W := by
  norm_num [D, W, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The inverse covariance is the nonidentity weight matrix. -/
private theorem inverse_covariance : Ω⁻¹ = W := by
  apply Matrix.inv_eq_left_inv
  norm_num [Ω, W, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- At regularization strength four the ordinary Gram determinant is nonzero. -/
private theorem ordinary_gram :
    IsUnit (Aᵀ * A + (4 : ℂ) • (Lᵀ * L)).det := by
  rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
  norm_num [A, L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- At regularization strength four the weighted Gram determinant is nonzero. -/
private theorem weighted_gram :
    IsUnit (Aᵀ * W * A + (4 : ℂ) • (Lᵀ * L)).det := by
  rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
  norm_num [A, L, W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

example :
    (‖A‖ + Real.sqrt 4 * ‖L‖) / 2 ≤ ‖augmentedMatrix A L 4‖ ∧
      ‖augmentedMatrix A L 4‖ ≤ ‖A‖ + Real.sqrt 4 * ‖L‖ :=
  augmented_spectral_norm_bounds A L 4

example :
    ‖augmentedMatrix A L 4‖ * ‖matrixPseudoinverse (augmentedMatrix A L 4)‖ ≤
      (‖A‖ + Real.sqrt 4 * ‖L‖) / (Real.sqrt 4 * 1) := by
  refine augmented_effective_condition_le A L (by norm_num) (by norm_num) fun x => ?_
  simp [L]

example :
    leastSquaresVector (augmentedMatrix A L 4) (Sum.elim b 0) =
      Sum.elim (regLSVec A L 4 b) 0 :=
  ordinary_solution_eq_augmented A L (by norm_num) adjoint_data adjoint_penalty b
    (by simpa using ordinary_gram)

example :
    leastSquaresVector (augmentedMatrix (D * A) L 4) (Sum.elim (D *ᵥ b) 0) =
      Sum.elim (weightedLSVec A L W 4 b) 0 :=
  weighted_solution_eq_augmented A L D W (by norm_num) adjoint_data adjoint_penalty
    whitening_factor b (by simpa using weighted_gram)

example :
    leastSquaresVector (augmentedMatrix (D * A) L 4) (Sum.elim (D *ᵥ b) 0) =
      Sum.elim (generalizedLSVec A L Ω 4 b) 0 :=
  generalized_solution_eq_augmented A L D Ω (by norm_num) adjoint_data adjoint_penalty
    (whitening_factor.trans inverse_covariance.symm) b
    (by simpa [inverse_covariance] using weighted_gram)

#print axioms augmented_spectral_norm_bounds
#print axioms augmented_effective_condition_le
#print axioms ordinary_solution_eq_augmented
#print axioms weighted_solution_eq_augmented
#print axioms generalized_solution_eq_augmented

end QatlibTests.RegularizedRegression
