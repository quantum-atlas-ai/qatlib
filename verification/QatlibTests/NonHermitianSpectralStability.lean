/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonHermitian20.ResolventBound.SpectralStability
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Consumers of the nonnormal spectral stability theorems

The examples use a nonunitary shear to diagonalize a matrix, a Jordan block with a
positive residual at the boundary of a closed perturbation ball, and a nonzero
perturbation controlled by a common resolvent bound at two distinct points.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix WithLp Qatlib.Papers.NonHermitian20.ResolventBound
open scoped Matrix.Norms.L2Operator Ring

/-- The two-dimensional complex matrices used in all three examples. -/
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

local notation "toOperator" => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

/-- The columns of the shear form a nonorthogonal basis, with the inverse given explicitly. -/
private def shear : Mat₂ˣ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_fin_two, one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_fin_two, one_apply]

/-- The two distinct eigenvalues of the matrix conjugated by the shear. -/
private def diagonalValues : Fin 2 → ℂ := ![1, 2]

/-- A nonzero perturbation shifts the first eigenvalue from one to four. -/
private def perturbation : Mat₂ := !![3, 0; 0, 0]

example : ∃ μ ∈ spectrum ℂ ((shear : Mat₂) * diagonal diagonalValues * (↑shear⁻¹ : Mat₂)),
    ‖(4 : ℂ) - μ‖ ≤ (‖(shear : Mat₂)‖ * ‖(↑shear⁻¹ : Mat₂)‖) * ‖perturbation‖ := by
  apply bauer_fike shear diagonalValues perturbation 4
  have hd : diagonal diagonalValues = (!![1, 0; 0, 2] : Mat₂) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonalValues, diagonal_apply]
  change (4 : ℂ) ∈ spectrum ℂ
    ((!![1, 1; 0, 1] : Mat₂) * diagonal diagonalValues * !![1, -1; 0, 1] + perturbation)
  rw [hd, mul_fin_two, mul_fin_two, spectrum.mem_iff, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_fin_two]
  norm_num [Algebra.algebraMap_eq_smul_one, perturbation, one_apply]

/-- The nilpotent Jordan block of size two. -/
private def jordan : Mat₂ := !![0, 1; 0, 0]

example : (1 : ℂ) ∉ spectrum ℂ jordan ∧
    ∃ E : Mat₂, ‖E‖ ≤ 1 ∧ (1 : ℂ) ∈ spectrum ℂ (jordan + E) := by
  constructor
  · rw [spectrum.notMem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    norm_num [jordan, one_apply]
  apply (closed_pseudospectrum_iff_unit_residual jordan 1 1).mpr
  let x : EuclideanSpace ℂ (Fin 2) := toLp 2 (Pi.single 0 1)
  have hnorm : ‖x‖ = 1 := by simp [x]
  refine ⟨x, hnorm, ?_⟩
  have hres : toOperator (algebraMap ℂ Mat₂ 1 - jordan) x = x := by
    dsimp only [x]
    rw [toEuclideanCLM_toLp]
    apply congrArg (toLp 2)
    ext i
    fin_cases i <;> norm_num [jordan, sub_mulVec, mulVec, dotProduct, Fin.sum_univ_two,
      Pi.single_apply]
  rw [hres, hnorm]

/-- The diagonal shift of the zero matrix at a nonzero spectral parameter. -/
private theorem scalar_shift_unit (z : ℂ) (hz : z ≠ 0) :
    IsUnit (algebraMap ℂ Mat₂ z) := (isUnit_iff_ne_zero.mpr hz).map _

/-- A scalar matrix has the spectral norm of its scalar. -/
private theorem norm_scalar_matrix (z : ℂ) : ‖algebraMap ℂ Mat₂ z‖ = ‖z‖ := by
  have h : algebraMap ℂ Mat₂ z = diagonal (fun _ : Fin 2 => z) := by
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, one_apply, hij]
  rw [h, l2_opNorm_diagonal, pi_norm_const]

example : ∀ z ∈ ({2, 4} : Set ℂ), z ∉ spectrum ℂ (1 : Mat₂) ∧
    ‖resolvent (1 : Mat₂) z - resolvent (0 : Mat₂) z‖ ≤ 1 / 2 := by
  have hΓ : ∀ z ∈ ({2, 4} : Set ℂ), z ∉ spectrum ℂ (0 : Mat₂) ∧
      ‖resolvent (0 : Mat₂) z‖ ≤ (1 / 2 : ℝ) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rcases (show z = 2 ∨ z = 4 from by simpa using hz) with rfl | rfl <;> norm_num
    have hu := scalar_shift_unit z hz0
    refine ⟨spectrum.notMem_iff.mpr (by simpa using hu), ?_⟩
    have hr : resolvent (0 : Mat₂) z = algebraMap ℂ Mat₂ z⁻¹ := by
      rw [resolvent, sub_zero, ← (isUnit_iff_ne_zero.mpr hz0).map_ringInverse (algebraMap ℂ Mat₂),
        Ring.inverse_eq_inv]
    rw [hr, norm_scalar_matrix, norm_inv]
    rcases (show z = 2 ∨ z = 4 from by simpa using hz) with rfl | rfl <;> norm_num
  have hnorm : ‖(1 : Mat₂)‖ = 1 := by simp
  have hsmall : (1 / 2 : ℝ) * ‖(1 : Mat₂)‖ < 1 := by rw [hnorm]; norm_num
  have hbound : (1 / 2 : ℝ) ^ 2 * ‖(1 : Mat₂)‖ / (1 - 1 / 2 * ‖(1 : Mat₂)‖) = 1 / 2 := by
    rw [hnorm]
    norm_num
  simpa only [zero_add, hbound] using resolvent_perturbation_uniform (0 : Mat₂) 1 {2, 4}
    (1 / 2) (by norm_num) hΓ hsmall

#print axioms bauer_fike
#print axioms closed_pseudospectrum_iff_unit_residual
#print axioms resolvent_perturbation_uniform
