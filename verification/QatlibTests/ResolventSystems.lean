/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ResolventQPE24.MainResults.ResolventSystems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Discretized resolvent consumers

The matrix has eigenvalues one and minus one. The circular and horizontal examples sample
four shifts, and the exact solve acts on a superposition with both eigenvector coefficients
nonzero.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.ResolventQPE24.MainResults.Prelude hiding resolvent
open Qatlib.Papers.ResolventQPE24.MainResults.ResolventSystems

local notation "resolvent" => Qatlib.Papers.ResolventQPE24.MainResults.Prelude.resolvent

namespace QatlibTests.ResolventSystems

/-- Two distinct eigenvalues shared by the real and unimodular examples. -/
private def eigenvalues (j : Fin 2) : ℂ := if j = 0 then 1 else -1

/-- The diagonal matrix with the two sample eigenvalues. -/
private def A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal eigenvalues

/-- Both sample eigenvalues lie on the unit circle. -/
private theorem eigenvalues_norm (i : Fin 2) : ‖eigenvalues i‖ = 1 := by
  fin_cases i <;> simp [eigenvalues]

/-- A unit margin from each diagonal entry guarantees invertibility and a norm bound of one. -/
private theorem diagonal_margin (μ : Fin 2 → ℂ) (z : ℂ) (h : ∀ i, 1 ≤ ‖z - μ i‖) :
    IsUnit ((z • 1 - Matrix.diagonal μ).det) ∧ ‖resolvent (Matrix.diagonal μ) z‖ ≤ 1 := by
  have heq : z • 1 - Matrix.diagonal μ = Matrix.diagonal (fun i => z - μ i) := by
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_sub]
  have hne (i : Fin 2) : z - μ i ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (h i))
  refine ⟨?_, ?_⟩
  · rw [heq, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hne i)
  · have hinv : (Matrix.diagonal (fun i => z - μ i))⁻¹ =
        Matrix.diagonal (fun i => (z - μ i)⁻¹) := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i => inv_mul_cancel₀ (hne i))
    rw [Qatlib.Papers.ResolventQPE24.MainResults.Prelude.resolvent, heq, hinv,
      Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (h i)

/-- The radius-two circle stays at least one unit from both eigenvalues. -/
private theorem circular_gap (θ : ℝ) (i : Fin 2) :
    1 ≤ ‖((1 + (1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) - eigenvalues i‖ := by
  have hz : ‖(1 + (1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)‖ = 2 := by
    norm_num [norm_mul, Complex.norm_exp, Complex.mul_re]
  linarith [eigenvalues_norm i,
    norm_sub_norm_le ((1 + (1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) (eigenvalues i)]

example :
    IsUnit (unimodularSystem (a := 2) A 1).det ∧
      ‖(unimodularSystem (a := 2) A 1)⁻¹‖ ≤ 1 := by
  have h θ := diagonal_margin eigenvalues _ (circular_gap θ)
  obtain ⟨hu, hnorm⟩ := unimodularSystem_inverse_norm A 1 zero_lt_one
    (fun θ => (h θ).1) ⟨1, by rintro _ ⟨θ, rfl⟩; exact (h θ).2⟩ 2
  refine ⟨hu, hnorm.trans ?_⟩
  rw [kreissCircle, one_mul, div_one]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact (h θ).2)

/-- The rotated line has real part one, while the rotated eigenvalues have real part zero. -/
private theorem strip_gap (y : ℝ) (i : Fin 2) :
    1 ≤ ‖(1 + Complex.I * y) - (-Complex.I) * eigenvalues i‖ := by
  have hre : ((1 + Complex.I * y) - (-Complex.I) * eigenvalues i).re = 1 := by
    fin_cases i <;> simp [eigenvalues, Complex.mul_re]
  have hnorm := Complex.abs_re_le_norm ((1 + Complex.I * y) - (-Complex.I) * eigenvalues i)
  rwa [hre, abs_one] at hnorm

example :
    IsUnit (realSystem (a := 2) A 1 2).det ∧
      ‖(realSystem (a := 2) A 1 2)⁻¹‖ ≤ 1 := by
  have hA : (-Complex.I) • A = Matrix.diagonal (fun j => (-Complex.I) * eigenvalues j) :=
    (Matrix.diagonal_smul _ _).symm
  have h y : IsUnit (((1 + Complex.I * (y : ℝ)) • 1 - (-Complex.I) • A).det) ∧
      ‖resolvent ((-Complex.I) • A) (1 + Complex.I * (y : ℝ))‖ ≤ 1 := by
    rw [hA]
    exact diagonal_margin _ _ (strip_gap y)
  obtain ⟨hu, hnorm⟩ := realSystem_inverse_norm A 1 zero_lt_one
    (fun y => (h y).1) ⟨1, by rintro _ ⟨y, rfl⟩; exact (h y).2⟩ 2 2
  refine ⟨hu, hnorm.trans ?_⟩
  rw [kreissStrip, one_mul, div_one]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact (h y).2)

/-- Two distinct real shifts for the exact solve. -/
private def shifts (j : Fin (2 ^ 1)) : ℂ := if j = 0 then 2 else 3

/-- Each shift is at least one unit away from either eigenvalue. -/
private theorem shifts_invertible (j : Fin (2 ^ 1)) : IsUnit ((shifts j • 1 - A).det) := by
  apply (diagonal_margin eigenvalues (shifts j) ?_).1
  intro i
  have hz : 2 ≤ ‖shifts j‖ := by fin_cases j <;> norm_num [shifts]
  linarith [eigenvalues_norm i, norm_sub_norm_le (shifts j) (eigenvalues i)]

example : (systemMatrix A shifts)⁻¹ =
    Matrix.blockDiagonal' (fun j => resolvent A (shifts j)) :=
  (systemMatrix_inverse_blocks A shifts shifts_invertible).2

example :
    ((systemMatrix A shifts)⁻¹ *ᵥ (fun _ => (1 : ℂ))) ⟨0, 1⟩ = (1 : ℂ) / 3 := by
  have h := systemMatrix_inverse_mulVec_eigenvector_sum A shifts shifts_invertible
    eigenvalues (fun l i => if i = l then 1 else 0) (fun _ => 1) (fun _ => 1) (by
      intro l
      ext i
      by_cases hil : i = l <;> simp [A, Matrix.mulVec_diagonal, hil, smul_eq_mul])
  have hentry := congrFun h (⟨0, 1⟩ : Σ _ : Fin (2 ^ 1), Fin 2)
  have hinput : (fun p : Σ _ : Fin (2 ^ 1), Fin 2 =>
      (1 : ℂ) * ∑ l : Fin 2, 1 * (if p.2 = l then 1 else 0)) = fun _ => 1 := by
    funext p
    simp only [one_mul]
    exact Fintype.sum_ite_eq p.2 (fun _ => (1 : ℂ))
  rw [hinput] at hentry
  simpa [Fin.sum_univ_two, shifts, eigenvalues, div_eq_mul_inv,
    show (2 : ℂ) - -1 = 3 by norm_num] using hentry

#print axioms systemMatrix_inverse_blocks
#print axioms unimodularSystem_inverse_norm
#print axioms realSystem_inverse_norm
#print axioms systemMatrix_inverse_mulVec_eigenvector_sum

end QatlibTests.ResolventSystems
