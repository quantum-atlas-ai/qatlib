/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Qatlib.Papers.QEigenProc24.MainResults.DiagonalizableEvolution
import Qatlib.Papers.QEigenProc24.MainResults.ShiftCompression
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Consumers of cyclic compression and diagonalizable evolution

The tests exercise a nonzero shift and a rejected overflow, a nonorthogonal
eigenbasis with distinct eigenvalues, and a first-order phase approximation
at nonzero time on a Euclidean input of unit norm.
-/

set_option warningAsError true
set_option autoImplicit false

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QEigenProc24.MainResults.DiagonalizableEvolution
open Qatlib.Papers.QEigenProc24.MainResults.ShiftCompression

local notation "Op₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- A shear eigenbasis that produces a nonnormal matrix for distinct eigenvalues. -/
private def shear : (Op₂)ˣ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Distinct real eigenvalues, one of which acquires a nonzero phase. -/
private noncomputable def eigenvalues (i : Fin 2) : ℝ := if i = 0 then 0 else 1 / 4

example : comparatorCorner 2 (2 : Fin 4) 2 = 0 := by
  rw [comparator_corner_eq_projection, Matrix.diagonal_apply_eq,
    ite_eq_right (show ¬ (2 : Fin 4).val < 2 by decide)]

example : (comparatorCorner 2 * cyclicTranslation 2 1 * comparatorCorner 2)
    (1 : Fin 4) 0 = 1 := by
  rw [lower_shift_power_eq_cyclic_compression 2 1 (by decide),
    dite_eq_left (show (1 : Fin 4).val < 2 by decide),
    dite_eq_left (show (0 : Fin 4).val < 2 by decide)]
  simp [lowerShift]

example : (comparatorCorner 2 * cyclicTranslation 2 1 * comparatorCorner 2)
    (2 : Fin 4) 1 = 0 := by
  rw [lower_shift_power_eq_cyclic_compression 2 1 (by decide),
    dite_eq_right (show ¬ (2 : Fin 4).val < 2 by decide)]

example :
    ‖aeval ((shear : Op₂) * diagonal (fun i ↦ (eigenvalues i : ℂ)) *
      (↑shear⁻¹ : Op₂)) (X : ℂ[X]) - (shear : Op₂) *
        diagonal (fun _ ↦ (0 : ℂ)) * (↑shear⁻¹ : Op₂)‖ ≤
        (‖(shear : Op₂)‖ * ‖(↑shear⁻¹ : Op₂)‖) * (1 / 4) := by
  apply polynomial_spectral_error _ _ _ _ (by norm_num)
  intro i
  fin_cases i <;> norm_num [eigenvalues, Complex.norm_real, Real.norm_eq_abs]

example :
    ‖NormedSpace.exp ((1 : ℂ) • ((shear : Op₂) *
      diagonal (fun i ↦ (eigenvalues i : ℂ)) * (↑shear⁻¹ : Op₂)))‖ ≤
      (‖(shear : Op₂)‖ * ‖(↑shear⁻¹ : Op₂)‖) *
        ‖fun i ↦ Complex.exp ((1 : ℂ) * (eigenvalues i : ℂ))‖ :=
  (diagonalizable_exponential_norm shear (fun i ↦ (eigenvalues i : ℂ)) 1).2

example :
    let A : Op₂ := diagonal (fun i ↦ (eigenvalues i : ℂ))
    let p : ℂ[X] := 1 + C (-Complex.I) * X
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single (1 : Fin 2) (1 : ℂ))
    ‖WithLp.toLp 2 ((aeval A p - NormedSpace.exp (-Complex.I • A)) *ᵥ WithLp.ofLp x)‖ ≤
      (1 / 16 : ℝ) := by
  dsimp only
  let p : ℂ[X] := 1 + C (-Complex.I) * X
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single (1 : Fin 2) (1 : ℂ))
  have hx : ‖x‖ = 1 := by simp [x]
  have hscalar (i : Fin 2) :
      ‖p.eval (eigenvalues i : ℂ) -
          Complex.exp ((-(1 : ℂ) * Complex.I) * (eigenvalues i : ℂ))‖ ≤ (1 / 16 : ℝ) := by
    let w : ℂ := -Complex.I * (eigenvalues i : ℂ)
    have heig : ‖(eigenvalues i : ℂ)‖ ≤ 1 / 4 := by
      fin_cases i <;> norm_num [eigenvalues, Complex.norm_real, Real.norm_eq_abs]
    have hw : ‖w‖ ≤ 1 / 4 := by simpa [w, norm_mul] using heig
    have hb := Complex.norm_exp_sub_one_sub_id_le (x := w) (by linarith)
    have hsq : ‖w‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg w]
    simp only [p, eval_add, eval_one, eval_mul, eval_C, eval_X, neg_one_mul]
    change ‖1 + w - Complex.exp w‖ ≤ _
    rw [show 1 + w - Complex.exp w = -(Complex.exp w - 1 - w) by ring, norm_neg]
    exact hb.trans hsq
  have h := evolution_polynomial_spectral_error (1 : (Op₂)ˣ) eigenvalues 1 p
    (ε := 1 / 16) (by norm_num) hscalar
  have hmatrix : ‖aeval (diagonal (fun i ↦ (eigenvalues i : ℂ))) p -
      NormedSpace.exp (-Complex.I • diagonal (fun i ↦ (eigenvalues i : ℂ)))‖ ≤ (1 / 16 : ℝ) := by
    simpa using h
  exact (Matrix.l2_opNorm_mulVec _ x).trans (by rwa [hx, mul_one])

#print axioms comparator_corner_eq_projection
#print axioms lower_shift_power_eq_cyclic_compression
#print axioms polynomial_spectral_error
#print axioms diagonalizable_exponential_norm
#print axioms evolution_polynomial_spectral_error
