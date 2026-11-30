/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LinProg23.MainResults.MatrixVectorEstimates
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consumer checks for the interior-point matrix estimates

A two-row, one-column matrix with entries three and four has a nontrivial
column-space projection. The examples use nonconstant vectors and different
exact and approximate weights.
-/

open Matrix WithLp
open Qatlib.Papers.LinProg23.MainResults
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- A full-column-rank matrix whose Gram matrix is the scalar twenty-five. -/
private def tall : Matrix (Fin 2) (Fin 1) ℝ := !![3; 4]

/-- The concrete Gram matrix is positive definite. -/
private theorem tall_gram_posDef : (tallᵀ * tall).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.conjTranspose, Matrix.mul_apply, tall, Fin.sum_univ_two]
  · intro x hx
    have hx₀ : x 0 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i
      exact h
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, tall, Fin.sum_univ_two]
    nlinarith [sq_pos_of_ne_zero hx₀]

example :
    localNorm (tallᵀ * tall)⁻¹
      (tallᵀ *ᵥ ![2, -1] - tallᵀ *ᵥ (diagonal ![3 / 2, 1 / 2] *ᵥ ![2, -1])) ≤
      (1 / 2) * ‖toLp 2 (![2, -1] : Fin 2 → ℝ)‖ := by
  apply diagonal_perturbation_inverse_gram_norm_le tall tall_gram_posDef
  · norm_num
  · intro i
    fin_cases i <;> norm_num

example : (∑ i, (tall * (tallᵀ * tall)⁻¹ * tallᵀ) i i) = 1 := by
  simpa using sum_leverage_scores_eq_card tall tall_gram_posDef

example (x : Fin 1 → ℝ) :
    (1 - 3 / 4) * (x ⬝ᵥ ((((2 : ℝ) • tall)ᵀ * ((2 : ℝ) • tall)) *ᵥ x)) ≤
      x ⬝ᵥ ((tallᵀ * diagonal (fun _ : Fin 2 ↦ (5 : ℝ)) * tall) *ᵥ x) ∧
    x ⬝ᵥ ((tallᵀ * diagonal (fun _ : Fin 2 ↦ (5 : ℝ)) * tall) *ᵥ x) ≤
      (1 + 3 / 4) * (x ⬝ᵥ ((((2 : ℝ) • tall)ᵀ * ((2 : ℝ) • tall)) *ᵥ x)) := by
  apply weighted_gram_spectral_sandwich tall (fun _ ↦ 5) (fun _ ↦ 4) ((2 : ℝ) • tall)
    (by norm_num) (by norm_num) (fun _ ↦ by norm_num) _ x
  intro z
  norm_num [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal, tall,
    Fin.sum_univ_two]
  constructor <;> nlinarith [sq_nonneg (z 0)]

example :
    (uniformRowCovariance (of fun i j ↦ (2 : ℝ) * (![2, -1] : Fin 2 → ℝ) i *
      tall i j)).trace ≤ 200 := by
  have hv : ∀ i, |(![2, -1] : Fin 2 → ℝ) i| ≤ 2 := by
    intro i
    fin_cases i <;> norm_num
  have hC : ∀ x : Fin 1 → ℝ, x ⬝ᵥ ((tallᵀ * tall) *ᵥ x) ≤ 25 * (x ⬝ᵥ x) := by
    intro x
    norm_num [dotProduct, Matrix.mulVec, Matrix.mul_apply, tall, Fin.sum_univ_two]
    ring_nf
    exact le_rfl
  have h := preconditioned_row_covariance_trace_le tall ![2, -1] (by norm_num) hv hC
  norm_num [Fintype.card_fin] at h
  exact h

example :
    localNorm (tallᵀ * tall)⁻¹ ((!![6] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ ![2]) ≤
      Real.sqrt 2 * ‖toLp 2 (![2] : Fin 1 → ℝ)‖ := by
  apply reconstruction_inverse_gram_norm_le (tallᵀ * tall) tall_gram_posDef
  · norm_num
  · intro x
    norm_num [dotProduct, Matrix.mulVec, Matrix.mul_apply, tall, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0)]
