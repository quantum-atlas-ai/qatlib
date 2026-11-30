/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.BoolEquation17.MainResults.BooleanExclusion
import Qatlib.Papers.BoolEquation17.MainResults.LeastSquaresPadding
import Qatlib.Papers.BoolEquation17.MainResults.MacaulayCoefficients
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Modified Macaulay and Boolean exclusion consumer tests

These checks exercise the public APIs on a padded linear equation, a quadratic with
two distinct roots, and a Boolean equation with two solutions.
-/

noncomputable section

namespace QatlibTests.BoolEquationCoefficientRegression

open Qatlib.Papers.BoolEquation17.MainResults
open Matrix MvPolynomial
open scoped BigOperators

private def scalarMatrix : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 2

example :
    (LeastSquaresPadding.appendZeroRows (k := Fin 1) scalarMatrix).conjTranspose *
        LeastSquaresPadding.appendZeroRows scalarMatrix =
      scalarMatrix.conjTranspose * scalarMatrix :=
  LeastSquaresPadding.gram_append_zero_rows scalarMatrix

example :
    LeastSquaresPadding.IsMinNormLeastSquares
      (LeastSquaresPadding.appendZeroRows (k := Fin 1) scalarMatrix)
      (Sum.elim (fun _ => 2) (fun _ => 1)) (fun _ => 1) := by
  apply (LeastSquaresPadding.min_norm_least_squares_append_zero_rows_iff
    scalarMatrix (fun _ => 2) (fun _ : Fin 1 => 1) (fun _ => 1)).2
  have residual_zero : scalarMatrix.mulVec (fun _ => 1) - (fun _ => 2) = 0 := by
    funext i
    simp [scalarMatrix, Matrix.mulVec, dotProduct]
  constructor
  · intro y
    dsimp only
    rw [residual_zero]
    simp
  · intro y hy
    specialize hy (fun _ => 1)
    dsimp only at hy
    rw [residual_zero] at hy
    have hz : scalarMatrix.mulVec y - (fun _ => 2) = 0 := by
      have hn : ‖(WithLp.toLp 2 (scalarMatrix.mulVec y - (fun _ => 2)) :
          EuclideanSpace ℂ (Fin 1))‖ = 0 :=
        le_antisymm (by simpa using hy) (norm_nonneg _)
      exact (WithLp.toLp_eq_zero (p := 2)).mp (norm_eq_zero.mp hn)
    have heq (i : Fin 1) : 2 * y i - 2 = 0 := by
      have h := congrFun hz i
      simpa [scalarMatrix, Matrix.mulVec, dotProduct, Subsingleton.elim (0 : Fin 1) i] using h
    have hy' : y = fun _ => 1 := by
      funext i
      linear_combination (1 / 2 : ℂ) * heq i
    rw [hy']

open MacaulayCoefficients

private noncomputable def quadratic : Fin 1 → MvPolynomial (Fin 1) ℂ :=
  fun _ => (X 0 - 1) * (X 0 - C 2)

private noncomputable def roots (j : Fin 2) : Fin 1 → ℂ :=
  fun _ => if j = 0 then 1 else 2

example :
    (coefficientMatrix quadratic 2 : Matrix (Fin 1 × ExponentBox 1 2) (Column 1 4) ℂ) =
      ∑ i, ∑ a ∈ (quadratic i).support, (quadratic i).coeff a • monomialPart quadratic 2 i a :=
  (coefficient_matrix_decomposition quadratic 2).1

open Classical in
example (v : Column 1 4) :
    ((Finset.univ : Finset (Fin 1 × ExponentBox 1 2)).filter
      fun u => coefficientMatrix quadratic 2 u v ≠ 0).card ≤ (quadratic 0).support.card := by
  simpa using (coefficient_matrix_sparse quadratic 2).2 v

example :
    (coefficientMatrix quadratic 2 : Matrix (Fin 1 × ExponentBox 1 2) (Column 1 4) ℂ).mulVec
        (fun v => ∑ j : Fin 2, (1 / 2 : ℂ) *
          (exponent v.1).prod (fun i e => roots j i ^ e)) = rightHandSide quadratic 2 := by
  apply affine_evaluations_solve quadratic 2 (by decide)
  · intro j i
    fin_cases j <;> norm_num [quadratic, roots]
  · norm_num [Fin.sum_univ_two]

open BooleanExclusion

private def booleanPolynomial : MvPolynomial (Fin 2) ℂ := X 1

private def removed : Fin 2 → ℂ := fun _ => 0

private def remaining (i : Fin 2) : ℂ := if i = 0 then 1 else 0

example : ∃ y : Fin 2 → ℂ, remaining ∈ booleanZeros {booleanPolynomial} ∧
    (∀ i, eval (Sum.elim remaining y) (X (Sum.inr i) + X (Sum.inl i) - 1) = 0) ∧
    eval (Sum.elim remaining y) (matchingLiteralProduct removed) = 0 := by
  have ha : removed ∈ booleanZeros {booleanPolynomial} := by
    constructor
    · intro f hf
      have : f = booleanPolynomial := hf
      subst f
      simp [booleanPolynomial, removed]
    · intro i
      simp [booleanEquation, removed]
  have h := project_boolean_zeros_excluding {booleanPolynomial} removed ha
  change remaining ∈ {x | ∃ y : Fin 2 → ℂ, x ∈ booleanZeros {booleanPolynomial} ∧
    (∀ i, eval (Sum.elim x y) (X (Sum.inr i) + X (Sum.inl i) - 1) = 0) ∧
    eval (Sum.elim x y) (matchingLiteralProduct removed) = 0}
  rw [h]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f hf
    have : f = booleanPolynomial := hf
    subst f
    simp [booleanPolynomial, remaining]
  · intro i
    simp only [booleanEquation, map_sub, map_pow, eval_X, remaining]
    split_ifs <;> norm_num
  · change remaining ≠ removed
    intro hEq
    have hval := congrFun hEq 0
    simp [remaining, removed] at hval

end QatlibTests.BoolEquationCoefficientRegression
