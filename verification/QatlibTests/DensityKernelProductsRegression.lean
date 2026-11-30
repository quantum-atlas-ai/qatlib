/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.DensityKernels.MatrixProducts.DephasedEvolution
import Qatlib.Concepts.DensityKernels.MatrixProducts.KernelEvolution
import Qatlib.Papers.BayesDeepNet18.MainResults.SourceOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Ordinary-module consumers for density kernel products

A two-level mixed density with unequal populations and a nonzero coherence
gives distinct, noncommuting product terms. The tests use signed coefficients,
positive simulation time and segment count, and distinct Euclidean basis inputs.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.DensityKernelProductsRegression

open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.DensityKernels.MatrixProducts
open Qatlib.Concepts.FreshCopyExec.QpeConsumers (freshCopyReferenceRun)
open Qatlib.Papers.BayesDeepNet18.MainResults (hadamardProduct diagOuterProduct)
open scoped ComplexOrder Matrix.Norms.L2Operator

private def v : Fin 2 → ℂ := ![1, 1]
private def w : Fin 2 → ℂ := ![0, 1]

private def ρ : Operator 2 :=
  !![1 / 3, 1 / 3; 1 / 3, 2 / 3]

/-- The mixed witness is a positive sum of two Gram matrices with total trace one. -/
private theorem rho_density : IsDensityOperator ρ := by
  have hGram : ρ = (1 / 3 : ℂ) •
      (Matrix.vecMulVec v (star v) + Matrix.vecMulVec w (star w)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    fin_cases i <;> fin_cases j <;> norm_num [ρ, v, w, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hGram]
    apply ((Matrix.posSemidef_vecMulVec_self_star v).add
      (Matrix.posSemidef_vecMulVec_self_star w)).smul
    norm_num [Complex.nonneg_iff, Complex.div_re, Complex.div_im, Complex.normSq]
  · norm_num [ρ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- The witness has a nonzero off-diagonal entry. -/
private theorem rho_off_diagonal : ρ 0 1 = 1 / 3 := by
  rfl

example : schurPower ρ 1 0 1 = 1 / 9 := by
  rw [schur_power_apply, rho_off_diagonal]
  norm_num

example : diagonalGram ρ 0 1 = 2 / 9 := by
  rw [diagonal_gram_apply rho_density.1]
  norm_num [ρ]

example : schurPower ρ 1 = hadamardProduct ρ ρ := by
  ext i j
  rw [schur_power_apply, show (1 : ℕ) + 1 = 2 by decide, pow_two]
  rfl

example : diagonalGram ρ = diagOuterProduct ρ ρ := by
  ext i j
  rw [diagonal_gram_apply rho_density.1]
  exact mul_comm _ _

example : schurPower ρ 1 * diagonalGram ρ ≠ diagonalGram ρ * schurPower ρ 1 := by
  intro h
  have hentry := congrArg (fun A : Operator 2 => A 0 1) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, schur_power_apply,
    diagonal_gram_apply rho_density.1] at hentry
  norm_num [ρ] at hentry

private def products : Fin 2 → DensityProduct := ![.schur 1, .diagonal]
private def coefficients : Fin 2 → ℝ := ![1 / 2, -1 / 2]

example : (densityGenerator ρ products coefficients).traceNorm ≤ 1 := by
  apply (density_generator_trace_norm_le rho_density products coefficients).trans
  norm_num [coefficients, Fin.sum_univ_two]

example :
    ‖densityLieFormula ρ products coefficients 1 4 -
      HamiltonianEvolution (densityGenerator ρ products coefficients) 1‖ ≤ 1 / 4 := by
  convert density_lie_formula_error rho_density products coefficients 1 (r := 4)
    (by decide) using 1
  norm_num [coefficients, Fin.sum_univ_two]

example :
    let X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
    let U := TensorGate (densityLieFormula ρ products coefficients 1 4) (1 : Operator 2)
    let V := TensorGate (HamiltonianEvolution (densityGenerator ρ products coefficients) 1)
      (1 : Operator 2)
    (U * X * Uᴴ - V * X * Vᴴ).traceNorm ≤ (1 / 2) * X.traceNorm := by
  dsimp only
  convert density_lie_reference_error rho_density products coefficients 1 (r := 4)
    (by decide) 2 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    using 1
  norm_num [coefficients, Fin.sum_univ_two]

example :
    let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    ‖kernelAmplitude (densityLieFormula ρ products coefficients 1 4) x y -
      kernelAmplitude (HamiltonianEvolution (densityGenerator ρ products coefficients) 1) x y‖ ≤
      1 / 4 := by
  dsimp only
  have hmass : (∑ i, |coefficients i|) ≤ 1 := by norm_num [coefficients, Fin.sum_univ_two]
  have h := kernel_inference_of_lie_certificate rho_density products coefficients hmass 1
    (r := 4) (by decide) (densityLieFormula ρ products coefficients 1 4) 0 (by simp)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    (by simp) (by simp)
  norm_num at h
  exact h

example : basisDephase ρ 0 0 = 1 / 3 ∧ basisDephase ρ 1 1 = 2 / 3 ∧ basisDephase ρ 0 1 = 0 := by
  norm_num [basisDephase, ρ, Matrix.diag, Matrix.diagonal_apply]

example : HamiltonianEvolution (basisDephase ρ) 1 1 1 = Complex.exp (-Complex.I * (2 / 3)) := by
  rw [basis_dephase_evolution_eq_diagonal, Matrix.diagonal_apply_eq]
  norm_num [ρ]

example :
    let X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
    let U := TensorGate (HamiltonianEvolution (basisDephase ρ) 1) (1 : Operator 2)
    (freshCopyReferenceRun (basisDephase ρ) (List.replicate 8 (1 / 8)) 2 X -
      U * X * Uᴴ).traceNorm ≤ X.traceNorm := by
  simpa using basis_dephase_fresh_copy_error rho_density 1 8 (by decide) 2
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) Matrix.PosSemidef.one

end QatlibTests.DensityKernelProductsRegression
