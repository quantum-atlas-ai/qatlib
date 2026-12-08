/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BayesianShad20.FinitePosterior
public import Qatlib.Papers.BayesianShad20.ShadowKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A finite Born posterior for one qubit

A prior assigning equal probability to the two computational states is
updated upon observing the computational outcome zero.
-/

namespace QatlibTests.BayesianPosteriorQubit

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.BayesianShad20.FinitePosterior
open Qatlib.Papers.BayesianShad20.ShadowKernel
open scoped ComplexOrder BigOperators

/-- The computational basis density for the indicated qubit label. -/
noncomputable def basisDensity (label : Fin 2) : DensityOperator 2 :=
  ⟨Matrix.diagonal (fun i => if i = label then (1 : ℂ) else 0), by
    constructor
    · apply Matrix.PosSemidef.diagonal
      intro i
      by_cases equal : i = label <;> simp [equal]
    · simp [Matrix.trace_diagonal]⟩

/-- A one-shot measurement recording computational zero. -/
noncomputable def zeroRecord : Fin 1 → Operator 2 :=
  fun _ => (basisDensity 0).1

/-- The observed record gives all posterior mass to the matching prior point. -/
theorem posterior_zero :
    posteriorWeight (fun _ : Fin 2 => (1/2 : ℝ)) basisDensity zeroRecord 0 = 1 := by
  norm_num [posteriorWeight, jointMass, likelihood, zeroRecord, born, basisDensity,
    Matrix.diagonal_mul_diagonal, Fin.prod_univ_one, Fin.sum_univ_two]

/-- The same record makes the orthogonal prior point impossible. -/
theorem posterior_one :
    posteriorWeight (fun _ : Fin 2 => (1/2 : ℝ)) basisDensity zeroRecord 1 = 0 := by
  norm_num [posteriorWeight, jointMass, likelihood, zeroRecord, born, basisDensity,
    Matrix.diagonal_mul_diagonal, Fin.prod_univ_one, Fin.sum_univ_two]

/-- A single detected computational zero vector. -/
def zeroVectorRecord : Fin 1 → Fin 2 → ℂ :=
  fun _ i => if i = 0 then 1 else 0

/-- The orthogonal computational qubit lies in the negative shadow eigenspace. -/
theorem one_shot_negative :
    estimatedDensity zeroVectorRecord *ᵥ (fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0) =
      -(fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0) := by
  apply kernel_minus_one
  funext shot
  norm_num [analysisMatrix, zeroVectorRecord, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end QatlibTests.BayesianPosteriorQubit
