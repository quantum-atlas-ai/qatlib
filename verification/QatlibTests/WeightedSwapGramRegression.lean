/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.WalkSimulation.SwapGram.WeightedEmbedding
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted swap compression on two labels

The complex example has a nonzero imaginary edge, a positive diagonal entry,
and unequal positive weights. Its absolute matrix satisfies the Perron equation
at scale four. At scale five the weighted bound is strict, so the lazy example
has a nonzero dummy coordinate. The nonnegative absolute matrix also tests
the real Perron factor used for a weighted adjacency matrix.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Concepts.WalkSearch.TwoLevelLower (SwapGate)
open Qatlib.Concepts.WalkSimulation.SwapGram

namespace QatlibTests.WeightedSwapGramRegression

/-- A Hermitian matrix whose forward edge has a nontrivial imaginary phase. -/
private def H : Matrix (Fin 2) (Fin 2) ℂ := !![3, 2 * Complex.I; -(2 * Complex.I), 0]

/-- A positive Perron vector for the absolute matrix. -/
private def d : Fin 2 → ℝ := ![2, 1]

/-- The off-diagonal entries of the test Hamiltonian are conjugate. -/
private theorem hHermitian : H.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change conj (H j i) = H i j
  fin_cases i <;> fin_cases j <;> simp [H]
  all_goals first | exact_mod_cast Complex.conj_ofReal 3 | exact_mod_cast Complex.conj_ofReal 2

/-- The diagonal entries of the test Hamiltonian are nonnegative. -/
private theorem hDiagonal (i : Fin 2) : 0 ≤ (H i i).re := by
  fin_cases i <;> norm_num [H]

/-- Both entries of the Perron vector are strictly positive. -/
private theorem hPositive (i : Fin 2) : 0 < d i := by
  fin_cases i <;> norm_num [d]

/-- The absolute row sums with weights are eight and four, respectively. -/
private theorem hPerron (i : Fin 2) : weightedRow H d i = 4 * d i := by
  fin_cases i <;>
    norm_num [weightedRow, Fin.sum_univ_two, H, d, norm_mul]

/-- Increasing the scale to five yields a strict weighted row bound. -/
private theorem hRow (i : Fin 2) : weightedRow H d i ≤ 5 * d i := by
  rw [hPerron]
  exact mul_le_mul_of_nonneg_right (by norm_num) (hPositive i).le

example : (embedding H d 4 1)ᴴ * embedding H d 4 1 = 1 :=
  embedding_isometry hPositive (by norm_num) (fun i => (hPerron i).le)
    (by norm_num) le_rfl

example : ((embedding H d 4 1)ᴴ * SwapGate * embedding H d 4 1 :
    Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
    Complex.I / 2 := by
  rw [embedding_swap_compression hHermitian hDiagonal hPositive (by norm_num) (by norm_num)]
  norm_num [H, Matrix.smul_apply, smul_eq_mul]
  ring

example : (embedding H d 5 (1 / 2))ᴴ * embedding H d 5 (1 / 2) = 1 :=
  embedding_isometry hPositive (by norm_num) hRow (by norm_num) (by norm_num)

example : ((embedding H d 5 (1 / 2))ᴴ * SwapGate * embedding H d 5 (1 / 2) :
    Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
    -Complex.I / 5 := by
  rw [embedding_swap_compression hHermitian hDiagonal hPositive (by norm_num) (by norm_num)]
  norm_num [H, Matrix.smul_apply, smul_eq_mul]
  ring

example : ‖embedding H d 5 (1 / 2) (some 0, none) 0‖ ^ 2 = (3 / 5 : ℝ) := by
  simp only [embedding, Matrix.of_apply, ite_true, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [sum_edgeMass, hPerron]
  norm_num [d, Real.sq_sqrt]
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]

example : ‖((1 / 10 : ℝ) : ℂ) • H‖ ≤ 1 := by
  have h := norm_scaled_hamiltonian_le_one hHermitian hDiagonal hPositive
    (by norm_num) hRow (η := 1 / 2) (by norm_num) (by norm_num)
  convert h using 2
  norm_num

/-- The nonnegative adjacency matrix has the same entry moduli as the complex example. -/
private def adjacency : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => (‖H i j‖ : ℂ)

example : edgeAmplitude adjacency d 4 1 1 0 = 1 := by
  rw [edgeAmplitude_of_nonneg_real (H := adjacency) 1 0 (norm_nonneg (H 1 0)) rfl]
  norm_num [H, d, norm_mul]

example (i : Fin 2) : ∑ j, ‖edgeAmplitude adjacency d 4 1 i j‖ ^ 2 = 1 := by
  apply sum_norm_edgeAmplitude_sq_of_perron hPositive (by norm_num) _ (by norm_num)
  intro k
  simpa only [adjacency, weightedRow, Matrix.of_apply, Complex.norm_of_nonneg (norm_nonneg _)]
    using hPerron k

#print axioms conj_edgeAmplitude_mul_swap
#print axioms sum_norm_edgeAmplitude_sq_of_perron
#print axioms embedding_isometry
#print axioms embedding_swap_compression
#print axioms norm_scaled_hamiltonian_le_one

end QatlibTests.WeightedSwapGramRegression
