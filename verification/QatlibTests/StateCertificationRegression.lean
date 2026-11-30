/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.StateCertify25.MainResults.BlockSeparation
import Qatlib.Papers.StateCertify25.MainResults.FiniteMixtureChiSquare
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Finite mixture and block separation consumer checks

The two-state ensemble uses distinct full-rank qubit states. The block
examples use unequal positive masses and a nonzero off-diagonal entry.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.StateCertify25
open scoped ComplexOrder Matrix.Norms.Frobenius

namespace QatlibTests.StateCertification

/-- The maximally mixed qubit reference. -/
private noncomputable def reference : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ => (1 / 2 : ℂ)

/-- The equally weighted alternatives have opposite diagonal biases. -/
private noncomputable def alternative (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j => if i = j then (3 / 4 : ℂ) else 1 / 4

/-- The test reference has nonzero determinant. -/
private theorem reference_invertible : IsUnit reference.det := by
  rw [isUnit_iff_ne_zero]
  norm_num [reference, Matrix.det_diagonal, Fin.prod_univ_two]

/-- The test reference has trace one. -/
private theorem reference_trace : reference.trace = 1 := by
  norm_num [reference, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- Both alternatives have trace one. -/
private theorem alternative_trace (i : Fin 2) : (alternative i).trace = 1 := by
  fin_cases i <;> norm_num [alternative, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- The reference inverse has both diagonal entries equal to two. -/
private theorem reference_inverse :
    reference⁻¹ = Matrix.diagonal (fun _ => (2 : ℂ)) := by
  apply Matrix.inv_eq_left_inv
  rw [reference, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  norm_num [Pi.mul_apply]

/-- Same-label and opposite-label overlaps are distinct and positive. -/
private theorem overlap (i j : Fin 2) :
    (reference⁻¹ * alternative i * alternative j).trace =
      if i = j then (5 / 4 : ℂ) else 3 / 4 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [reference_inverse, alternative, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, Pi.mul_apply]

example : chiSquare (copyMixture (fun _ => (1 / 2 : ℝ)) alternative 2)
    (copyMatrix reference 2) = 1 / 16 := by
  rw [chiSquare_copyMixture_eq_pair_moment]
  simp only [overlap, Fin.sum_univ_two]
  norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, pow_two]

example : (reference⁻¹ * alternative 0 * alternative 1).trace =
    1 + (reference⁻¹ * (alternative 0 - reference) *
      (alternative 1 - reference)).trace :=
  pair_overlap_eq_one_add_perturbation _ _ _ reference_invertible reference_trace
    (alternative_trace 0) (alternative_trace 1)

example : chiSquare (copyMixture (fun _ => (1 / 2 : ℝ)) alternative 2)
    (copyMatrix reference 2) ≤
      (∑ i : Fin 2, ∑ j : Fin 2, (1 / 2 : ℝ) * (1 / 2 : ℝ) *
        Real.exp (2 * (reference⁻¹ * (alternative i - reference) *
          (alternative j - reference)).trace.re)) - 1 := by
  apply chiSquare_copyMixture_le_exp _ _ _ _ (by intro i; norm_num)
    reference_invertible reference_trace alternative_trace
  · intro i j
    rw [overlap]
    split <;> norm_num [Complex.div_im]
  · intro i j
    rw [overlap]
    split <;> norm_num [Complex.div_re]

/-- A compressed block with trace three quarters and unequal diagonal entries. -/
private noncomputable def compressed : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (1 / 2 : ℂ) else 1 / 4

example : (compressed - reference).traceNorm ≤
    |compressed.trace.re - reference.trace.re| +
      reference.trace.re * Real.sqrt (Fintype.card (Fin 2)) *
        ‖traceNormalize compressed - traceNormalize reference‖ := by
  apply diagonal_block_traceNorm_le_normalized_frobenius
  · rw [compressed, Matrix.posSemidef_diagonal_iff]
    intro i
    split <;> norm_num [Complex.le_def, Complex.div_re, Complex.div_im]
  · norm_num [compressed, Matrix.trace_diagonal, Fin.sum_univ_two, Complex.add_re, Complex.div_re]
  · rw [reference_trace]
    norm_num

/-- A compressed matrix with two nonzero cross entries. -/
private noncomputable def correlated : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), 1 / 8; 1 / 8, 1 / 4]

/-- Each coordinate belongs to its own part. -/
private def part (i : Fin 2) : Bool := decide (i = 0)

example : (crossBlocks part correlated) 0 1 = (1 / 8 : ℂ) := by
  norm_num [crossBlocks, part, correlated]

example : (crossBlocks part correlated).traceNorm ≤ correlated.trace.re *
    Real.sqrt (↑(2 * min (Finset.univ.filter fun i => part i = true).card
      (Finset.univ.filter fun i => part i = false).card) : ℝ) *
      ‖traceNormalize correlated - traceNormalize reference‖ := by
  apply cross_block_traceNorm_le_normalized_frobenius
  · norm_num [correlated, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      Complex.add_re, Complex.div_re]
  · ext i j
    by_cases h : i = j
    · subst j
      simp [crossBlocks]
    · simp [crossBlocks, reference, Matrix.diagonal_apply_ne _ h]

#print axioms chiSquare_copyMixture_eq_pair_moment
#print axioms pair_overlap_eq_one_add_perturbation
#print axioms chiSquare_copyMixture_le_exp
#print axioms diagonal_block_traceNorm_le_normalized_frobenius
#print axioms cross_block_traceNorm_le_normalized_frobenius

end QatlibTests.StateCertification
