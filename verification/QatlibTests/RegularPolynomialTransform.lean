/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.PolynomialCalc.RegularQet.PowerCompression
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Regular polynomial transformation regression

A cyclic unitary on four coordinates gives a two-regular compression of a nonnormal
nilpotent on two coordinates. A separate one-query example checks the finite-degree
error constant at positive error.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.RegularPolynomialTransform

open Matrix Polynomial
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PolynomialCalc.RegularQet.SignalFactorization
open Qatlib.Concepts.PolynomialCalc.RegularQet.PowerCompression
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The unitary permutation shifts the four basis states around a cycle. -/
private def shift : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]

/-- The signal coordinates are the first two positions of the cycle. -/
private def frame : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 0; 0, 1; 0, 0; 0, 0]

/-- The compressed forward step is a nonnormal nilpotent. -/
private def nilpotent : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- The cycle closes only after the number of steps in this exact regularity test. -/
private theorem shift_power_regular : IsPowerRegular frame shift nilpotent 2 0 := by
  intro k hk
  suffices compress frame (shift ^ k) frame = nilpotent ^ k by simp [this]
  interval_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [compress, frame, shift, nilpotent, pow_succ, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply]

/-- The nilpotent step is genuinely nonnormal. -/
private theorem nilpotent_nonnormal : nilpotent * nilpotentᴴ ≠ nilpotentᴴ * nilpotent := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [nilpotent, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- A quadratic with two nonzero complex coefficients and circle bound one. -/
private def signal : Polynomial ℂ := C (1 / 2) * X + C (Complex.I / 2) * X ^ 2

/-- The quadratic has degree at most two. -/
private theorem signal_degree : signal.natDegree ≤ 2 := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans (by simp)

/-- The two summands each have modulus one half on the unit circle. -/
private theorem signal_bounded (z : ℂ) (hz : ‖z‖ = 1) : ‖signal.eval z‖ ≤ 1 := by
  simp only [signal, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  refine (norm_add_le _ _).trans ?_
  simp [norm_pow, hz, Complex.norm_I]
  norm_num

/-- The unitary circuit exists on the actual product register and encodes a nonzero
matrix polynomial exactly. -/
theorem exact_nonnormal_transform :
    ∃ w : Word 2, realize w shift * (realize w shift)ᴴ = 1 ∧
      compress (wordFrame frame) (realize w shift) (wordFrame frame) = aeval nilpotent signal ∧
      aeval nilpotent signal ≠ 0 ∧ nilpotent * nilpotentᴴ ≠ nilpotentᴴ * nilpotent := by
  have hs : shift * shiftᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [shift, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have hf : frameᴴ * frame = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [frame, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  obtain ⟨w, hw, _, herr⟩ :=
    exists_regular_transform frame shift nilpotent signal 2 0 signal_degree signal_bounded
      hf hs le_rfl shift_power_regular
  rw [mul_zero] at herr
  refine ⟨w, hw, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm herr (norm_nonneg _))),
    ?_, nilpotent_nonnormal⟩
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  norm_num [signal, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply, nilpotent, pow_succ] at h10

/-- The degree-one constant is one, as required even for an identity query with a
positively perturbed scalar target. -/
theorem one_query_error_constant : errorFactor 1 = 1 := by
  norm_num [errorFactor, Finset.sum_range_succ]

/-- A positive regularity error can be attained at degree one, even with a contractive
target on two coordinates. In this example the smaller factor `√(1/3)` fails. -/
theorem one_query_error_attained :
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1
    ‖A‖ ≤ 1 ∧ IsPowerRegular 1 U A 1 (1 / 2) ∧
      Real.sqrt (1 / 3) * (1 / 2) <
        ‖compress 1 (aeval U (X : Polynomial ℂ)) 1 - aeval A (X : Polynomial ℂ)‖ := by
  dsimp only
  have hnorm : ‖((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))‖ = (1 / 2 : ℝ) := by
    norm_num [norm_smul, norm_div, Complex.norm_ofNat]
  have herr : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / 2 : ℂ) • 1‖ = (1 / 2 : ℝ) := by
    calc
      _ = ‖((1 : ℂ) - 1 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
        rw [sub_smul, one_smul]
      _ = 1 / 2 := by
        rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
        exact hnorm
  refine ⟨by rw [hnorm]; norm_num, ?_, ?_⟩
  · intro k hk
    interval_cases k
    · simp [compress]
    · simpa [compress] using herr.le
  · simp only [aeval_X, compress, conjTranspose_one, mul_one, herr]
    have h : Real.sqrt (1 / 3) < 1 := (Real.sqrt_lt' zero_lt_one).2 (by norm_num)
    simpa only [one_mul] using mul_lt_mul_of_pos_right h (show 0 < (1 / 2 : ℝ) by norm_num)

#print axioms exists_signal_word
#print axioms Rotation.det_matrix
#print axioms sum_sq_norm_coeff_le_one
#print axioms realize_unitary
#print axioms errorFactor_eq
#print axioms exists_regular_transform
#print axioms exact_nonnormal_transform
#print axioms one_query_error_attained

end

end QatlibTests.RegularPolynomialTransform
