/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.RiemCircuit26.NewtonSolve.SpectralRegularization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Matrix
open Qatlib.Papers.RiemCircuit26

private noncomputable def negativeScalar : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal (fun _ => -2)

private theorem negativeScalar_hermitian : negativeScalar.IsHermitian := by
  simp [negativeScalar, Matrix.IsHermitian]

example : newtonShift negativeScalar_hermitian 1 = 3 := by
  obtain ⟨i, hi⟩ := leastEigenvalue_attained negativeScalar_hermitian
  have hi0 : i = 0 := Subsingleton.elim _ _
  rw [hi0] at hi
  have hsingle : negativeScalar_hermitian.eigenvalues 0 = -2 := by
    simpa [negativeScalar] using negativeScalar_hermitian.trace_eq_sum_eigenvalues.symm
  rw [newtonShift, ← hi, hsingle]
  norm_num

example : ∃! x : Fin 1 → ℝ,
    regularizedHessian negativeScalar_hermitian 1 *ᵥ x = (fun _ => 3) := by
  let B := regularizedHessian negativeScalar_hermitian 1
  have h := regularizedNewton_solve negativeScalar_hermitian (by norm_num : (0 : ℝ) < 1)
    (fun _ => 3)
  exact ⟨B⁻¹ *ᵥ (fun _ => 3), h.1, h.2.1⟩

example : (regularizedHessian negativeScalar_hermitian 1 -
    (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
  regularizedHessian_spectralFloor negativeScalar_hermitian 1
