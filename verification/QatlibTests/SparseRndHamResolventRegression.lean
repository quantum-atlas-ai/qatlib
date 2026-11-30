/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SparseRndHam23.MainResults.ResolventSpectralMass

/-!
# Finite Hermitian resolvent regression

The two-level witnesses have distinct eigenvalues. The pole is centered at the
lower energy of the diagonal witness, so its resolvent trace gives a strictly
positive spectral count certificate.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.SparseRndHam23.MainResults
open Qatlib.Papers.SparseRndHam23.MainResults

namespace QatlibTests.SparseRndHamResolventRegression

local notation "matrixResolvent" => Qatlib.Papers.SparseRndHam23.MainResults.resolvent

/-- A two-level Hamiltonian with energies minus one and one. -/
private def diagonalHamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![-1, 1]

/-- A distinct Hamiltonian which exchanges the two basis states. -/
private def exchangeHamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- The real diagonal energy matrix is Hermitian. -/
private theorem diagonal_hermitian : diagonalHamiltonian.IsHermitian := by
  change diagonalHamiltonianᴴ = diagonalHamiltonian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalHamiltonian]

/-- The exchange matrix is Hermitian because it is real and symmetric. -/
private theorem exchange_hermitian : exchangeHamiltonian.IsHermitian := by
  change exchangeHamiltonianᴴ = exchangeHamiltonian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exchangeHamiltonian]

/-- The shifted diagonal resolvent has squared singular values one and one fifth. -/
private theorem second_moment :
    traceAbsPow (2 * 1) (matrixResolvent diagonalHamiltonian (-1) 1) = 6 / 5 := by
  let entries : Fin 2 → ℂ := ![-Complex.I, (2 - Complex.I) / 5]
  have hR : matrixResolvent diagonalHamiltonian (-1) 1 = diagonal entries := by
    apply Matrix.inv_eq_right_inv
    have hZ : zResolvent diagonalHamiltonian (-1) 1 =
        diagonal ![Complex.I, 2 + Complex.I] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [zResolvent, diagonalHamiltonian, diagonal_apply, Matrix.one_apply,
          sub_eq_add_neg, add_assoc]
    rw [hZ, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [diagonal_apply, Matrix.one_apply, entries, Complex.ext_iff, Complex.mul_re,
        Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  rw [traceAbsPow_even, pow_one, hR,
    diagonal_conjTranspose, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]
  norm_num [entries, Complex.star_def, Complex.mul_re, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]

example : ‖matrixResolvent exchangeHamiltonian (-1) 1‖ ≤ 1 := by
  simpa using resolvent_opNorm_le (ω := -1) exchange_hermitian (η := 1) (by norm_num)

example :
    ‖matrixResolvent diagonalHamiltonian (-1) 1 - matrixResolvent exchangeHamiltonian (-1) 1‖ ≤
      ‖diagonalHamiltonian - exchangeHamiltonian‖ := by
  simpa using resolvent_sub_opNorm_le (ω := -1) diagonal_hermitian exchange_hermitian
    (η := 1) (by norm_num)

example : (∑ i, (((diagonal_hermitian.eigenvalues i - (-1)) ^ 2 + (1 : ℝ)^2)⁻¹)^1) = 6 / 5 := by
  rw [← traceAbsPow_resolvent_even diagonal_hermitian (by norm_num : (0 : ℝ) < 1)]
  exact second_moment

open Classical in
example : (1 : ℝ) / 5 ≤
    ((Finset.univ.filter fun i => diagonal_hermitian.eigenvalues i ≤ (-1 : ℝ) + 1).card : ℝ) := by
  have h := spectral_count_ge_resolvent_moment (ω := -1) diagonal_hermitian
    (η := 1) (by norm_num) (δ := 1) (by norm_num) 1
  rw [second_moment] at h
  norm_num at h
  norm_num
  linarith

#print axioms resolvent_opNorm_le
#print axioms resolvent_sub_opNorm_le
#print axioms traceAbsPow_even
#print axioms traceAbsPow_resolvent_even
#print axioms spectral_count_ge_resolvent_moment

end QatlibTests.SparseRndHamResolventRegression
