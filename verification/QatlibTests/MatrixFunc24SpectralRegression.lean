/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MatrixFunc24.MainResults.SpectralApproximation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Spectral approximation on a two-level Hermitian contraction

The two eigenvalues are nonzero and have opposite signs. The measurement uses
the rank-one projector onto the first level. The polynomial readout uses a
nonzero scalar approximation error.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.MatrixFunc24.MainResults

namespace QatlibTests.MatrixFunc24SpectralRegression

/-- A two-level signal with a positive and a negative eigenvalue. -/
private noncomputable def signal : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then ((1 / 2 : ℝ) : ℂ) else ((-1 / 4 : ℝ) : ℂ))

/-- The computational-basis projector onto the first level. -/
private def measurement : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then 1 else 0)

/-- The signal is Hermitian because both diagonal entries are real. -/
private theorem signal_selfAdjoint : IsSelfAdjoint signal := by
  apply Matrix.isHermitian_iff_isSelfAdjoint.mp
  rw [signal, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [isSelfAdjoint_iff]

/-- The magnitude of each eigenvalue is at most one half. -/
private theorem signal_norm_le_half : ‖signal‖ ≤ 1 / 2 := by
  rw [signal, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  intro i
  fin_cases i <;> norm_num [Complex.norm_real]

/-- The selected measurement has operator norm at most one. -/
private theorem measurement_norm_le_one : ‖measurement‖ ≤ 1 := by
  rw [measurement, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> simp

/-- The spectrum avoids the open interval of radius one quarter around zero. -/
private theorem signal_gap : ∀ x ∈ spectrum ℝ signal, (1 / 4 : ℝ) ≤ |x| := by
  intro x hx
  have h := spectrum.algebraMap_mem ℂ hx
  rw [signal, spectrum_diagonal, Set.mem_range] at h
  obtain ⟨i, hi⟩ := h
  have hre := congrArg Complex.re hi
  change _ = x at hre
  fin_cases i <;> norm_num at hre <;> rw [← hre] <;> norm_num

example : ∃ k : ℕ, ‖(signal ^ (k + 2)) 0 0‖ ≤ 1 / 16 ∧
    ‖(signal ^ (k + 2) * measurement * signal ^ (k + 2)) 0 0‖ ≤ 1 / 16 := by
  obtain ⟨k, hk⟩ := uniform_power_readout_cutoff (1 / 2) (1 / 16)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨k, hk signal measurement signal_norm_le_half measurement_norm_le_one _
    (Nat.le_add_right k 2) 0 0⟩

example :
    ‖cfc (fun x : ℝ => x⁻¹) signal -
      Polynomial.aeval signal (inverseGeometricPolynomial 3)‖ ≤ 4 * (15 / 16) ^ 3 := by
  convert norm_inverse_geometric_error signal signal_selfAdjoint
    (signal_norm_le_half.trans (by norm_num)) (1 / 4) (by norm_num) (by norm_num) signal_gap 3 using 1
  norm_num

example : ∃ m : ℕ,
    ‖cfc (fun x : ℝ => x⁻¹) signal -
      Polynomial.aeval signal (inverseGeometricPolynomial m)‖ ≤ 1 / 16 := by
  obtain ⟨m, hm⟩ := uniform_inverse_polynomial (1 / 4) (1 / 16)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨m, hm signal signal_selfAdjoint (signal_norm_le_half.trans (by norm_num)) signal_gap⟩

example :
    let F := cfc (fun x : ℝ => x + 1 / 4) signal
    ‖(F - signal) 0 0‖ ≤ 1 / 4 ∧
      ‖(F * measurement * F - signal * measurement * signal) 0 0‖ ≤ 11 / 16 := by
  have h := polynomial_readout_error signal measurement signal_selfAdjoint
    (signal_norm_le_half.trans (by norm_num)) measurement_norm_le_one
    (fun x => x + 1 / 4) (continuous_id.add continuous_const) Polynomial.X
    (5 / 4) (1 / 4) (by norm_num) (by norm_num) (by
      intro x hx
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by
      intro x _
      simp only [Polynomial.eval_X, add_sub_cancel_left, Real.norm_eq_abs]
      norm_num) 0 0
  norm_num [Polynomial.aeval_X] at h ⊢
  exact h

end QatlibTests.MatrixFunc24SpectralRegression
