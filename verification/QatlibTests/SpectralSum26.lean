/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpectralSum26.MainResults.SpectralApproximation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Spectral-sum consumer tests

Use two distinct eigenvalues, a nonconstant approximating polynomial, and a nonzero scalar
approximation error. The interaction test uses two nonzero one-sparse terms.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.SpectralSum26.MainResults

/-- Two one-sparse interactions with different strengths and disjoint supports. -/
private noncomputable def interactions (t : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (Pi.single t (if t = 0 then (1 / 4 : ℂ) else 3 / 4))

/-- The test Hamiltonian has eigenvalues one quarter and three quarters. -/
private noncomputable def hamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then (1 / 4 : ℂ) else 3 / 4)

/-- The diagonal test Hamiltonian has real entries. -/
private theorem hamiltonian_hermitian : hamiltonian.IsHermitian := by
  change hamiltonian.conjTranspose = hamiltonian
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [hamiltonian, Matrix.conjTranspose_apply, Matrix.diagonal_apply]

/-- The two eigenvalues sum to one. -/
private theorem hamiltonian_trace : hamiltonian.trace.re = 1 := by
  norm_num [hamiltonian, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- The uniform approximation error of the identity polynomial for the shifted identity
function is one eighth. -/
private theorem shift_error (x : ℝ) : |x + 1 / 8 - (Polynomial.X : Polynomial ℝ).eval x| ≤
    1 / 8 := by
  rw [Polynomial.eval_X, add_sub_cancel_left, abs_of_nonneg (by norm_num)]

example : (∑ i, (hamiltonian i i).re) / 2 = 1 / 2 ∧
    |(hamiltonian 1 1).re| ≤ ‖hamiltonian‖ := by
  obtain ⟨hmean, hrange⟩ := diagonal_mean_and_range hamiltonian
  exact ⟨by simpa [hamiltonian_trace] using hmean, hrange 1⟩

example : ‖cfc (fun x : ℝ => x + 1 / 8) hamiltonian - hamiltonian‖ ≤ 1 / 8 := by
  simpa only [Polynomial.aeval_X] using
    (polynomial_spectral_and_trace_error (p := Polynomial.X) hamiltonian_hermitian
      (by norm_num) (fun x _ => shift_error x)).1

example : |(3 / 8 : ℝ) -
    (cfc (fun x : ℝ => x + 1 / 8) hamiltonian).trace.re / 2| ≤ 1 / 4 := by
  have h := normalized_spectral_estimate_error (p := Polynomial.X) hamiltonian_hermitian
    (by norm_num) (fun x _ => shift_error x) (η := 1 / 8) (z := 3 / 8)
    (by norm_num [hamiltonian_trace])
  norm_num at h ⊢
  exact h

example : (1 : ℝ) - (1 - 0) / 3 ≤ hamiltonian.trace.re := by
  have h := polynomial_trace_thresholds (p := Polynomial.X) hamiltonian_hermitian
    (a := 0) (b := 1) (by norm_num) (fun x _ => (shift_error x).trans (by norm_num))
  have htrace : (1 : ℝ) ≤ (cfc (fun x : ℝ => x + 1 / 8) hamiltonian).trace.re := by
    rw [cfc_add_const (1 / 8) (fun x : ℝ => x) hamiltonian continuous_id.continuousOn
      hamiltonian_hermitian.isSelfAdjoint,
      cfc_id' ℝ hamiltonian hamiltonian_hermitian.isSelfAdjoint, Matrix.trace_add,
      Complex.add_re, hamiltonian_trace]
    norm_num [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def, RCLike.algebraMap_eq_ofReal,
      Fin.sum_univ_two]
  simpa only [Polynomial.aeval_X] using h.2.1 htrace

example : ∑ j, ‖(∑ t, interactions t) (1 : Fin 2) j‖ ≤ 1 := by
  have hs (t i : Fin 2) :
      (Finset.univ.filter fun j => interactions t i j ≠ 0).card ≤ 2 ^ (0 : ℕ) := by
    calc
      _ ≤ ({i} : Finset (Fin 2)).card := by
        apply Finset.card_le_card
        intro j hj
        by_contra hj'
        have hij : i ≠ j := by simpa [eq_comm] using hj'
        exact (Finset.mem_filter.mp hj).2 (Matrix.diagonal_apply_ne _ hij)
      _ = 2 ^ (0 : ℕ) := by simp
  have hn (t : Fin 2) : ‖interactions t‖ ≤ if t = 0 then (1 / 4 : ℝ) else 3 / 4 := by
    rw [interactions, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonempty]
    intro i
    fin_cases t <;> fin_cases i <;>
      norm_num [Pi.single_apply, norm_div, Complex.norm_ofNat]
  have hstrength : ∑ t, ‖interactions t‖ ≤ 1 := by
    refine (Finset.sum_le_sum fun t _ => hn t).trans ?_
    norm_num [Fin.sum_univ_two]
  simpa using interaction_row_sum_bound interactions 0 hs hstrength (1 : Fin 2)
