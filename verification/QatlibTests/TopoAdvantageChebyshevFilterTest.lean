/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TopoAdvantage22.MainResults.ChebyshevKernelFilter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Consumer checks for the Chebyshev zero-eigenspace filter

The two-dimensional Hamiltonian has a one-dimensional kernel and a nonzero signed
eigenvalue of magnitude `3/5`. The mixed vector has nonzero components in both sectors.
-/

open Qatlib.Papers.TopoAdvantage22.MainResults
open Polynomial.Chebyshev
open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false

noncomputable section

/-- A signed, normalized eigenvalue list with exactly one zero. -/
private def energies (i : Fin 2) : ℝ := if i = 0 then 0 else -(3 / 5)

/-- A diagonal Hermitian contraction with nontrivial zero and nonzero eigenspaces. -/
private def hamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i ↦ (energies i : ℂ)

/-- The two diagonal entries are real. -/
private theorem hamiltonian_hermitian : hamiltonian.IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  simp [IsSelfAdjoint]

/-- Every eigenvalue of this specific matrix is either zero or has magnitude `3/5`. -/
private theorem hamiltonian_gap (i : Fin 2) :
    hamiltonian_hermitian.eigenvalues i = 0 ∨
      3 / 5 ≤ |hamiltonian_hermitian.eigenvalues i| := by
  have hs := hamiltonian_hermitian.eigenvalues_mem_spectrum_real i
  rw [← spectrum.preimage_algebraMap ℂ] at hs
  change (↑(hamiltonian_hermitian.eigenvalues i) : ℂ) ∈
    spectrum ℂ (Matrix.diagonal fun j : Fin 2 ↦ (energies j : ℂ)) at hs
  rw [spectrum_diagonal] at hs
  obtain ⟨j, hj⟩ := hs
  have hre := congrArg Complex.re hj
  fin_cases j
  · left
    simpa [energies] using hre.symm
  · right
    rw [show hamiltonian_hermitian.eigenvalues i = -(3 / 5) by
      simpa [energies] using hre.symm]
    norm_num

example : chebyshevWindow 1 (3 / 5) (-1) = 1 :=
  (chebyshev_window_response 1 (g := 3 / 5) (by norm_num) (by norm_num)).2.1

example : |chebyshevWindow 1 (3 / 5) (Real.cos (Real.pi / 2))| ≤
    ((T ℝ 2).eval (filterScale (3 / 5)))⁻¹ := by
  simpa using chebyshev_window_phase_bound 1 (g := 3 / 5) (φ := Real.pi / 2)
    (by norm_num) (by norm_num) (by norm_num)

example : ∃ d : ℕ, 0 < d ∧ 2 * (d : ℝ) < Real.log (2 / (1 / 4)) / (3 / 5) + 2 ∧
    ((T ℝ (2 * (d : ℤ))).eval (filterScale (3 / 5)))⁻¹ ≤ 1 / 4 :=
  exists_even_filter_degree (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : zeroSpectralProjector hamiltonian_hermitian *ᵥ Pi.single (0 : Fin 2) 1 =
    Pi.single (0 : Fin 2) 1 := by
  apply (zero_spectral_projector_fixes_iff hamiltonian_hermitian _).2
  rw [hamiltonian, Matrix.diagonal_mulVec_single]
  simp [energies]

example : zeroSpectralProjector hamiltonian_hermitian *ᵥ (fun _ ↦ 1) ≠ (fun _ ↦ 1) := by
  rw [ne_eq, zero_spectral_projector_fixes_iff]
  intro h
  have h1 := congrFun h (1 : Fin 2)
  norm_num [hamiltonian, Matrix.mulVec_diagonal, energies] at h1

example :
    ‖filteredMatrix hamiltonian_hermitian 1 (3 / 5) -
      zeroSpectralProjector hamiltonian_hermitian‖ ≤
      ((T ℝ 2).eval (filterScale (3 / 5)))⁻¹ := by
  simpa using filtered_matrix_error hamiltonian_hermitian 1
    (by norm_num : 0 < (3 / 5 : ℝ)) (by norm_num) hamiltonian_gap

example : ∃ d : ℕ, 0 < d ∧ 2 * (d : ℝ) < Real.log (2 / (1 / 4)) / (3 / 5) + 2 ∧
    ‖filteredMatrix hamiltonian_hermitian d (3 / 5) -
      zeroSpectralProjector hamiltonian_hermitian‖ ≤ 1 / 4 := by
  obtain ⟨d, hd, hbudget, herror⟩ := exists_uniform_kernel_filter
    (g := 3 / 5) (ε := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨d, hd, hbudget, herror hamiltonian_hermitian hamiltonian_gap⟩
