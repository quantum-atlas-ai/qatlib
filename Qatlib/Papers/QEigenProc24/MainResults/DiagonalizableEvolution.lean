/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.Ring

/-!
# Approximation and evolution for diagonalizable matrices

For a supplied invertible eigenbasis, spectral approximation errors lift to the
Euclidean operator norm with one factor of the eigenbasis condition number.
This gives the size-one Jordan-block case of [LowSu2024QEigenProc], Corollary 31
and Proposition 28, and a spectral error bound for the evolution operator of
Theorem 7 given a scalar polynomial approximation on the eigenvalues.
The estimates concern exact matrix functions. The scalar Chebyshev truncation
rate, state normalization, defective Jordan blocks and the quantum procedure
are outside the scope of this module.

[arXiv:2401.06240v3](https://arxiv.org/abs/2401.06240v3)
-/

@[expose] public section

open Matrix NormedSpace Polynomial
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.QEigenProc24.MainResults.DiagonalizableEvolution

local notation "Op" => (fun d : ℕ ↦ Matrix (Fin d) (Fin d) ℂ)

/-- Conjugation by an invertible eigenbasis as an algebra homomorphism. -/
private noncomputable def similarity {d : ℕ} (S : (Op d)ˣ) : Op d →ₐ[ℂ] Op d where
  toFun B := (S : Op d) * B * (↑S⁻¹ : Op d)
  map_one' := by simp
  map_mul' A B := by
    change (S : Op d) * (A * B) * (↑S⁻¹ : Op d) =
      ((S : Op d) * A * (↑S⁻¹ : Op d)) * ((S : Op d) * B * (↑S⁻¹ : Op d))
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' A B := by simp [mul_add, add_mul]
  commutes' z := by
    rw [← Algebra.commutes z (S : Op d), mul_assoc, Units.mul_inv, mul_one]

/-- Similarity increases the spectral norm by at most the eigenbasis condition number. -/
private theorem norm_similarity_le {d : ℕ} (S : (Op d)ˣ) (B : Op d) :
    ‖similarity S B‖ ≤ (‖(S : Op d)‖ * ‖(↑S⁻¹ : Op d)‖) * ‖B‖ := by
  change ‖(S : Op d) * B * (↑S⁻¹ : Op d)‖ ≤ _
  calc
    _ ≤ ‖(S : Op d) * B‖ * ‖(↑S⁻¹ : Op d)‖ := norm_mul_le _ _
    _ ≤ (‖(S : Op d)‖ * ‖B‖) * ‖(↑S⁻¹ : Op d)‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by ring

/-- The spectral norm of a diagonal matrix is bounded by a uniform bound on its entries. -/
private theorem norm_diagonal_le {d : ℕ} (z : Fin d → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hz : ∀ i, ‖z i‖ ≤ M) : ‖diagonal z‖ ≤ M := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hM]
  exact hz

/-- A scalar polynomial approximation on the supplied eigenvalues lifts to spectral
norm with factor `‖S‖ ‖S⁻¹‖`. Taking the scalar target to be zero gives the
diagonalizable polynomial norm estimate, uniformly over all polynomial degrees. -/
theorem polynomial_spectral_error {d : ℕ} (S : (Op d)ˣ) (eigenvalues f : Fin d → ℂ)
    (p : ℂ[X]) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, ‖p.eval (eigenvalues i) - f i‖ ≤ ε) :
    ‖aeval ((S : Op d) * diagonal eigenvalues * (↑S⁻¹ : Op d)) p -
        (S : Op d) * diagonal f * (↑S⁻¹ : Op d)‖ ≤
      (‖(S : Op d)‖ * ‖(↑S⁻¹ : Op d)‖) * ε := by
  change ‖aeval (similarity S (diagonal eigenvalues)) p - similarity S (diagonal f)‖ ≤ _
  rw [aeval_algHom_apply (similarity S), ← map_sub (similarity S)]
  let D := diagonalAlgHom ℂ (n := Fin d) (α := ℂ)
  change ‖similarity S (aeval (D eigenvalues) p - diagonal f)‖ ≤ _
  rw [aeval_algHom_apply D, aeval_pi_apply]
  change ‖similarity S (diagonal (fun i ↦ p.eval (eigenvalues i)) - diagonal f)‖ ≤ _
  rw [Matrix.diagonal_sub]
  exact (norm_similarity_le S _).trans
    (mul_le_mul_of_nonneg_left (norm_diagonal_le _ hε h)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- The exponential of a diagonalizable matrix exponentiates its eigenvalues in the
same eigenbasis, with a scalar parameter multiplying the generator. -/
private theorem exponential_similarity {d : ℕ} (S : (Op d)ˣ) (eigenvalues : Fin d → ℂ) (t : ℂ) :
    exp (t • ((S : Op d) * diagonal eigenvalues * (↑S⁻¹ : Op d))) =
      similarity S (diagonal (fun i ↦ Complex.exp (t * eigenvalues i))) := by
  rw [← smul_mul_assoc, ← mul_smul_comm t (S : Op d) (diagonal eigenvalues),
    Matrix.exp_units_conj, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  change (S : Op d) * diagonal (fun i ↦ exp (t * eigenvalues i)) * (↑S⁻¹ : Op d) =
    (S : Op d) * diagonal (fun i ↦ Complex.exp (t * eigenvalues i)) * (↑S⁻¹ : Op d)
  rw [Complex.exp_eq_exp_ℂ]

/-- Uniform two-sided exponential bound for size-one Jordan blocks, over every
complex time parameter. The lower bound uses the largest exponential eigenvalue
modulus directly, while the upper bound uses the eigenbasis condition number. -/
theorem diagonalizable_exponential_norm {d : ℕ} (S : (Op d)ˣ) (eigenvalues : Fin d → ℂ) :
    ∀ t : ℂ,
      ‖fun i ↦ Complex.exp (t * eigenvalues i)‖ ≤
        ‖exp (t • ((S : Op d) * diagonal eigenvalues * (↑S⁻¹ : Op d)))‖ ∧
      ‖exp (t • ((S : Op d) * diagonal eigenvalues * (↑S⁻¹ : Op d)))‖ ≤
        (‖(S : Op d)‖ * ‖(↑S⁻¹ : Op d)‖) * ‖fun i ↦ Complex.exp (t * eigenvalues i)‖ := by
  intro t
  rw [exponential_similarity]
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_, ?_⟩
  · let _ : Nonempty (Fin d) := ⟨i⟩
    apply spectrum.norm_le_norm_of_mem (𝕜 := ℂ)
    change _ ∈ spectrum ℂ ((S : Op d) * diagonal _ * (↑S⁻¹ : Op d))
    rw [spectrum.units_conjugate, spectrum_diagonal]
    exact ⟨i, rfl⟩
  · rw [← Matrix.l2_opNorm_diagonal]
    exact norm_similarity_le S _

/-- For a real spectrum, a scalar approximation to the phase function lifts
to spectral-norm error at most `κ ε` for the time-evolution operator.
The scalar precision hypothesis is uniform over the supplied eigenvalues. -/
theorem evolution_polynomial_spectral_error {d : ℕ} (S : (Op d)ˣ)
    (eigenvalues : Fin d → ℝ) (t : ℝ) (p : ℂ[X]) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, ‖p.eval (eigenvalues i : ℂ) -
      Complex.exp ((-(t : ℂ) * Complex.I) * eigenvalues i)‖ ≤ ε) :
    let A := (S : Op d) * diagonal (fun i ↦ (eigenvalues i : ℂ)) * (↑S⁻¹ : Op d)
    ‖aeval A p - exp ((-(t : ℂ) * Complex.I) • A)‖ ≤
      (‖(S : Op d)‖ * ‖(↑S⁻¹ : Op d)‖) * ε := by
  dsimp only
  rw [exponential_similarity]
  exact polynomial_spectral_error S _ _ p hε h

end Qatlib.Papers.QEigenProc24.MainResults.DiagonalizableEvolution
