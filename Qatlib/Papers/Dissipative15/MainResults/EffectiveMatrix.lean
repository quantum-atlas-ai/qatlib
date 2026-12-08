/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Sign of the effective density evolution

[Di Candia et al., Equation (15)](https://www.nature.com/articles/srep09981)
define the effective Hamiltonian with a negative imaginary part.
Evolving the bra with the adjoint then gives a negative contribution
to the density derivative for arbitrary Hermitian input generators.
-/

set_option autoImplicit false

namespace Qatlib.Papers.Dissipative15.MainResults

/-- The source convention for the generator in Equation (15). -/
def effectiveHamiltonian {I : Type*} (H Γ : Matrix I I ℂ) : Matrix I I ℂ :=
  H - Complex.I • Γ

/-- Evolving the ket with the source effective Hamiltonian and the bra with its adjoint
gives a negative anticommutator contribution. -/
theorem effective_matrix_density_derivative {I : Type*} [Fintype I]
    (H Γ ρ : Matrix I I ℂ) (hH : H.IsHermitian) (hΓ : Γ.IsHermitian) :
    (-Complex.I) • (effectiveHamiltonian H Γ * ρ - ρ * (effectiveHamiltonian H Γ).conjTranspose) =
      (-Complex.I) • (H * ρ - ρ * H) - (Γ * ρ + ρ * Γ) := by
  have hstar : star Complex.I = -Complex.I := by simp [Complex.star_def, Complex.conj_I]
  simp only [effectiveHamiltonian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    hH.eq, hΓ.eq, hstar, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_one_smul]
  abel

end Qatlib.Papers.Dissipative15.MainResults
