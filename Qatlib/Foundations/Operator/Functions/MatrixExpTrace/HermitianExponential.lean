/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Spectral formula for the exponential of a multiple of a Hermitian matrix

This module preserves the names used by existing consumers.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.KoopmanSim26.SpectralRep

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- For a Hermitian matrix `G` and any complex scalar `z`, `exp(z G)` is its unitary eigenbasis
conjugating the diagonal entries `exp(z lambda_j)`. -/
theorem hermitian_exp_spectral (G : Matrix I I ℂ) (hG : G.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • G) = (hG.eigenvectorUnitary : Matrix I I ℂ) *
      diagonal (fun j => Complex.exp (z * (hG.eigenvalues j : ℂ))) *
      (hG.eigenvectorUnitary : Matrix I I ℂ).conjTranspose := by
  let U := Unitary.toUnits hG.eigenvectorUnitary
  have hs : z • G = (U : Matrix I I ℂ) *
      diagonal (fun j => z * (hG.eigenvalues j : ℂ)) * (↑U⁻¹ : Matrix I I ℂ) := by
    have hd : G = (U : Matrix I I ℂ) * diagonal (fun j => (hG.eigenvalues j : ℂ)) *
        (↑U⁻¹ : Matrix I I ℂ) := hG.spectral_theorem
    conv_lhs => rw [hd]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    apply congrArg (fun D : Matrix I I ℂ => (U : Matrix I I ℂ) * D * (↑U⁻¹ : Matrix I I ℂ))
    apply congrArg (diagonal : (I → ℂ) → Matrix I I ℂ)
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hs, Matrix.exp_units_conj, Matrix.exp_diagonal]
  change (U : Matrix I I ℂ) * diagonal (NormedSpace.exp _) * (↑U⁻¹ : Matrix I I ℂ) = _
  have hd : diagonal (NormedSpace.exp (fun j : I => z * (hG.eigenvalues j : ℂ))) =
      diagonal (fun j => Complex.exp (z * (hG.eigenvalues j : ℂ))) := by
    congr 1
    funext j
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [hd]
  rfl

end Qatlib.Papers.KoopmanSim26.SpectralRep
