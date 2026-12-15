/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.PhaseEstimation

@[expose] public section

/-!
# Source diagonal extraction from coherent matrix data

For [Shao and Xiang](https://arxiv.org/abs/1807.04563v1), equation (10),
the two Fourier registers are conjugate. Equality selection in these
registers measures the diagonal of the conjugated matrix, so its
probability is a squared Frobenius ratio.
-/

set_option autoImplicit false

namespace Qatlib.Papers.CirculantPrec18.CirculantBuild

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout (QFTMatrix)

noncomputable section
variable {I : Type} [Fintype I]

/-- The scaled vectorized matrix in the input data registers. -/
def matrixData (A : Matrix I I ℂ) (scale : ℝ) : QState (I × I) :=
  fun xy => A xy.1 xy.2 / (scale : ℂ)

/-- The two coherent register transforms act by matrix conjugation on the data. -/
theorem two_register_transform (F A : Matrix I I ℂ) (scale : ℝ) (i j : I) :
    ApplyGate (TensorGate F (F.map star)) (matrixData A scale) (i,j) =
      (F * A * Fᴴ) i j / (scale : ℂ) := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    tensorGate_apply, Matrix.map_apply, matrixData, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Read the final equality flag in the two register Fourier procedure. -/
def diagonalBorn (F A : Matrix I I ℂ) (scale : ℝ) : ℝ :=
  ∑ k, BornProb (ApplyGate (TensorGate F (F.map star)) (matrixData A scale)) (k,k)

/-- The equality branch carries the square of the norm ratio. -/
theorem diagonal_probability (F A : Matrix I I ℂ) (scale : ℝ) (h : 0 < scale) :
    diagonalBorn F A scale =
      (∑ k, ‖(F * A * Fᴴ) k k‖ ^ 2) / scale ^ 2 := by
  unfold diagonalBorn
  simp_rw [BornProb, two_register_transform, norm_div, Complex.norm_real, Real.norm_of_nonneg h.le, div_pow]
  rw [Finset.sum_div]

/-- Equation (10)'s diagonal state arises using the two Fourier matrices. -/
theorem fourier_diagonal_readout {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (scale : ℝ)
    (h : 0 < scale) :
    diagonalBorn (QFTMatrix n) A scale =
      (∑ k, ‖(QFTMatrix n * A * (QFTMatrix n)ᴴ) k k‖ ^ 2) / scale ^ 2 :=
  diagonal_probability _ _ scale h

end
end Qatlib.Papers.CirculantPrec18.CirculantBuild
