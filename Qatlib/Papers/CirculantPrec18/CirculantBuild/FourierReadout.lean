/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor

@[expose] public section

/-!
# The Fourier selection probability for the circulant preconditioner

The two-dimensional instance of the Fourier readout preceding equation
(11) in [the source](https://arxiv.org/abs/1807.04563v1) selects equal
indices. Its probability is the square of the norm ratio.
-/

set_option autoImplicit false

namespace Qatlib.Papers.CirculantPrec18.CirculantBuild

open Qatlib.Foundations.PureStateMath
open Matrix

noncomputable section

/-- The normalized matrix input for the positive diagonal matrix with entries 3 and 1. -/
def diagonalInput : QState (Bool × Bool) := fun xy =>
  if xy.1 = xy.2 then (if xy.1 then 1 else 3) / (Real.sqrt 10 : ℂ) else 0

/-- The matrix having squared Frobenius norm ten gives a normalized preparation. -/
theorem diagonal_input_normalized : Normalized diagonalInput := by
  have hs : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  have hq : (Real.sqrt 10) ^ 2 = (10 : ℝ) := Real.sq_sqrt (by norm_num)
  norm_num [Normalized, Fintype.sum_prod_type, diagonalInput, norm_div, Real.norm_of_nonneg hs.le,
    div_pow, hq]

/-- In dimension two, the Fourier and inverse Fourier operations are both Hadamard. -/
def doubleFourier : QState (Bool × Bool) :=
  ApplyGate (TensorGate Hadamard Hadamard) diagonalInput

/-- Each equal-index amplitude is two divided by the norm of the matrix input. -/
theorem equal_index_amplitude (b : Bool) :
    doubleFourier (b,b) = 2 / (Real.sqrt 10 : ℂ) := by
  have h (b c : Bool) : Hadamard b c * Hadamard b c = ((2 : ℂ)⁻¹) := by
    cases b <;> cases c <;>
      simp [Hadamard, ← pow_two, inv_pow, sqrt2_sq]
  simp [doubleFourier, ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    tensorGate_apply, diagonalInput, h]
  ring

/-- The Born probability after computing and reading an index-equality flag. -/
theorem diagonal_fourier_probability :
    BornProb doubleFourier (false,false) + BornProb doubleFourier (true,true) =
      (4 : ℝ) / 5 := by
  have hs : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  have hq : (Real.sqrt 10) ^ 2 = (10 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [BornProb, equal_index_amplitude, norm_div, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_of_nonneg hs.le, div_pow, hq]
  norm_num

/-- The paper's unsquared success factor in this case is strictly larger than the probability. -/
theorem printed_ratio_exceeds_probability : (4 : ℝ) / 5 < Real.sqrt (4 / 5) := by
  have h := Real.sq_sqrt (show 0 ≤ (4 : ℝ) / 5 by norm_num)
  have hs : 0 ≤ Real.sqrt ((4 : ℝ) / 5) := Real.sqrt_nonneg _
  nlinarith

end
end Qatlib.Papers.CirculantPrec18.CirculantBuild
