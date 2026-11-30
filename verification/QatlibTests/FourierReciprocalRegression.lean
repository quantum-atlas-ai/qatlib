/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LinearSystems15.MainResults.FourierReciprocal
import Mathlib.Tactic.NormNum

/-!
# Gaussian Fourier reciprocal regression

The public interface is exercised at a nonzero shifted lattice, a finite rectangle
and a two-dimensional spectrum containing both a positive and a negative eigenvalue.
-/

set_option warningAsError true

open Complex Unitary Qatlib.Papers.LinearSystems15.MainResults.FourierReciprocal
open scoped Interval Matrix.Norms.L2Operator

example :
    (∑' k : ℤ, exp (-(((3 : ℂ) + 2 * (Real.pi : ℂ) * k / 2) ^ 2) / 2)) =
      ((2 : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ)) *
        ∑' k : ℤ, exp (-(((k : ℂ) * 2) ^ 2) / 2 - I * 3 * (k * (2 : ℂ))) := by
  simpa only [ofReal_ofNat] using gaussian_poisson_summation 3 2 (by norm_num)

example :
    truncatedFourier 2 3 (-1) =
      (1 / ((Real.sqrt (2 * Real.pi) : ℂ) * (-1))) * ∫ z in (-3 : ℝ)..3,
        exp (-((z : ℂ) ^ 2) / 2) * (1 - exp (-I * (-1) * 2 * z)) := by
  simpa only [ofReal_neg, ofReal_one, ofReal_ofNat] using
    truncated_fourier_eq_integral 2 3 (-1) (by norm_num)

example :
    ‖truncatedFourier 2 3 (-1) - (-1 : ℂ)‖ ≤
      Real.exp (-2) + 3 * Real.exp (-(9 : ℝ) / 4) := by
  convert truncated_fourier_error 2 3 (-1) (by norm_num) (by norm_num) using 1 <;> norm_num

example :
    ‖truncatedFourier (2 * Real.sqrt (2 * Real.log 32)) (2 * Real.sqrt (Real.log 32))
      (-(1 / 2 : ℝ)) - (-2 : ℂ)‖ ≤ 1 / 4 := by
  convert (reciprocal_approximation_uniform 2 (1 / 4) (by norm_num) (by norm_num)
    (by norm_num)).2.2 (-(1 / 2 : ℝ)) (by norm_num) using 1
  norm_num

/-- A condition-number-two spectrum with eigenvalues one and minus one half. -/
private noncomputable def signedSpectrum (i : Bool) : ℝ := if i then 1 else -1 / 2

example :
    ‖(Matrix.diagonal fun i => truncatedFourier
      (2 * Real.sqrt (2 * Real.log 32)) (2 * Real.sqrt (Real.log 32)) (signedSpectrum i)) -
      (Matrix.diagonal fun i => ((signedSpectrum i)⁻¹ : ℝ) : Matrix Bool Bool ℂ)‖ ≤ 1 / 4 := by
  have hgap (i : Bool) : (2 : ℝ)⁻¹ ≤ |signedSpectrum i| := by
    cases i <;> norm_num [signedSpectrum]
  have h := spectral_reciprocal_approximation (1 : Matrix.unitaryGroup Bool ℂ) signedSpectrum 2
    (1 / 4) (by norm_num) (by norm_num) (by norm_num) hgap
  dsimp only at h
  rw [show (4 : ℝ) * 2 / (1 / 4) = 32 by norm_num] at h
  simpa only [map_one, StarAlgEquiv.one_apply] using h
