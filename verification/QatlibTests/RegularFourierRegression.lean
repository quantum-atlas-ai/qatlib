/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.FiniteGroupAlg.RegularFourier.SpectralAbsolute
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite group Fourier regression

The tests use a translation of order three, two independent bit frequencies
and the real two-point flip with a negative eigenvalue.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.RegularFourierRegression

open Matrix
open scoped Matrix
open Qatlib.Foundations.FiniteGroupAlg.RegularFourier

/-- The coefficient supported at the nonidentity element of the two-point group. -/
private def flipCoefficients (x : ZMod 2) : ℝ := if x = 1 then 1 else 0

example :
    shiftMatrix (R := ℂ) (1 : ZMod 3) * shiftMatrix 1 = shiftMatrix 2 :=
  shiftMatrix_mul 1 1

example : shiftMatrix (R := ℂ) (1 : ZMod 3) (1 : ZMod 3) 0 = 1 ∧
    shiftMatrix (R := ℂ) (1 : ZMod 3) 0 (1 : ZMod 3) = 0 := by
  have h : (0 : ZMod 3) ≠ 1 + 1 := by decide
  simp [shiftMatrix, h]

example (f : ZMod 3 → ℂ) :
    fourierMatrix (cyclicFrequencies 3) * convolutionMatrix f *
      (fourierMatrix (cyclicFrequencies 3))ᴴ =
      diagonal (fun k => spectrum f (cyclicFrequencies 3 k)) :=
  fourierMatrix_diagonalizes (cyclicFrequencies 3) f

example :
    booleanFrequencies 2 (Pi.single (0 : Fin 2) 1) ≠
      booleanFrequencies 2 (Pi.single (1 : Fin 2) 1) := by
  intro h
  have h' := congrFun ((booleanFrequencies 2).injective h) (0 : Fin 2)
  norm_num at h'

example :
    (fourierMatrix (booleanFrequencies 2))ᴴ * fourierMatrix (booleanFrequencies 2) = 1 :=
  fourierMatrix_adjoint_mul (booleanFrequencies 2)

example :
    ‖(WithLp.toLp 2
      (fourierMatrix (cyclicFrequencies 3) *ᵥ Pi.single (1 : ZMod 3) (1 : ℂ)) :
      EuclideanSpace ℂ (ZMod 3))‖ =
    ‖(WithLp.toLp 2 (Pi.single (1 : ZMod 3) (1 : ℂ)) : EuclideanSpace ℂ (ZMod 3))‖ :=
  fourierMatrix_preserves_norm (cyclicFrequencies 3)
    (WithLp.toLp 2 (Pi.single (1 : ZMod 3) (1 : ℂ)) : EuclideanSpace ℂ (ZMod 3))

/-- The nontrivial character witnesses the negative eigenvalue of the real flip. -/
private theorem flip_neg_frequency :
    spectrum (fun x => (flipCoefficients x : ℂ)) (cyclicCharacter 2 1) = -1 := by
  have hχ : cyclicCharacter 2 (1 : ZMod 2) 1 = -1 := by
    change ZMod.stdAddChar ((1 : ZMod 2) * 1) = -1
    rw [mul_one]
    have h := ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
    norm_num at h
    rw [h, show 2 * ↑Real.pi * Complex.I / 2 = ↑Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have castFlip (x : ZMod 2) : (flipCoefficients x : ℂ) = if x = 1 then 1 else 0 := by
    by_cases h : x = 1 <;> simp [flipCoefficients, h]
  simp [Qatlib.Foundations.FiniteGroupAlg.RegularFourier.spectrum, castFlip, ite_mul, hχ]

example : spectrum (fun x => (absoluteCoefficients flipCoefficients x : ℂ))
    (cyclicCharacter 2 1) = 1 := by
  rw [spectrum_absoluteCoefficients, flip_neg_frequency, norm_neg, norm_one, Complex.ofReal_one]

example : (convolutionMatrix (absoluteCoefficients flipCoefficients)).PosSemidef :=
  absoluteCoefficients_posSemidef flipCoefficients

example :
    convolutionMatrix (absoluteCoefficients flipCoefficients) *
      convolutionMatrix (absoluteCoefficients flipCoefficients) =
      convolutionMatrix flipCoefficients * convolutionMatrix flipCoefficients := by
  apply absoluteCoefficients_sq
  apply (convolutionMatrix_isSymm_iff _).mpr
  intro x
  rw [ZMod.neg_eq_self_mod_two]

end QatlibTests.RegularFourierRegression

#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.commute_shifts_iff
#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.convolutionMatrix_mul
#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.fourierMatrix_diagonalizes
#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.fourierMatrix_adjoint_mul
#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.fourierMatrix_preserves_norm
#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.norm_convolutionMatrix
#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.cyclicFrequencies
#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.booleanFrequencies
#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.absoluteCoefficients_posSemidef
#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.absoluteCoefficients_sq
#print axioms Qatlib.Foundations.FiniteGroupAlg.RegularFourier.trace_absoluteCoefficients
