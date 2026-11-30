/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.GaussianFFTArray
public meta import Qatlib.Concepts.FinitePrecision.ComputableInput.GaussianFFTArray

@[expose] public section


/-!
# Gaussian Integer FFT Array Regression

Theorems audit the integer FFT array program on literal words: negative and positive finite programs return exact complex integer words, the small-word audit is derived by kernel reduction rather than a fixture, signed nondivisible inputs use downward division, the zero-denominator branch survives, and zero-depth execution returns its input.
-/

set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.GaussianBinaryFFTRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput

/-- Literal consumer of the full negative same-array type, not only its fee. -/
theorem negative_literal (D k W : ℕ) (t : GaussianTwiddleTable k)
    (input : Vector (ℤ × ℤ) (2 ^ k))
    (h : GaussianFFTIntegerBounded (D : ℤ) k t (fun j => input[j.val]) (2 ^ W - 1)) :
    let r := gaussianBinaryFFTArray D k t input
    r.run = gaussianSharedFFT (D : ℤ) k t (fun j => input[j.val]) ∧
    r.run.values = (gaussianSharedFFT (D : ℤ) k t (fun j => input[j.val])).values ∧
    2 * r.run.products = k * 2 ^ k ∧ r.run.additions = k * 2 ^ k ∧
    r.charge ≤ 2048 * k * 2 ^ k * (W + 1) ^ 2 :=
  gaussian_binary_fft_array_certificate D k W t input h

/-- Literal positive consumer retains the conjugated recursive audit. -/
theorem positive_literal (D k W : ℕ) (t : GaussianTwiddleTable k)
    (input : Vector (ℤ × ℤ) (2 ^ k))
    (h : GaussianFFTIntegerBounded (D : ℤ) k t
      (fun j => gaussianScalarConj input[j.val]) (2 ^ W - 1)) :
    let r := gaussianBinaryPositiveFFTArray D k t input
    r.run = gaussianSharedPositiveFFT (D : ℤ) k t (fun j => input[j.val]) ∧
    r.run.values = (gaussianSharedPositiveFFT (D : ℤ) k t (fun j => input[j.val])).values ∧
    2 * r.run.products = k * 2 ^ k ∧ r.run.additions = k * 2 ^ k ∧
    r.charge ≤ 4096 * (k + 1) * 2 ^ k * (W + 1) ^ 2 :=
  gaussian_binary_positive_array_certificate D k W t input h

private def pairInput : Vector GaussianDyadicScalar (2 ^ 1) := #v[(1, -2), (3, 4)]
private def pairTable : GaussianTwiddleTable 1 := fun _ _ => (1, 0)

/-- The negative finite program returns these exact complex integer words. -/
private theorem negative_words :
    (gaussianBinaryFFTArray 1 1 pairTable pairInput).run.values = #v[(4, 2), (-2, -6)] := by
  decide

/-- The positive finite program also reads the same supplied input vector. -/
private theorem positive_words :
    (gaussianBinaryPositiveFFTArray 1 1 pairTable pairInput).run.values =
      #v[(4, 2), (-2, -6)] := by
  change (gaussianBinaryPositiveFFT 1 1 pairTable (fun j => pairInput[j.val])).run.values = _
  rw [gaussian_binary_positive_value]
  apply Vector.ext
  intro i hi
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl <;>
    norm_num [gaussianSharedPositiveFFT, gaussianSharedFFT, gaussianScalarConj,
      gaussianScalarAdd, gaussianScalarSub, gaussianScalarMulShared, pairInput, pairTable]

/-- Small-word audit is derived by kernel reduction, not given as a fixture field. -/
private theorem pair_audit :
    GaussianFFTIntegerBounded (1 : ℤ) 1 pairTable (fun j => pairInput[j.val]) (2 ^ 5 - 1) := by
  norm_num [GaussianFFTIntegerBounded, GaussianScalarBound, gaussianSharedFFT,
    gaussianMulWork, gaussianScalarMulShared, gaussianScalarAdd,
    gaussianScalarSub, pairInput, pairTable]
  intro j
  have hjlt : j.val < 2 := by exact j.isLt
  have hj : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj with h0 | h1
  · have jeq : j = ⟨0, by omega⟩ := Fin.ext h0
    rw [jeq]
    norm_num [GaussianScalarBound]
  · have jeq : j = ⟨1, by omega⟩ := Fin.ext h1
    rw [jeq]
    norm_num [GaussianScalarBound]

/-- Negative nondivisible signed inputs use downward, not truncating, division. -/
theorem signed_floor :
    (gaussianChargedSignedDivision (-7) 3).value.quotient = -3 ∧
    (gaussianChargedSignedDivision (-7) 3).value.remainder = 2 := by
  decide

/-- The total zero-denominator branch is preserved, not hidden by a positivity assumption. -/
theorem zero_divisor :
    (gaussianChargedSignedDivision (-7) 0).value.quotient = 0 ∧
    (gaussianChargedSignedDivision (-7) 0).value.remainder = -7 := by
  decide

/-- Zero-depth execution returns exactly the input without numerical FFT scans. -/
theorem zero_depth (D : ℕ) (input : Vector GaussianDyadicScalar (2 ^ 0)) :
    (gaussianBinaryFFTArray D 0 (fun l => Fin.elim0 l) input).run.values = input ∧
    (gaussianBinaryFFTArray D 0 (fun l => Fin.elim0 l) input).charge = 0 := by
  constructor
  · apply Vector.ext
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    rfl
  · rfl

#print axioms gaussian_binary_fft_array_certificate
#print axioms gaussian_binary_positive_array_certificate
#print axioms negative_words
#print axioms pair_audit

#eval (gaussianBinaryFFTArray 1 1 pairTable pairInput).charge
#eval (gaussianBinaryPositiveFFTArray 1 1 pairTable pairInput).charge

end QatlibTests.GaussianBinaryFFTRegression
