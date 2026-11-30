/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The normalized cyclic Fourier matrix

For a positive order, the columns of the Fourier matrix on `ZMod n` are the
normalized negative-exponent characters. A circulant has entries `c (i - j)`,
so on these columns it acts by the positive-exponent transform of its first
column. In particular, addition by a residue acts by its positive character
phase, as in [Magniez and Zur, Definition 2.2 and Section 2.3](https://arxiv.org/abs/2609.10808v1).
This is a finite complex matrix representation.
-/

@[expose] public section

open scoped BigOperators Matrix
open Matrix

namespace Qatlib.Foundations.CirculantMath.FourierDiag

variable {n : ℕ} [NeZero n]

/-- The matrix whose frequency-`k` column has amplitudes
`exp(-2π i x k / n) / √n` at the cyclic coordinate `x`. -/
noncomputable def cyclicFourier (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun x k => (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(x * k))

/-- The character sum is the order at zero frequency and vanishes at every
nonzero frequency, including for composite orders. -/
theorem sum_cyclic_character (k : ZMod n) :
    (∑ x : ZMod n, ZMod.stdAddChar (x * k)) = if k = 0 then (n : ℂ) else 0 := by
  by_cases h : k = 0
  · simp [h, ZMod.card]
  · simpa only [h, ite_false, Nat.cast_zero] using
      AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar n)

/-- Integer lifts give the usual negative-exponent formula for the normalized amplitudes. -/
theorem cyclic_fourier_apply_intCast (x k : ℤ) :
    cyclicFourier n (x : ZMod n) (k : ZMod n) =
      (Real.sqrt (n : ℝ) : ℂ)⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * x * k) / n) := by
  change _ * ZMod.stdAddChar (-((x : ZMod n) * (k : ZMod n))) = _
  rw [← Int.cast_mul, ← Int.cast_neg, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

/-- Conjugating the standard cyclic character reverses its argument. -/
theorem star_cyclic_character (x : ZMod n) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (by simp [ZMod.stdAddChar_apply])).symm

/-- The Fourier columns are orthonormal for the counting inner product. -/
theorem cyclic_fourier_adjoint_mul : (cyclicFourier n)ᴴ * cyclicFourier n = 1 := by
  have hstar : star (Real.sqrt (n : ℝ) : ℂ) = (Real.sqrt (n : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicFourier, Matrix.of_apply,
    star_mul, star_inv₀, hstar,
    star_cyclic_character, neg_neg, Matrix.one_apply]
  calc
    _ = (n : ℂ)⁻¹ * ∑ x : ZMod n, ZMod.stdAddChar (x * (i - j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, ← hs, mul_inv]
      ring
    _ = _ := by
      rw [sum_cyclic_character]
      by_cases h : i = j
      · simp [h, NeZero.ne (n : ℂ)]
      · simp [h, sub_ne_zero.mpr h]

/-- The normalized cyclic Fourier matrix is unitary. -/
theorem cyclic_fourier_mem_unitary : cyclicFourier n ∈ Matrix.unitaryGroup (ZMod n) ℂ :=
  Matrix.mem_unitaryGroup_iff'.2 cyclic_fourier_adjoint_mul

/-- The Fourier adjoint is also a right inverse. -/
theorem cyclic_fourier_mul_adjoint : cyclicFourier n * (cyclicFourier n)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.1 cyclic_fourier_mem_unitary

/-- The eigenvalue at frequency `k` for a circulant with generating column `c`,
using the positive-exponent transform and no normalization factor. -/
noncomputable def circulantEigenvalues (c : ZMod n → ℂ) (k : ZMod n) : ℂ :=
  ∑ d : ZMod n, c d * ZMod.stdAddChar (d * k)

/-- Applying a circulant to the Fourier columns scales each one by its own
positive-exponent Fourier coefficient. -/
theorem circulant_mul_cyclic_fourier (c : ZMod n → ℂ) :
    Matrix.circulant c * cyclicFourier n =
      cyclicFourier n * Matrix.diagonal (circulantEigenvalues c) := by
  ext x k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [Matrix.circulant_apply, cyclicFourier, Matrix.of_apply, circulantEigenvalues,
    Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ ?_
  intro j
  simp only [Equiv.subLeft_apply]
  rw [show -((j : ZMod n) * k) = -(x * k) + (x - j) * k by ring,
    AddChar.map_add_eq_mul]
  ring

/-- Unitary conjugation by the cyclic Fourier basis diagonalizes a circulant. -/
theorem cyclic_fourier_diagonalizes (c : ZMod n → ℂ) :
    (cyclicFourier n)ᴴ * Matrix.circulant c * cyclicFourier n =
      Matrix.diagonal (circulantEigenvalues c) := by
  rw [Matrix.mul_assoc, circulant_mul_cyclic_fourier, ← Matrix.mul_assoc,
    cyclic_fourier_adjoint_mul, one_mul]

/-- Every diagonal in Fourier coordinates is realized by a circulant. -/
theorem circulant_eigenvalues_surjective :
    Function.Surjective (circulantEigenvalues (n := n)) := by
  intro eigenvalues
  let dft := ZMod.dft (N := n) (E := ℂ)
  refine ⟨dft.symm (fun k => eigenvalues (-k)), funext fun k => ?_⟩
  have h := congrFun (dft.apply_symm_apply (fun k => eigenvalues (-k))) (-k)
  simpa [dft, ZMod.dft_apply, circulantEigenvalues, mul_comm] using h

/-- The addition-by-`a` permutation, sending the coordinate vector at `j`
to the coordinate vector at `j + a`. -/
def cyclicTranslation (a : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.circulant (Pi.single a 1)

omit [NeZero n] in
/-- The column at `j` of a translation has its single unit entry at `j + a`. -/
theorem cyclic_translation_apply (a i j : ZMod n) :
    cyclicTranslation a i j = if i = j + a then 1 else 0 := by
  simp [cyclicTranslation, Pi.single_apply, sub_eq_iff_eq_add, add_comm]

/-- Every circulant is a linear combination of cyclic translations,
with weights from its generating column. -/
theorem circulant_eq_sum_cyclic_translations (c : ZMod n → ℂ) :
    Matrix.circulant c = ∑ a : ZMod n, c a • cyclicTranslation a := by
  ext i j
  simp only [Matrix.circulant_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    cyclicTranslation, Pi.single_apply]
  simp [mul_ite]

/-- Addition by `a` is diagonal in the negative-exponent Fourier basis with
the positive phase `exp(2π i a k / n)` at frequency `k`. -/
theorem cyclic_translation_diagonalizes (a : ZMod n) :
    (cyclicFourier n)ᴴ * cyclicTranslation a * cyclicFourier n =
      Matrix.diagonal (fun k => ZMod.stdAddChar (a * k)) := by
  rw [cyclicTranslation, cyclic_fourier_diagonalizes]
  congr 1
  funext k
  simp [circulantEigenvalues, Pi.single_apply, Finset.sum_ite_eq']

end Qatlib.Foundations.CirculantMath.FourierDiag
