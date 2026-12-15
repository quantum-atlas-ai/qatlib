/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Algebra.FiniteGroupAlg.RegularFourier.ConvolutionMatrix
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# The normalized finite Abelian Fourier matrix

Rows are indexed by an enumeration of all complex additive characters. The
positive-exponent convention gives the shift by `g` the eigenvalue `χ g`.
The normalization is the inverse square root of the group order. Cyclic
indices and bit strings give the discrete Fourier and Walsh–Hadamard instances.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.FiniteGroupAlg.RegularFourier

open Matrix
open scoped Matrix ComplexConjugate

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Negating a group argument conjugates the value of a complex character. -/
theorem char_neg_eq_star (χ : AddChar G ℂ) (x : G) : χ (-x) = star (χ x) := by
  exact AddChar.map_neg_eq_conj χ x

omit [DecidableEq G] in
/-- The inner product of two character rows is the group order on the diagonal and zero otherwise. -/
theorem sum_char_mul_star (χ ψ : AddChar G ℂ) :
    (∑ x, χ x * star (ψ x)) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  classical
  simpa only [AddChar.sub_apply, char_neg_eq_star, sub_eq_zero] using (χ - ψ).sum_eq_ite

/-- The inner product of two character-table columns is the group order on the diagonal. -/
theorem sum_star_char_mul (x y : G) :
    (∑ χ : AddChar G ℂ, star (χ x) * χ y) =
      if x = y then (Fintype.card G : ℂ) else 0 := by
  have h := AddChar.sum_apply_eq_ite (y - x)
  simp only [sub_eq_zero, eq_comm (a := y)] at h
  simpa only [sub_eq_add_neg, AddChar.map_add_eq_mul, char_neg_eq_star, mul_comm] using h

/-- The scalar that normalizes each row and column of the character table. -/
noncomputable def fourierScale (G : Type*) [Fintype G] : ℂ :=
  (Real.sqrt (Fintype.card G) : ℂ)⁻¹

omit [DecidableEq G] in
/-- The square of the Fourier normalization cancels the group order. -/
theorem fourierScale_sq_card :
    fourierScale G * fourierScale G * (Fintype.card G : ℂ) = 1 := by
  have h : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hsq : (Real.sqrt (Fintype.card G) : ℂ) ^ 2 = Fintype.card G := by
    exact_mod_cast Real.sq_sqrt h.le
  unfold fourierScale
  rw [← mul_inv, ← pow_two, hsq, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The character table multiplied by the inverse square root of the group order. -/
noncomputable def fourierMatrix (e : I ≃ AddChar G ℂ) : Matrix I G ℂ :=
  fun i x => fourierScale G * e i x

omit [DecidableEq G] in
/-- The Fourier matrix has orthonormal rows. -/
theorem fourierMatrix_mul_adjoint [DecidableEq I] (e : I ≃ AddChar G ℂ) :
    fourierMatrix e * (fourierMatrix e)ᴴ = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = (fourierScale G * fourierScale G) * ∑ x, e i x * star (e j x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [conjTranspose_apply, fourierMatrix, star_mul]
      have hs : star (fourierScale G) = fourierScale G := by simp [fourierScale]
      rw [hs]
      ring
    _ = _ := by
      simp only [sum_char_mul_star, e.apply_eq_iff_eq]
      split_ifs <;> simp [fourierScale_sq_card (G := G)]

/-- The Fourier matrix has orthonormal columns and its adjoint is its inverse. -/
theorem fourierMatrix_adjoint_mul [Fintype I] (e : I ≃ AddChar G ℂ) :
    (fourierMatrix e)ᴴ * fourierMatrix e = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = (fourierScale G * fourierScale G) * ∑ i, star (e i x) * e i y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [conjTranspose_apply, fourierMatrix, star_mul]
      have hs : star (fourierScale G) = fourierScale G := by simp [fourierScale]
      rw [hs]
      ring
    _ = _ := by
      rw [Equiv.sum_comp e (fun χ => star (χ x) * χ y), sum_star_char_mul]
      split_ifs <;> simp [fourierScale_sq_card (G := G)]

/-- The normalized transform preserves the Euclidean norm on complex amplitudes. -/
theorem fourierMatrix_preserves_norm [Fintype I] (e : I ≃ AddChar G ℂ)
    (v : EuclideanSpace ℂ G) :
    ‖(WithLp.toLp 2 (fourierMatrix e *ᵥ WithLp.ofLp v) : EuclideanSpace ℂ I)‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm (_ *ᵥ _), Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, fourierMatrix_adjoint_mul, Matrix.one_mulVec, dotProduct_comm]

/-- The eigenvalue of convolution by `f` at character `χ` in the positive-exponent convention. -/
noncomputable def spectrum (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x, f x * χ x

/-- Fourier conjugation turns the shift by `g` into multiplication by the character values at `g`. -/
theorem fourierMatrix_mul_shift [Fintype I] [DecidableEq I] (e : I ≃ AddChar G ℂ) (g : G) :
    fourierMatrix e * shiftMatrix g =
      diagonal (fun i => e i g) * fourierMatrix e := by
  ext i y
  rw [diagonal_mul]
  change (∑ x, fourierMatrix e i x * shiftMatrix g x y) = e i g * fourierMatrix e i y
  simp [shiftMatrix, fourierMatrix, mul_ite, AddChar.map_add_eq_mul]
  ring

/-- The normalized Fourier matrix conjugates a convolution matrix to its diagonal spectrum. -/
theorem fourierMatrix_diagonalizes [DecidableEq I] (e : I ≃ AddChar G ℂ) (f : G → ℂ) :
    fourierMatrix e * convolutionMatrix f * (fourierMatrix e)ᴴ =
      diagonal (fun i => spectrum f (e i)) := by
  let _ : Fintype I := Fintype.ofEquiv (AddChar G ℂ) e.symm
  have h : fourierMatrix e * convolutionMatrix f =
      diagonal (fun i => spectrum f (e i)) * fourierMatrix e := by
    rw [convolutionMatrix_eq_sum_shiftMatrix, Matrix.mul_sum]
    simp_rw [Matrix.mul_smul, fourierMatrix_mul_shift]
    ext i j
    simp only [diagonal_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      spectrum, Finset.sum_mul, mul_assoc]
  rw [h, Matrix.mul_assoc, fourierMatrix_mul_adjoint, mul_one]

/-- The positive-exponent spectrum has an inverse with normalization `1 / |G|`. -/
noncomputable def inverseSpectrum (h : AddChar G ℂ → ℂ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ χ, h χ * χ (-x)

omit [DecidableEq G] in
/-- Every character-indexed spectrum is realized by its inverse Fourier coefficients. -/
theorem spectrum_inverseSpectrum (h : AddChar G ℂ → ℂ) (χ : AddChar G ℂ) :
    spectrum (inverseSpectrum h) χ = h χ := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ x, ∑ ψ, h ψ * (χ x * star (ψ x)) := by
      unfold spectrum inverseSpectrum
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro ψ _
      rw [char_neg_eq_star]
      ring
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ ψ, h ψ * ∑ x, χ x * star (ψ x) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [sum_char_mul_star, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [mul_comm (h χ), ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The cyclic frequency `k` is the standard character evaluated at `k * x`. -/
noncomputable def cyclicCharacter (N : ℕ) [NeZero N] (k : ZMod N) : AddChar (ZMod N) ℂ :=
  (ZMod.stdAddChar (N := N)).compAddMonoidHom
    { toFun := fun x => k * x
      map_zero' := mul_zero k
      map_add' := mul_add k }

/-- Cyclic frequencies enumerate all characters of the positive-order cyclic group. -/
noncomputable def cyclicFrequencies (N : ℕ) [NeZero N] : ZMod N ≃ AddChar (ZMod N) ℂ := by
  apply Equiv.ofBijective (cyclicCharacter N)
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  refine ⟨fun k l h => ?_, rfl⟩
  have hh := DFunLike.congr_fun h (1 : ZMod N)
  apply ZMod.injective_stdAddChar
  simpa [cyclicCharacter] using hh

/-- A bit-string character pairs two strings by their dot product modulo two. -/
noncomputable def booleanCharacter (n : ℕ) (k : Fin n → ZMod 2) :
    AddChar (Fin n → ZMod 2) ℂ :=
  (ZMod.stdAddChar (N := 2)).compAddMonoidHom
    { toFun := fun x => ∑ i, k i * x i
      map_zero' := by simp
      map_add' := by simp [mul_add, Finset.sum_add_distrib] }

/-- Bit-string frequencies enumerate all Walsh characters, as seen by testing each coordinate. -/
noncomputable def booleanFrequencies (n : ℕ) : (Fin n → ZMod 2) ≃ AddChar (Fin n → ZMod 2) ℂ := by
  apply Equiv.ofBijective (booleanCharacter n)
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  refine ⟨fun k l h => funext fun i => ?_, rfl⟩
  have hh := DFunLike.congr_fun h (fun j : Fin n => if j = i then (1 : ZMod 2) else 0)
  apply ZMod.injective_stdAddChar
  simpa [booleanCharacter, mul_ite] using hh

end Qatlib.Foundations.FiniteGroupAlg.RegularFourier
