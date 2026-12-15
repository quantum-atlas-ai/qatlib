/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.GaussSum

import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Magnitudes and frequency changes of finite-field Gauss sums

We use complex-valued characters on a finite field. Multiplicative characters are extended
by zero, including the trivial multiplicative character. The additive term at frequency `t`
is `ψ (t * x)` with no conjugation. Consequently a frequency change contributes the
inverse multiplicative character. The complex Euclidean norm is `√q` when both characters
in the sum are nontrivial. The standard additive character on a prime field, and its pullback
along the absolute trace on an extension field, both yield primitive additive characters.
These identities do not evaluate the phase at frequency one or estimate sums over subgroups.
-/

open scoped ComplexConjugate

namespace Qatlib.Foundations.CharacterSums.GaussMagnitude.FiniteField

open AddChar

noncomputable section

@[expose]
public section

variable {F : Type*} [Field F] [Fintype F]

/-- The Gauss sum at frequency `t` uses the additive factor `ψ (t * x)`.
The term at zero vanishes by the convention for multiplicative characters. -/
def gaussSumAt (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (t : F) : ℂ :=
  gaussSum χ (ψ.mulShift t)

/-- The frequency form of the Gauss sum is the sum of the zero-extended products. -/
theorem gaussSumAt_eq_sum (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (t : F) :
    gaussSumAt χ ψ t = ∑ x : F, χ x * ψ (t * x) := rfl

/-- At zero frequency the trivial multiplicative character contributes once per nonzero
field element. -/
theorem gaussSumAt_one_zero (ψ : AddChar F ℂ) :
    gaussSumAt (1 : MulChar F ℂ) ψ 0 = (Fintype.card F : ℂ) - 1 := by
  simp only [gaussSumAt, mulShift_zero, gaussSum_one_one, Nat.card_units,
    Nat.card_eq_fintype_card, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- At zero frequency a nontrivial multiplicative character sums to zero. -/
theorem gaussSumAt_zero_of_ne_one {χ : MulChar F ℂ} (hχ : χ ≠ 1) (ψ : AddChar F ℂ) :
    gaussSumAt χ ψ 0 = 0 := by
  rw [gaussSumAt, mulShift_zero, gaussSum_one_right hχ]

/-- A trivial base additive character gives the zero-frequency sum at every frequency. -/
theorem gaussSumAt_trivial_additive (χ : MulChar F ℂ) (t : F) :
    gaussSumAt χ (1 : AddChar F ℂ) t = gaussSumAt χ (1 : AddChar F ℂ) 0 := by
  simp [gaussSumAt, show (1 : AddChar F ℂ).mulShift t = 1 by ext; simp]

/-- At a nonzero frequency the trivial multiplicative character gives `-1` for a
primitive base additive character. The missing term at zero accounts for this value. -/
theorem gaussSumAt_one_of_ne_zero {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {t : F}
    (ht : t ≠ 0) : gaussSumAt (1 : MulChar F ℂ) ψ t = -1 :=
  gaussSum_one_left (hψ ht)

/-- Conjugation inverts the multiplicative character and negates the additive frequency. -/
theorem conj_gaussSumAt (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (t : F) :
    conj (gaussSumAt χ ψ t) = gaussSumAt χ⁻¹ ψ (-t) := by
  change star (gaussSum χ (ψ.mulShift t)) = _
  rw [star_gaussSum_eq, inv_mulShift, mulShift_mulShift, mul_neg_one, gaussSumAt]

/-- Scaling the frequency by a unit multiplies the Gauss sum by the inverse character
of that unit. This includes the case where the original frequency is zero. -/
theorem gaussSumAt_scale (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (t : F) (a : Fˣ) :
    gaussSumAt χ ψ (t * a) = χ⁻¹ a * gaussSumAt χ ψ t := by
  simpa only [gaussSumAt, mulShift_mulShift] using gaussSum_mulShift_eq χ (ψ.mulShift t) a

/-- For nontrivial characters the Gauss sum times its complex conjugate is the field size. -/
theorem gaussSumAt_mul_conj {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) {t : F} (ht : t ≠ 0) :
    gaussSumAt χ ψ t * conj (gaussSumAt χ ψ t) = Fintype.card F := by
  change gaussSum χ (ψ.mulShift t) * star (gaussSum χ (ψ.mulShift t)) = _
  rw [star_gaussSum_eq]
  exact gaussSum_mul_gaussSum_eq_card hχ (IsPrimitive.of_ne_one (hψ ht))

/-- The product for inverse multiplicative characters at the same nonzero frequency
is the field size times the value of the character at `-1`. -/
theorem gaussSumAt_mul_inverse {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) {t : F} (ht : t ≠ 0) :
    gaussSumAt χ ψ t * gaussSumAt χ⁻¹ ψ t = χ (-1) * Fintype.card F := by
  have h : gaussSumAt χ⁻¹ ψ t = χ (-1) * conj (gaussSumAt χ ψ t) := by
    change gaussSum χ⁻¹ (ψ.mulShift t) = χ (-1) * star (gaussSum χ (ψ.mulShift t))
    rw [star_gaussSum_eq]
    simpa only [MulChar.inv_apply', inv_neg_one] using
      (mul_gaussSum_inv_eq_gaussSum χ⁻¹ (ψ.mulShift t)).symm
  calc
    gaussSumAt χ ψ t * gaussSumAt χ⁻¹ ψ t =
        χ (-1) * (gaussSumAt χ ψ t * conj (gaussSumAt χ ψ t)) := by rw [h, mul_left_comm]
    _ = χ (-1) * Fintype.card F := by rw [gaussSumAt_mul_conj hχ hψ ht]

/-- The Euclidean norm of the complex Gauss sum is the square root of the field size
for a nontrivial multiplicative character and a nontrivial shifted additive character. -/
theorem norm_gaussSumAt {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) {t : F} (ht : t ≠ 0) :
    ‖gaussSumAt χ ψ t‖ = Real.sqrt (Fintype.card F : ℝ) := by
  have h := congrArg Complex.re (gaussSumAt_mul_conj hχ hψ ht)
  rw [Complex.mul_conj'] at h
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.natCast_re] at h
  rw [← Real.sqrt_sq (norm_nonneg _), h]

/-- Normalize by the positive square root of the field size. -/
def normalizedGaussSumAt (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (t : F) : ℂ :=
  gaussSumAt χ ψ t / (Real.sqrt (Fintype.card F : ℝ) : ℂ)

/-- The normalized Gauss sum has unit norm in the nontrivial case. -/
theorem norm_normalizedGaussSumAt {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) {t : F} (ht : t ≠ 0) : ‖normalizedGaussSumAt χ ψ t‖ = 1 := by
  have hq : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [normalizedGaussSumAt, norm_div, norm_gaussSumAt hχ hψ ht, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_self (Real.sqrt_ne_zero'.mpr hq)]

/-- The normalized sum at `z` times the conjugate of the normalized sum at `t` is
the inverse multiplicative character at `z / t` for nonzero `z` and `t`.
Using the inverse character in the summand gives the original character on the right. -/
theorem normalizedGaussSumAt_mul_conj {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) {z t : F} (hz : z ≠ 0) (ht : t ≠ 0) :
    normalizedGaussSumAt χ ψ z * conj (normalizedGaussSumAt χ ψ t) = χ⁻¹ (z / t) := by
  let a : Fˣ := Units.mk0 (z / t) (div_ne_zero hz ht)
  have htz : t * (a : F) = z := by
    change t * (z / t) = z
    rw [mul_comm, div_mul_cancel₀ _ ht]
  have hscale : normalizedGaussSumAt χ ψ z = χ⁻¹ (z / t) * normalizedGaussSumAt χ ψ t := by
    have hshift := gaussSumAt_scale χ ψ t a
    rw [htz] at hshift
    simpa only [normalizedGaussSumAt, mul_div_assoc, show (a : F) = z / t from rfl] using congrArg
      (fun w : ℂ ↦ w / (Real.sqrt (Fintype.card F : ℝ) : ℂ)) hshift
  rw [hscale, mul_assoc, Complex.mul_conj', norm_normalizedGaussSumAt hχ hψ ht]
  simp

end
end

noncomputable section

@[expose]
public section

/-- The standard positive-sign additive character of a finite field, obtained by composing
the absolute trace with the standard additive character of its prime field. -/
def traceAddChar (F : Type*) [Field F] [Finite F] : AddChar F ℂ :=
  letI := ZMod.algebra F (ringChar F)
  letI : NeZero (ringChar F) := ⟨(CharP.char_is_prime F _).ne_zero⟩
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom

/-- The absolute trace is nondegenerate, so its pullback of the standard prime-field
character is primitive even when the extension degree is divisible by the characteristic. -/
theorem traceAddChar_isPrimitive (F : Type*) [Field F] [Finite F] :
    (traceAddChar F).IsPrimitive := by
  let := ZMod.algebra F (ringChar F)
  let : NeZero (ringChar F) := ⟨(CharP.char_is_prime F _).ne_zero⟩
  apply IsPrimitive.of_ne_one
  obtain ⟨x, hx⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero : (1 : F) ≠ 0)
  rw [one_mul] at hx
  refine AddChar.ne_one_iff.mpr ⟨x, ?_⟩
  change ZMod.stdAddChar (Algebra.trace (ZMod (ringChar F)) F x) ≠ 1
  rw [← (ZMod.stdAddChar (N := ringChar F)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.ne hx

end
end

end Qatlib.Foundations.CharacterSums.GaussMagnitude.FiniteField
