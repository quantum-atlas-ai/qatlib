/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.CharacterSums.GaussMagnitude.FiniteField
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A quartic Gauss sum over the field of five elements

The character taking `2` to `I` distinguishes the two possible orientations of the frequency
ratio. The additive phase is the standard positive-sign character of the prime field. A second
example tests the trace construction in degree two and characteristic two.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped ComplexConjugate
open Qatlib.Foundations.CharacterSums.GaussMagnitude.FiniteField

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Values of the character sending the generator `2` of `(ZMod 5)ˣ` to `I`. -/
private noncomputable def quarticValue (x : ZMod 5) : ℂ :=
  match x.val with
  | 1 => 1
  | 2 => Complex.I
  | 3 => -Complex.I
  | 4 => -1
  | _ => 0

/-- A zero-extended multiplicative character of order four. -/
private noncomputable def quartic : MulChar (ZMod 5) ℂ where
  toFun := quarticValue
  map_one' := rfl
  map_mul' := by
    intro x y
    simp only [quarticValue, ZMod.val_mul]
    fin_cases x <;> fin_cases y <;> dsimp [ZMod.val] <;> norm_num
  map_nonunit' x hx := by
    have hx₀ : x = 0 := by simpa only [isUnit_iff_ne_zero, not_ne_iff] using hx
    rw [hx₀]
    rfl

/-- The quartic character differs from the trivial character at the generator. -/
private theorem quartic_ne_one : quartic ≠ 1 := by
  intro h
  have he := DFunLike.congr_fun h (2 : ZMod 5)
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide : (2 : ZMod 5) ≠ 0))] at he
  change Complex.I = 1 at he
  simpa using congrArg Complex.im he

local notation "ψ₅" => (ZMod.stdAddChar : AddChar (ZMod 5) ℂ)

/-- A nontrivial quartic Gauss sum at frequency two has Euclidean norm `√5`. -/
example : ‖gaussSumAt quartic ψ₅ 2‖ = Real.sqrt 5 := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    norm_gaussSumAt quartic_ne_one (ZMod.isPrimitive_stdAddChar 5) (by decide : (2 : ZMod 5) ≠ 0)

/-- The normalized frequency change from one to two gives `-I`, although the character
itself takes the value `I` at two. -/
example : normalizedGaussSumAt quartic ψ₅ 2 * conj (normalizedGaussSumAt quartic ψ₅ 1) =
    -Complex.I := by
  have hinv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  have hvalue : quartic ((2 : ZMod 5)⁻¹) = -Complex.I := congrArg quartic hinv
  simpa only [div_one, MulChar.inv_apply', hvalue] using
    normalizedGaussSumAt_mul_conj quartic_ne_one (ZMod.isPrimitive_stdAddChar 5)
      (by decide : (2 : ZMod 5) ≠ 0) (one_ne_zero : (1 : ZMod 5) ≠ 0)

/-- The principal character contributes four at frequency zero. -/
example : gaussSumAt (1 : MulChar (ZMod 5) ℂ) ψ₅ 0 = 4 := by
  simpa only [ZMod.card, Nat.cast_ofNat, show (5 : ℂ) - 1 = 4 by norm_num] using
    gaussSumAt_one_zero ψ₅

/-- At nonzero frequency the principal character contributes `-1`. -/
example : gaussSumAt (1 : MulChar (ZMod 5) ℂ) ψ₅ 2 = -1 :=
  gaussSumAt_one_of_ne_zero (ZMod.isPrimitive_stdAddChar 5) (by decide)

/-- The quartic character cancels exactly at zero frequency. -/
example : gaussSumAt quartic ψ₅ 0 = 0 := gaussSumAt_zero_of_ne_one quartic_ne_one ψ₅

/-- A trivial additive character also forces cancellation at frequency two. -/
example : gaussSumAt quartic (1 : AddChar (ZMod 5) ℂ) 2 = 0 :=
  (gaussSumAt_trivial_additive quartic 2).trans (gaussSumAt_zero_of_ne_one quartic_ne_one 1)

/-- Conjugation exchanges the inverse quartic character and the frequency `-2 = 3`. -/
example : conj (gaussSumAt quartic ψ₅ 2) = gaussSumAt quartic⁻¹ ψ₅ 3 := by
  have hfreq : -(2 : ZMod 5) = 3 := by decide
  simpa only [hfreq] using conj_gaussSumAt quartic ψ₅ 2

/-- Conjugate quartic characters at frequency two give the signed product `-5`. -/
example : gaussSumAt quartic ψ₅ 2 * gaussSumAt quartic⁻¹ ψ₅ 2 = -5 := by
  have h := gaussSumAt_mul_inverse quartic_ne_one (ZMod.isPrimitive_stdAddChar 5)
    (by decide : (2 : ZMod 5) ≠ 0)
  have hneg : quartic (-1) = -1 := rfl
  simpa [hneg, ZMod.card] using h

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
noncomputable local instance : Fintype (GaloisField 2 2) := Fintype.ofFinite _

/-- The trace character on the field of four elements gives `-1` for the principal
multiplicative character at frequency one. -/
example : gaussSumAt (1 : MulChar (GaloisField 2 2) ℂ) (traceAddChar (GaloisField 2 2)) 1 = -1 :=
  gaussSumAt_one_of_ne_zero (traceAddChar_isPrimitive (GaloisField 2 2)) one_ne_zero

#print axioms Qatlib.Foundations.CharacterSums.GaussMagnitude.FiniteField.norm_gaussSumAt
#print axioms Qatlib.Foundations.CharacterSums.GaussMagnitude.FiniteField.gaussSumAt_mul_inverse
#print axioms Qatlib.Foundations.CharacterSums.GaussMagnitude.FiniteField.normalizedGaussSumAt_mul_conj
#print axioms Qatlib.Foundations.CharacterSums.GaussMagnitude.FiniteField.traceAddChar_isPrimitive
