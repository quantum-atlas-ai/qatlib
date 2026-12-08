/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CssCodeCS96.Correction.CharacterBasis
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-!
# Number of character labels of a nested CSS code

[Calderbank and Shor](https://arxiv.org/abs/quant-ph/9512032v2),
Section III, index their states in Equation (2) by cosets of the
larger code's dual in the smaller code's dual. The binary pairing
and the dimension of this quotient give the number of labels.
-/

set_option autoImplicit false

namespace Qatlib.Papers.CssCodeCS96.Construction

open Qatlib.Papers.CssCodeCS96.Correction
open Qatlib.Concepts.CodingDecoding.CssTesters
open scoped Matrix
open scoped Classical

variable {n : ℕ}

/-- The standard dot pairing on binary words, viewed as a bilinear form. -/
def wordPairing (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  dotProductBilin (ZMod 2) (ZMod 2)

/-- Testing with a singleton coordinate shows that the binary dot pairing is nondegenerate. -/
theorem word_pairing_nondegenerate (n : ℕ) : (wordPairing n).Nondegenerate := by
  classical
  constructor
  · intro v hv
    funext i
    have h := hv (Pi.single i 1)
    change v ⬝ᵥ Pi.single i 1 = 0 at h
    simpa only [dotProduct_single_one, Pi.zero_apply] using h
  · intro v hv
    funext i
    have h := hv (Pi.single i 1)
    change Pi.single i 1 ⬝ᵥ v = 0 at h
    simpa only [single_one_dotProduct, Pi.zero_apply] using h

/-- The paper's dual code has dimension equal to the ambient length minus the code dimension. -/
theorem classical_dual_finrank (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (classicalDual C) = n - Module.finrank (ZMod 2) C := by
  change Module.finrank (ZMod 2) ((wordPairing n).orthogonal C) = _
  rw [LinearMap.BilinForm.finrank_orthogonal (word_pairing_nondegenerate n),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The exact source index type is (C₂^\perp/C₁^\perp). -/
abbrev CharacterQuotient (C₁ C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  classicalDual C₂ ⧸ (classicalDual C₁).comap (classicalDual C₂).subtype

/-- The original character quotient has one label for each logical basis state. -/
theorem character_quotient_card (C₁ C₂ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (h : C₂ ≤ C₁) :
    Nat.card (CharacterQuotient C₁ C₂) =
      2 ^ (Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂) := by
  classical
  let W := (classicalDual C₁).comap (classicalDual C₂).subtype
  let K := CharacterQuotient C₁ C₂
  let : Fintype K := Fintype.ofFinite _
  have hW : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (classicalDual C₁) :=
    (Submodule.comapSubtypeEquivOfLe (classicalDual_anti h)).finrank_eq
  have hk : Module.finrank (ZMod 2) K + Module.finrank (ZMod 2) W =
      Module.finrank (ZMod 2) (classicalDual C₂) := W.finrank_quotient_add_finrank
  have h₁ : Module.finrank (ZMod 2) C₁ ≤ n := by
    simpa using C₁.finrank_le
  have h₂ : Module.finrank (ZMod 2) C₂ ≤ n := by
    simpa using C₂.finrank_le
  have hd : Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂ := by
    rw [hW, classical_dual_finrank, classical_dual_finrank] at hk
    omega
  change Nat.card K = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hd]

/-- The Equation (2) code state of a source quotient label, using its canonical choice
of representative. The inner product formula below verifies independence of this choice. -/
noncomputable def quotientState (C₁ C₂ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (q : CharacterQuotient C₁ C₂) : (Fin n → ZMod 2) → ℂ :=
  charState C₁ q.out

/-- Quotient equality is exactly the condition for the two source labels to have the
same character on the larger code. -/
theorem character_label_eq (C₁ C₂ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (u v : classicalDual C₂) :
    (Submodule.Quotient.mk u : CharacterQuotient C₁ C₂) = Submodule.Quotient.mk v ↔
      (u : Fin n → ZMod 2) + v ∈ classicalDual C₁ := by
  rw [Submodule.Quotient.eq]
  change (u : Fin n → ZMod 2) - v ∈ classicalDual C₁ ↔ _
  have h : -(v : Fin n → ZMod 2) = v := by
    symm
    apply eq_neg_of_add_eq_zero_left
    exact binary_add_self _
  rw [sub_eq_add_neg, h]

/-- Using any representative of a quotient label gives the very same amplitude vector. -/
theorem quotient_state_mk (C₁ C₂ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (w : classicalDual C₂) :
    quotientState C₁ C₂ (Submodule.Quotient.mk w) = charState C₁ w := by
  classical
  let q : CharacterQuotient C₁ C₂ := Submodule.Quotient.mk w
  have hq : (Submodule.Quotient.mk q.out : CharacterQuotient C₁ C₂) =
      Submodule.Quotient.mk w := Quotient.out_eq q
  have hd := (character_label_eq C₁ C₂ q.out w).mp hq
  funext x
  by_cases hx : x ∈ C₁
  · have hd' := (mem_classicalDual.mp hd) x hx
    rw [bitDot_add_right] at hd'
    have heq := eq_neg_of_add_eq_zero_left hd'
    have hneg : -(bitDot x (w : Fin n → ZMod 2)) = bitDot x w := by
      rcases binary_eq_zero_or_one (bitDot x w) with h | h <;> rw [h] <;> decide
    rw [hneg] at heq
    change charState C₁ q.out x = _
    simp only [charState, ite_eq_left hx, heq]
  · exact (charState_eq_zero_of_notMem hx).trans (charState_eq_zero_of_notMem hx).symm

/-- Distinct quotient labels give orthogonal vectors, and every label has unit norm. -/
theorem quotient_state_inner (C₁ C₂ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (q r : CharacterQuotient C₁ C₂) :
    ampInner (quotientState C₁ C₂ q) (quotientState C₁ C₂ r) =
      if q = r then 1 else 0 := by
  classical
  rw [quotientState, quotientState, charState_inner]
  have h := (character_label_eq C₁ C₂ q.out r.out).symm
  rw [show (Submodule.Quotient.mk q.out : CharacterQuotient C₁ C₂) = q from Quotient.out_eq q,
      show (Submodule.Quotient.mk r.out : CharacterQuotient C₁ C₂) = r from Quotient.out_eq r] at h
  simp only [h]

end Qatlib.Papers.CssCodeCS96.Construction
