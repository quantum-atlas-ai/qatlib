/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CssCodeCS96.Construction.CharacterQuotient
public import Qatlib.Papers.CssCodeCS96.Construction.NestedRate
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Character basis of the nested CSS codespace

[Calderbank and Shor, Section III](https://arxiv.org/abs/quant-ph/9512032v2)
construct a state for each coset of the dual of the larger code in the
dual of the smaller code. These states span the codespace of the actual
nested CSS checks.
-/

set_option autoImplicit false

namespace Qatlib.Papers.CssCodeCS96.Construction

open Qatlib.Concepts.ErrorCorrection.CssBuild
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Papers.CssCodeCS96.Correction
open scoped Classical Matrix InnerProductSpace

variable {n : ℕ} {κ : Type*} [Fintype κ]

/-- The actual Equation (2) family, interpreted as vectors of the nested CSS codespace. -/
noncomputable def codeCharState (C₁ : ClCode (Fin n) κ)
    (C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C₂] (h : C₂ ≤ codeWords C₁)
    (q : CharacterQuotient (codeWords C₁) C₂) : cssCodespace (nestedCss C₁ C₂ h) :=
  ⟨quotientState (codeWords C₁) C₂ q, nested_character_mem C₁ C₂ h q.out q.out.property⟩

/-- The normalized Equation (2) vectors indexed by the actual quotient span the whole codespace. -/
theorem code_character_span (C₁ : ClCode (Fin n) κ)
    (C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C₂] (h : C₂ ≤ codeWords C₁) :
    Submodule.span ℂ (Set.range (codeCharState C₁ C₂ h)) = ⊤ := by
  let Q := CharacterQuotient (codeWords C₁) C₂
  let : Fintype Q := Fintype.ofFinite _
  let v : Q → EuclideanSpace ℂ (Fin n → ZMod 2) :=
    fun q => WithLp.toLp 2 (quotientState (codeWords C₁) C₂ q)
  have hv : Orthonormal ℂ v := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    rw [show ⟪v i, v j⟫_ℂ = dotProduct (quotientState (codeWords C₁) C₂ j)
      (star (quotientState (codeWords C₁) C₂ i)) from EuclideanSpace.inner_toLp_toLp ..]
    simp only [dotProduct, Pi.star_apply, mul_comm]
    exact quotient_state_inner _ _ _ _
  have hv' := hv.linearIndependent.map'
      (WithLp.linearEquiv 2 ℂ ((Fin n → ZMod 2) → ℂ)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℂ ((Fin n → ZMod 2) → ℂ)).injective)
  have hli : LinearIndependent ℂ (codeCharState C₁ C₂ h) := by
    apply LinearIndependent.of_comp (cssCodespace (nestedCss C₁ C₂ h)).subtype
    exact hv'
  apply hli.span_eq_top_of_card_eq_finrank'
  rw [← Nat.card_eq_fintype_card, character_quotient_card _ _ h,
    (nested_code_qubits C₁ C₂ h).2.2]
  rfl

end Qatlib.Papers.CssCodeCS96.Construction
