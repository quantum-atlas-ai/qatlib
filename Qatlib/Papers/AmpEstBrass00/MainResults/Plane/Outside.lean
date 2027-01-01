/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.Unitary
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Action of the amplitude iterate on the orthogonal complement
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Plane

open scoped Classical
open Real (sqrt pi)

open Real (sin cos)
open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore

variable {θ α φ ϕ : ℝ} {m : ℕ}


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem conjugate (A : E ≃ₗᵢ[ℂ] E) (e x : E) :
    A (zeroSign e (A.symm x)) = zeroSign (A e) x := by
  simp only [zeroSign,map_sub,map_smul,A.apply_symm_apply,A.inner_map_eq_flip]

/-- A column orthogonal to the two components of the prepared state. -/
def outside (P : E →L[ℂ] E) (ψ x : E) :=
  inner ℂ (P ψ) x = 0 ∧ inner ℂ (ψ - P ψ) x = 0

theorem prepared_orthogonal (P : E →L[ℂ] E) (ψ x : E) (h : outside P ψ x) :
    inner ℂ ψ x = 0 := by
  have hh := h.2
  rwa [inner_sub_left,h.1,sub_zero] at hh

theorem conjugate_fixes (A : E ≃ₗᵢ[ℂ] E) (e : E) (P : E →L[ℂ] E)
    (x : E) (h : outside P (A e) x) : A (zeroSign e (A.symm x)) = x := by
  rw [conjugate,zeroSign,prepared_orthogonal P _ _ h,mul_zero,zero_smul,sub_zero]

theorem preserves (P : E →L[ℂ] E) (ψ x : E) (h : outside P ψ x)
    (hd : ∀ u v, inner ℂ (P u) v = inner ℂ u (P v)) (hi : ∀ u, P (P u) = P u) :
    outside P ψ (x - (2:ℂ) • P x) := by
  have hg : inner ℂ (P ψ) (P x) = 0 := by rw [← hd,hi,h.1]
  have hb : inner ℂ (ψ - P ψ) (P x) = 0 := by
    rw [← hd,map_sub,hi,sub_self,inner_zero_left]
  constructor
  · rw [inner_sub_right,h.1,inner_smul_right,hg,mul_zero,sub_zero]
  · rw [inner_sub_right,h.2,inner_smul_right,hb,mul_zero,sub_zero]

/-- On the whole orthogonal complement Q acts as minus the marking
reflection and squares to the identity. -/
theorem outside_action (A : E ≃ₗᵢ[ℂ] E) (e : E) (P : E →L[ℂ] E)
    (x : E) (h : outside P (A e) x)
    (hd : ∀ u v, inner ℂ (P u) v = inner ℂ u (P v)) (hi : ∀ u, P (P u) = P u) :
    let Q := step A e P
    Q x = -(x-(2:ℂ) • P x) ∧ outside P (A e) (Q x) ∧ Q (Q x) = x := by
  intro Q
  have hf (y : E) (hy : outside P (A e) y) : Q y = -(y-(2:ℂ) • P y) := by
    rw [show Q = step A e P from rfl,step,
      conjugate_fixes A e P _ (preserves P _ _ hy hd hi)]
  have hq : outside P (A e) (Q x) := by
    rw [hf x h]
    have he := preserves P _ _ h hd hi
    constructor <;> rw [inner_neg_right] <;> simp only [he.1,he.2,neg_zero]
  refine ⟨hf x h,hq,?_⟩
  rw [hf _ hq,hf x h,map_neg,map_sub,map_smul,hi]
  module

theorem outside_eigenvalue (A : E ≃ₗᵢ[ℂ] E) (e : E) (P : E →L[ℂ] E)
    (x : E) (h : outside P (A e) x)
    (hd : ∀ u v, inner ℂ (P u) v = inner ℂ u (P v)) (hi : ∀ u, P (P u) = P u)
    (hx : x ≠ 0) {z : ℂ} (he : step A e P x = z • x) :
    z = 1 ∨ z = -1 := by
  have hl := quantum_amplitude_amplification_theorem2_step_combination A e P z 0 x x
  simp only [zero_smul,add_zero] at hl
  have hm := (outside_action A e P x h hd hi).2.2
  rw [he,hl,he,smul_smul] at hm
  have hs : (z*z-1) • x = 0 := by rw [sub_smul,hm,one_smul,sub_self]
  have hz := (smul_eq_zero.mp hs).resolve_right hx
  rw [show z*z-1 = (z-1)*(z+1) by ring] at hz
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

end Qatlib.Papers.AmpEstBrass00.MainResults.Plane
