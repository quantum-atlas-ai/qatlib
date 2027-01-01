/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Plane.Outside
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two reflections and the invariant amplification plane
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

variable [CompleteSpace E] {S : Set ℤ}

/-- Membership in the span of the unnormalized good and bad components. -/
def inside (P : E →L[ℂ] E) (ψ x : E) :=
  ∃ u v : ℂ, x = u • P ψ + v • (ψ - P ψ)

theorem invariant (hz : (0:ℤ) ∈ S) (basis : HilbertBasis S ℂ E)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool) (x : E) :
    let e := basis ⟨0,hz⟩
    let P := goodProjection basis χ
    inside P (A e) x → inside P (A e) (step A e P x) := by
  intro e P h
  rcases h with ⟨u,v,rfl⟩
  let g := P (A e)
  let b := A e-g
  let a := ((‖g‖^2:ℝ):ℂ)
  obtain ⟨hg,hb⟩ := quantum_amplitude_amplification_theorem2_component_actions hz basis A χ
  refine ⟨u*(1-2*a)+v*(2*(1-a)),v*(1-2*a)-u*(2*a),?_⟩
  rw [quantum_amplitude_amplification_theorem2_step_combination]
  dsimp only [a,b,g,e,P] at *
  rw [hg,hb]
  module

/-- The rank-one reflection in Equation (2) acts with a minus sign on b. -/
def badReflection (b : E) (a : ℝ) (x : E) :=
  x - ((2:ℂ) / (1-(a:ℂ)) * inner ℂ b x) • b

omit [CompleteSpace E] in
theorem flip_bad (g b : E) (a : ℝ) (ha : a < 1)
    (ho : inner ℂ g b = 0) (hb : ‖b‖^2 = 1-a) (u v : ℂ) :
    badReflection b a (u • g + v • b) = u • g - v • b := by
  have hbg : inner ℂ b g = 0 := inner_eq_zero_symm.mp ho
  have hn : 1-(a:ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ha.ne'
  have hi : inner ℂ b b = 1-(a:ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    change (↑‖b‖ : ℂ)^2 = 1-(a:ℂ)
    rw [← Complex.ofReal_pow,hb,Complex.ofReal_sub,Complex.ofReal_one]
  have he : (2:ℂ) / (1-(a:ℂ)) * (v * (1-(a:ℂ))) = 2*v := by field_simp
  rw [badReflection,inner_add_right,inner_smul_right,inner_smul_right,hbg,
    mul_zero,zero_add,hi,he]
  module

theorem two_reflections (hz : (0:ℤ) ∈ S) (basis : HilbertBasis S ℂ E)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool) (x : E) :
    let e := basis ⟨0,hz⟩
    let P := goodProjection basis χ
    let ψ := A e
    let a := ‖P ψ‖ ^ 2
    a < 1 → inside P ψ x →
      step A e P x = zeroSign ψ (badReflection (ψ - P ψ) a x) := by
  intro e P ψ a h hmem
  obtain ⟨_,ho,hb⟩ := quantum_amplitude_amplification_theorem2_component_geometry hz basis A χ
  rcases hmem with ⟨u,v,rfl⟩
  rw [flip_bad _ _ _ h ho hb,step,conjugate]
  have hx : P (u • P ψ + v • (ψ - P ψ)) = u • P ψ :=
    quantum_amplitude_amplification_theorem2_projection_combination basis χ ψ u v
  rw [hx,show u • P ψ + v • (ψ - P ψ) - (2:ℂ) • u • P ψ =
      -(u • P ψ - v • (ψ - P ψ)) by module]
  change -zeroSign ψ _ = _
  simp only [zeroSign,inner_neg_right,mul_neg,neg_smul]
  module

end Qatlib.Papers.AmpEstBrass00.MainResults.Plane
