/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Plane.Reflections
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The orthogonal sum and the two signs off the amplification plane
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


theorem orthogonal (P : E →L[ℂ] E) (ψ y z : E) (hy : inside P ψ y)
    (hz : outside P ψ z) : inner ℂ y z = 0 := by
  obtain ⟨u,v,rfl⟩ := hy
  rw [inner_add_left,inner_smul_left,inner_smul_left,hz.1,hz.2,mul_zero,mul_zero,add_zero]

private theorem component (v x : E) :
    inner ℂ v x / inner ℂ v v * inner ℂ v v = inner ℂ v x := by
  by_cases h : v = 0
  · simp [h]
  · exact div_mul_cancel₀ _ (mt inner_self_eq_zero.mp h)

/-- The decomposition includes both zero-component cases. -/
theorem split (P : E →L[ℂ] E) (ψ x : E)
    (ho : inner ℂ (P ψ) (ψ - P ψ) = 0) :
    ∃ y z : E, inside P ψ y ∧ outside P ψ z ∧ x = y + z := by
  let g := P ψ
  let b := ψ - g
  let u := inner ℂ g x / inner ℂ g g
  let v := inner ℂ b x / inner ℂ b b
  let y := u • g + v • b
  have hg : inner ℂ g b = 0 := ho
  have hb : inner ℂ b g = 0 := inner_eq_zero_symm.mp ho
  refine ⟨y,x-y,⟨u,v,rfl⟩,⟨?_,?_⟩,by module⟩
  · change inner ℂ g (x - (u • g + v • b)) = 0
    rw [inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right,hg,
      mul_zero,add_zero,show u * inner ℂ g g = inner ℂ g x from component _ _,sub_self]
  · change inner ℂ b (x - (u • g + v • b)) = 0
    rw [inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right,hb,
      mul_zero,zero_add,show v * inner ℂ b b = inner ℂ b x from component _ _,sub_self]

variable [CompleteSpace E] {S : Set ℤ}

/-- Every vector splits into orthogonal invariant components. -/
theorem orthogonal_sum (hz : (0:ℤ) ∈ S) (basis : HilbertBasis S ℂ E)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool) (x : E) :
    let e := basis ⟨0,hz⟩
    let P := goodProjection basis χ
    let Q := step A e P
    ∃ y z : E, inside P (A e) y ∧ outside P (A e) z ∧ inner ℂ y z = 0 ∧ x = y + z ∧
      Q x = Q y + Q z ∧ inside P (A e) (Q y) ∧ outside P (A e) (Q z) ∧
      Q z = -(z-(2:ℂ) • P z) ∧ Q (Q z) = z ∧
      (z ≠ 0 → ∀ w : ℂ, Q z = w • z → w = 1 ∨ w = -1) := by
  intro e P Q
  have hd (u v) : inner ℂ (P u) v = inner ℂ u (P v) :=
    Submodule.inner_starProjection_left_eq_right _ _ _
  have hi (u) : P (P u) = P u :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  obtain ⟨_,ho,_⟩ := quantum_amplitude_amplification_theorem2_component_geometry hz basis A χ
  obtain ⟨y,z,hy,hz',hx⟩ := split P (A e) x ho
  obtain ⟨he,ho',hq⟩ := outside_action A e P z hz' hd hi
  refine ⟨y,z,hy,hz',orthogonal P _ _ _ hy hz',hx,?_,invariant hz basis A χ y hy,
    ho',he,hq,fun hn _ hw => outside_eigenvalue A e P z hz' hd hi hn hw⟩
  rw [hx]
  simpa only [one_smul] using
    quantum_amplitude_amplification_theorem2_step_combination A e P 1 1 y z

end Qatlib.Papers.AmpEstBrass00.MainResults.Plane
