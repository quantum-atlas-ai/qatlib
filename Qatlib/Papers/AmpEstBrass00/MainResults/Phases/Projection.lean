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
# Cancellation of the bad component on the actual prepared space
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Phases

open scoped Classical
open Real (sqrt pi)

open Real (sin cos)
open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore

variable {θ α φ ϕ : ℝ} {m : ℕ}


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {S : Set ℤ}

theorem coefficient (ht : sin θ ≠ 0) (he : cancel θ α φ ϕ) :
    ((sin α / sin θ:ℝ):ℂ) * (phase ϕ * (1-phase φ) * (sin θ:ℂ)^2) =
    ((cos α / cos θ:ℝ):ℂ) * ((1-phase φ)*(sin θ:ℂ)^2 + phase φ) := by
  rw [Complex.ofReal_div,Complex.ofReal_div]
  have hn : (sin θ:ℂ) ≠ 0 := by exact_mod_cast ht
  unfold cancel at he
  rw [mul_comm ((cos α:ℂ)/(cos θ:ℂ)),← he]
  field_simp

/-- Condition (11) forces the marked projection to fix the final vector. -/
theorem marked_only (basis : HilbertBasis S ℂ E) (i : S)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool) (ht : sin θ ≠ 0)
    (h₁ : 0 < φ) (h₂ : φ < 2*pi) (h₃ : 0 ≤ ϕ) (h₄ : ϕ < 2*pi)
    (he : cancel θ α φ ϕ)
    (ha : sin θ ^ 2 = ‖goodProjection basis χ (A (basis i))‖^2)
    (hp : 0 < sin θ ^ 2) (hu : sin θ ^ 2 < 1) :
    let ψ := A (basis i)
    let P := goodProjection basis χ
    let G := amplitudeEstimationGoodSubspace basis (fun i => χ i.val)
    let v := ((sin α / sin θ:ℝ):ℂ) • P ψ +
      ((cos α / cos θ:ℝ):ℂ) • (ψ - P ψ)
    let Q := amplitudeEstimationPhaseIterate A (basis i) G φ ϕ
    P (Q v) = Q v := by
  intro ψ P G v Q
  have hψ : ‖ψ‖ = 1 := (A.norm_map _).trans (basis.orthonormal.1 i)
  have hproj : P (P ψ) = P ψ :=
    (zoo_amplitude_estimation_general_phase_action_projection G ψ hψ).1
  obtain ⟨hg,hb⟩ := zoo_amplitude_estimation_general_phase_action S E basis i A
    (fun j => χ j.val) φ ϕ h₁.le h₂ h₃ h₄ (ha ▸ hp) (ha ▸ hu)
  change Q (P ψ) = (phase ϕ * ((1-phase φ) * (‖P ψ‖^2:ℝ) - 1)) • P ψ +
    (phase ϕ*(1-phase φ)*(‖P ψ‖^2:ℝ)) • (ψ-P ψ) at hg
  change Q (ψ-P ψ) = ((1-phase φ)*(1-(‖P ψ‖^2:ℝ))) • P ψ -
    ((1-phase φ)*(‖P ψ‖^2:ℝ)+phase φ) • (ψ-P ψ) at hb
  change sin θ ^ 2 = ‖P ψ‖^2 at ha
  rw [← ha,Complex.ofReal_pow] at hg hb
  have hlin (x y : E) (a b : ℂ) : Q (a • x + b • y) = a • Q x + b • Q y :=
    phase_linear A (basis i) G φ ϕ x y a b
  unfold v
  rw [hlin,hg,hb,smul_add,smul_sub ((cos α / cos θ:ℝ):ℂ)]
  simp only [smul_smul,coefficient ht he]
  simp only [map_add,map_sub,map_smul,hproj]
  module

end Qatlib.Papers.AmpEstBrass00.MainResults.Phases
