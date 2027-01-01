/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact success by changing only the last iteration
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

/-- On a nonintegral instance use the floor number of ordinary steps and
one phase-adjusted step. The phases lie in the source intervals. -/
theorem last_iteration (hzero : (0:ℤ) ∈ S) (basis : HilbertBasis S ℂ E)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool)
    (hp : 0 < θ) (hu : θ < pi/2)
    (ha : sin θ ^ 2 = ‖goodProjection basis χ (A (basis ⟨0,hzero⟩))‖^2)
    (h : (⌊ideal θ⌋₊:ℝ) ≠ ideal θ) :
    let e := basis ⟨0,hzero⟩
    let P := goodProjection basis χ
    let G := amplitudeEstimationGoodSubspace basis (fun i => χ i.val)
    let m := ⌊ideal θ⌋₊
    let v := (step A e P)^[m] (A e)
    ∃ φ ϕ : ℝ, 0 < φ ∧ φ < 2*pi ∧ 0 ≤ ϕ ∧ ϕ < 2*pi ∧
      cancel θ (startAngle θ m) φ ϕ ∧
      let w := amplitudeEstimationPhaseIterate A e G φ ϕ v
      P w = w ∧ ‖w‖^2 = 1 ∧ ‖P w‖^2 = 1 ∧ inner ℂ w (A e - P (A e)) = 0 := by
  intro e P G m v
  obtain ⟨φ,ϕ,h₁,h₂,h₃,h₄,_,hc⟩ := choose_phases hp hu h
  refine ⟨φ,ϕ,h₁,h₂,h₃,h₄,hc,?_⟩
  intro w
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith only [hp,hu])
  have hl := Real.cos_pos_of_mem_Ioo (x:=θ) ⟨by linarith only [hp,hu],hu⟩
  have hb : sin θ ^ 2 < 1 := by nlinarith only [Real.sin_sq_add_cos_sq θ,hl]
  have hfix : P w = w := by
    have hv := quantum_amplitude_amplification_theorem2_rotation hzero basis A χ θ hp hu ha m
    dsimp only at hv
    unfold w v e P
    rw [hv]
    exact marked_only basis _ A χ hs.ne' h₁ h₂ h₃ h₄ hc ha (sq_pos_of_pos hs) hb
  have hw : ‖w‖^2 = 1 := by
    rw [show ‖w‖ = ‖v‖ from phase_norm_preserved A e (basis.orthonormal.1 _) G φ ϕ v]
    exact quantum_amplitude_amplification_theorem2_iterate_norm_sq hzero basis A χ θ hp hu ha m
  refine ⟨hfix,hw,by rw [hfix,hw],?_⟩
  have hm : w ∈ G.toSubmodule := Submodule.starProjection_eq_self_iff.mp hfix
  exact (Submodule.mem_orthogonal _ _).mp
    (G.toSubmodule.sub_starProjection_mem_orthogonal (A e)) w hm

end Qatlib.Papers.AmpEstBrass00.MainResults.Phases
