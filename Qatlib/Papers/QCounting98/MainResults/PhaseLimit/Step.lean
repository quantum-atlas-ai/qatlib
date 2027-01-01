/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.PhaseLimit.Overlap
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The angle gain per phase pair is at most twice the initial angle
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.PhaseLimit

open Real (pi sin cos)
open Qatlib.Papers.AmpEstBrass00.MainResults.Phases

variable {θ α φ ϕ : ℝ}

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Qatlib.Papers.QCounting98.MainResults.Certainty
open Real (arcsin)

/-- Even if the preparation is modified to start with a smaller success
probability, arbitrary phase choices cannot beat the ordinary angle gain
before the first maximum. -/
theorem step_upper (A : E ≃ₗᵢ[ℂ] E) (e : E) (he : ‖e‖ = 1)
    (G : ClosedSubmodule ℂ E) (v : E) (hv : ‖v‖ = 1)
    (ht : 0 ≤ θ) (hl : 0 ≤ α) (hu : α+2*θ ≤ pi/2)
    (ha : ‖G.toSubmodule.starProjection (A e)‖ ≤ sin θ)
    (hb : ‖G.toSubmodule.starProjection v‖ ≤ sin α) (φ ϕ : ℝ) :
    ‖G.toSubmodule.starProjection (amplitudeEstimationPhaseIterate A e G φ ϕ v)‖ ≤
      sin (α+2*θ) := by
  let P := G.toSubmodule.starProjection
  let w := v + (phase ϕ-1) • P v
  let z := amplitudeEstimationPhaseIterate A e G φ ϕ v
  have hz : z = -turn (A e) φ w := by
    change -(A (A.symm w + ((phase φ-1)*inner ℂ e (A.symm w)) • e)) = _
    rw [zoo_amplitude_estimation_general_phase_action_conjugation]
    rfl
  by_cases h : P z = 0
  · change ‖P z‖ ≤ _
    rw [h, norm_zero]
    exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
  obtain ⟨g, hg, hm, hd⟩ := testing G z h
  change ‖G.toSubmodule.starProjection z‖ ≤ _
  rw [← hd, hz, inner_neg_right, norm_neg, ← dual]
  have hψ : ‖A e‖ = 1 := (A.norm_map e).trans he
  obtain ⟨hw, hp⟩ := marking G ϕ v
  exact angular_overlap G _ _ ((turn_norm (A e) hψ (-φ) g).trans hg)
    (hw.trans hv) hl (by linarith) hu
    (test_motion G (A e) g hψ hg hm ht (by linarith) ha (-φ)) (hp.trans_le hb)

end Qatlib.Papers.QCounting98.MainResults.PhaseLimit
