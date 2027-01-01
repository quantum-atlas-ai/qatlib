/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Certainty.Word
public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.Adjusted

@[expose] public section

/-!
# The phase pair is selected from the success angle before any prepared state is used
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Certainty

open Real (pi sin cos)
open Qatlib.Papers.AmpEstBrass00.MainResults.Phases

variable {θ α φ ϕ : ℝ}

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {S : Set ℤ}

/-- Exact form of the two printed constraints in the notation of p. 5. -/
def matchesAngle (θ φ ϕ : ℝ) : Prop :=
  let α := startAngle θ ⌊ideal θ⌋₊
  let a := sin θ ^ 2
  let k := sin α / sin θ
  let l := cos α / cos θ
  ‖phase φ‖ = 1 ∧ ‖phase ϕ‖ = 1 ∧ l ^ 2 = 2 * a * (1 - (phase φ).re) ∧
    phase ϕ * (1 - phase φ) * (a : ℂ) * k -
      ((1 - phase φ) * (a : ℂ) + phase φ) * l = 0

/-- One pair of phases depending only on `θ` satisfies both displayed equations.
The pair is available for all preparations with that initial success amplitude. -/
theorem select (hp : 0 < θ) (hu : θ < pi/2) (h : (⌊ideal θ⌋₊ : ℝ) ≠ ideal θ) :
    ∃ φ ϕ : ℝ, 0 < φ ∧ φ < 2*pi ∧ 0 ≤ ϕ ∧ ϕ < 2*pi ∧
      cancel θ (startAngle θ ⌊ideal θ⌋₊) φ ϕ ∧ matchesAngle θ φ ϕ := by
  obtain ⟨u, v, h₁, h₂, h₃, h₄, _, hc⟩ := choose_phases hp hu h
  have ha := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  have hb := Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [Real.pi_pos], hu⟩
  exact ⟨u, v, h₁, h₂, h₃, h₄, hc, both ha.ne' hb.ne' hc⟩

/-- Any such phase choice annihilates the actual bad component on the full Hilbert
space. The computation accounts for the entire prefix and the final phase block. -/
theorem exact_last (hz : (0 : ℤ) ∈ S) (basis : HilbertBasis S ℂ E)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool) (hp : 0 < θ) (hu : θ < pi/2)
    (ha : sin θ ^ 2 = ‖goodProjection basis χ (A (basis ⟨0, hz⟩))‖ ^ 2)
    (m : ℕ) (h₁ : 0 < φ) (h₂ : φ < 2*pi) (h₃ : 0 ≤ ϕ) (h₄ : ϕ < 2*pi)
    (hc : cancel θ (startAngle θ m) φ ϕ) :
    let e := basis ⟨0, hz⟩
    let P := goodProjection basis χ
    let w := run A e P (adjusted m φ ϕ) e
    P w = w ∧ ‖P w‖ ^ 2 = 1 := by
  intro e P w
  let G := amplitudeEstimationGoodSubspace basis (fun i => χ i.val)
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  have ht := Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [Real.pi_pos], hu⟩
  have hb : sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hw : w = amplitudeEstimationPhaseIterate A e G φ ϕ ((step A e P)^[m] (A e)) :=
    adjusted_action A e G m φ ϕ
  have hf : P w = w := by
    rw [hw]
    have hv := quantum_amplitude_amplification_theorem2_rotation hz basis A χ θ hp hu ha m
    dsimp only at hv
    unfold e P
    rw [hv]
    exact marked_only basis _ A χ hs.ne' h₁ h₂ h₃ h₄ hc ha (sq_pos_of_pos hs) hb
  refine ⟨hf, ?_⟩
  rw [hf, hw, phase_norm_preserved A e (basis.orthonormal.1 _)]
  exact quantum_amplitude_amplification_theorem2_iterate_norm_sq hz basis A χ θ hp hu ha m

end Qatlib.Papers.QCounting98.MainResults.Certainty
