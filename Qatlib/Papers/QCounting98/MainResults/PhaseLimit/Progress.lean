/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Certainty.Methods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

@[expose] public section

/-!
# A one-step progress bound for arbitrary unit phases in the amplification model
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

/-- A phase on the good space preserves the whole norm and the measured
good norm. -/
theorem marking (G : ClosedSubmodule ℂ E) (ϕ : ℝ) (v : E) :
    let P := G.toSubmodule.starProjection
    let w := v + (phase ϕ - 1) • P v
    ‖w‖ = ‖v‖ ∧ ‖P w‖ = ‖P v‖ := by
  intro P w
  have hh : inner ℂ (P v) (v-P v) = 0 :=
    (Submodule.mem_orthogonal _ _).mp
      (G.toSubmodule.sub_starProjection_mem_orthogonal v) (P v)
      (G.toSubmodule.starProjection_apply_mem v)
  have hid : P (P v) = P v :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  refine ⟨rotate_norm _ _ hh ϕ, ?_⟩
  have he : P w = phase ϕ • P v := by
    rw [show w = v + (phase ϕ-1) • P v from rfl, map_add, map_smul, hid]
    module
  rw [he, norm_smul, phase_norm, one_mul]

/-- The rank-one phase can increase marked amplitude by at most twice the
initial marked amplitude, regardless of the chosen phase angles. -/
theorem progress (A : E ≃ₗᵢ[ℂ] E) (e : E) (he : ‖e‖ = 1) (G : ClosedSubmodule ℂ E)
    (φ ϕ : ℝ) (v : E) (hv : ‖v‖ = 1) :
    let P := G.toSubmodule.starProjection
    ‖P (amplitudeEstimationPhaseIterate A e G φ ϕ v)‖ ≤ ‖P v‖ + 2*‖P (A e)‖ := by
  intro P
  let w := v + (phase ϕ-1) • P v
  obtain ⟨hn, hp⟩ := marking G ϕ v
  have hw : ‖w‖ = 1 := hn.trans hv
  have hc : ‖phase φ - 1‖ ≤ 2 := by
    exact le_trans (norm_sub_le _ _) (by rw [phase_norm, norm_one]; norm_num)
  have hi : ‖inner ℂ (A e) w‖ ≤ 1 :=
    (norm_inner_le_norm _ _).trans (by rw [A.norm_map, he, hw, one_mul])
  change ‖P (-(A (A.symm w + ((phase φ - 1)*inner ℂ e (A.symm w)) • e)))‖ ≤ _
  rw [zoo_amplitude_estimation_general_phase_action_conjugation, map_neg, norm_neg,
    map_add, map_smul]
  apply le_trans (norm_add_le _ _)
  apply add_le_add hp.le
  rw [norm_smul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hc hi (norm_nonneg _) (by norm_num)).trans (by norm_num)) (norm_nonneg _)

end Qatlib.Papers.QCounting98.MainResults.PhaseLimit
