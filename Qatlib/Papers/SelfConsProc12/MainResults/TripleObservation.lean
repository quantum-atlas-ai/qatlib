/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module
public import Qatlib.Foundations.Information.Channels.ChannelTheory.GateSetGauge.TraceReadout
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Similarity of the three-gate observation

The observations in arXiv:1211.0322v1, Eq. (24), use three gates in
chronological order followed by the same measurement. The circuit expression
is invariant under a simultaneous change of coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.SelfConsProc12.MainResults

open Qatlib.Foundations.ChannelTheory.GateSetGauge

variable {I Gate : Type*} [Fintype I] [DecidableEq I]

/-- The three-gate trace observation, with the first gate on the right in
the product of transfer matrices, survives the common similarity. -/
theorem triple_observation_similarity
    (g : Gate → Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (M : Matrix I I ℂ ≃ₗ[ℂ] Matrix I I ℂ) (effect ρ : Matrix I I ℂ)
    (first second third : Gate) :
    Matrix.trace (effect * M.symm
        (runGateWord (fun a x => M (g a (M.symm x))) [first, second, third] (M ρ))) =
      Matrix.trace (effect * g third (g second (g first ρ))) := by
  simpa only [runGateWord] using
    effect_trace_word_similarity g M effect ρ [first, second, third]

open scoped BigOperators

/-- The predicted Pauli-transfer observation of Eq. (24) in the actual
chronological order of the three gates. -/
def triplePrediction {d : ℕ}
    (g : Gate → (Fin (d * d) → ℝ) →ₗ[ℝ] (Fin (d * d) → ℝ))
    (readout : (Fin (d * d) → ℝ) →ₗ[ℝ] ℝ) (ρ : Fin (d * d) → ℝ)
    (word : Gate × Gate × Gate) : ℝ :=
  readout (runGateWord (fun a x => g a x) [word.1, word.2.1, word.2.2] ρ)

/-- The exponential of the negative squared residual sum of Eq. (25)
is unchanged under a shared similarity on the transfer matrices, input
column, and readout row. The experimentally recorded data stay fixed. -/
theorem triple_likelihood_similarity {d : ℕ} [Fintype Gate]
    (g : Gate → (Fin (d * d) → ℝ) →ₗ[ℝ] (Fin (d * d) → ℝ))
    (M : (Fin (d * d) → ℝ) ≃ₗ[ℝ] (Fin (d * d) → ℝ))
    (readout : (Fin (d * d) → ℝ) →ₗ[ℝ] ℝ) (ρ : Fin (d * d) → ℝ)
    (data : Gate × Gate × Gate → ℝ) :
    let transformed := fun a => M.toLinearMap.comp ((g a).comp M.symm.toLinearMap)
    let inverseReadout := readout.comp M.symm.toLinearMap
    Real.exp (-∑ t, (data t - triplePrediction transformed inverseReadout (M ρ) t) ^ 2) =
      Real.exp (-∑ t, (data t - triplePrediction g readout ρ t) ^ 2) := by
  have h (t : Gate × Gate × Gate) :
      triplePrediction (fun a => M.toLinearMap.comp ((g a).comp M.symm.toLinearMap))
        (readout.comp M.symm.toLinearMap) (M ρ) t =
      triplePrediction g readout ρ t :=
    gate_word_prediction_similarity g M readout [t.1, t.2.1, t.2.2] ρ
  simp only [h]

end Qatlib.Papers.SelfConsProc12.MainResults
