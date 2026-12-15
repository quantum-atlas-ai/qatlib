/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module
public import Qatlib.Foundations.Information.Channels.ChannelTheory.GateSetGauge.TraceReadout

/-!
# Similarity of a gate-set observation

Equations (15) and (18) of arXiv:2009.07301v2 use a common invertible
change of coordinates on the gate library, all preparations, and all
effects. The outcome formula covers arbitrary words, including the
empty word.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.GateSetTomo20.MainResults

open Qatlib.Foundations.ChannelTheory.GateSetGauge

variable {I Gate Preparation Outcome : Type*} [Fintype I] [DecidableEq I]

/-- The gate-set prediction is invariant for each preparation, outcome,
and chronological sequence. Both sides use the Hilbert–Schmidt trace. -/
theorem sequence_observation_similarity
    (g : Gate → Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (M : Matrix I I ℂ ≃ₗ[ℂ] Matrix I I ℂ)
    (preparation : Preparation → Matrix I I ℂ) (effect : Outcome → Matrix I I ℂ)
    (word : List Gate) (i : Preparation) (j : Outcome) :
    Matrix.trace (effect j * M.symm
        (runGateWord (fun a x => M (g a (M.symm x))) word (M (preparation i)))) =
      Matrix.trace (effect j * runGateWord (fun a x => g a x) word (preparation i)) :=
  effect_trace_word_similarity g M (effect j) (preparation i) word

/-- The source model also admits real transfer coordinates. An effect row
and preparation column transform contravariantly and covariantly,
respectively, for each observed index and an arbitrary gate word. -/
theorem real_transfer_observation_similarity {d : ℕ}
    (g : Gate → (Fin (d * d) → ℝ) →ₗ[ℝ] (Fin (d * d) → ℝ))
    (M : (Fin (d * d) → ℝ) ≃ₗ[ℝ] (Fin (d * d) → ℝ))
    (preparation : Preparation → Fin (d * d) → ℝ)
    (effect : Outcome → (Fin (d * d) → ℝ) →ₗ[ℝ] ℝ)
    (word : List Gate) (i : Preparation) (j : Outcome) :
    effect j (M.symm
      (runGateWord (fun a v => M (g a (M.symm v))) word (M (preparation i)))) =
      effect j (runGateWord (fun a v => g a v) word (preparation i)) :=
  gate_word_prediction_similarity g M (effect j) word (preparation i)

end Qatlib.Papers.GateSetTomo20.MainResults
