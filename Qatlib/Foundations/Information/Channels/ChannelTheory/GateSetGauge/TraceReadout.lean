/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module
public import Qatlib.Foundations.Information.Channels.ChannelTheory.GateSetGauge.WordGauge
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace readout for gate words

In a Hilbert–Schmidt operator representation, a fixed measurement effect
evaluates a matrix state by a linear trace functional. Similarity on the
transfer representation consequently preserves the trace readout after a
simultaneous inverse change of coordinates on the effect.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.ChannelTheory.GateSetGauge

variable {I Gate : Type*} [Fintype I] [DecidableEq I]

/-- The Born trace functional of an effect matrix acting on the state matrix. -/
noncomputable def effectTrace (effect : Matrix I I ℂ) : Matrix I I ℂ →ₗ[ℂ] ℂ :=
  Matrix.traceLinearMap I ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ effect

/-- Trace readout is unchanged when the prepared state and each gate have
the same basis change, and the effect is evaluated in the inverse coordinates. -/
theorem effect_trace_word_similarity
    (g : Gate → Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (M : Matrix I I ℂ ≃ₗ[ℂ] Matrix I I ℂ) (effect ρ : Matrix I I ℂ) (word : List Gate) :
    Matrix.trace (effect * M.symm
        (runGateWord (fun a x => M (g a (M.symm x))) word (M ρ))) =
      Matrix.trace (effect * runGateWord (fun a x => g a x) word ρ) :=
  gate_word_prediction_similarity g M (effectTrace effect) word ρ

end Qatlib.Foundations.ChannelTheory.GateSetGauge
