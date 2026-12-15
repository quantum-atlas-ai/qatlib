/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module
public import Qatlib.Foundations.Information.Channels.ChannelTheory.GateSetGauge.TraceReadout
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Gate-relative noise and trace readout

The first-order gauge in arXiv:2010.12235v1, Eq. (7), acts on the maps
relative to the ideal unitary gates. The observation pairs the final state
with a fixed effect through the Hilbert–Schmidt trace. This is a linearized
prediction for the specified gate word.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.RandLinearGST20.MainResults

open Qatlib.Foundations.ChannelTheory.GateSetGauge
open Matrix
open scoped Matrix

variable {I Gate : Type*} [Fintype I] [DecidableEq I]

/-- The ideal gate conjugation on operator matrices. -/
noncomputable def idealConjugation (U : Matrix I I ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  LinearMap.mulLeftRight ℂ (U, Uᴴ)

/-- Conjugating by the adjoint cancels the ideal unitary gate. -/
theorem adjoint_conjugation_left_inverse (U : Matrix I I ℂ) (hU : U ∈ unitaryGroup I ℂ) :
    Function.LeftInverse (idealConjugation Uᴴ) (idealConjugation U) := by
  intro A
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  simp only [idealConjugation, LinearMap.mulLeftRight_apply, conjTranspose_conjTranspose]
  calc
    Uᴴ * (U * A * Uᴴ) * U = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [mul_assoc]
    _ = A := by rw [h, one_mul, mul_one]

/-- Equation (7) preserves the linearized outcome for every word of physical
ideal unitary gates, with the effect evaluated by its trace functional. -/
theorem linearized_unitary_outcome_gauge
    (U : Gate → Matrix I I ℂ) (hU : ∀ a, U a ∈ unitaryGroup I ℂ)
    (error : Gate → Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (Q : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (effect ρ dρ : Matrix I I ℂ) (readoutError : Matrix I I ℂ →ₗ[ℂ] ℂ)
    (word : List Gate) :
    let g := fun a => idealConjugation (U a)
    let gInv := fun a => idealConjugation (U a)ᴴ
    let readout := effectTrace effect
    predictLinearized readout (readoutError - readout.comp Q)
        (runLinearized g (fun a => (error a + Q - ((g a).comp Q).comp (gInv a)).comp (g a))
          word (ρ, dρ + Q ρ)) =
      predictLinearized readout readoutError
        (runLinearized g (fun a => (error a).comp (g a)) word (ρ, dρ)) :=
  predict_relative_error_gauge (fun a => idealConjugation (U a))
    (fun a => idealConjugation (U a)ᴴ) error
    (fun a => adjoint_conjugation_left_inverse (U a) (hU a)) Q
    (effectTrace effect) readoutError word ρ dρ

end Qatlib.Papers.RandLinearGST20.MainResults
