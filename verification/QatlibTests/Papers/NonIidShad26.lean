/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.NonIidShad26.Predictable

/-!
# Consumers of predictable shadows

The example uses a fixed physical measurement and chooses both the second
preparation and its reconstruction after observing the first outcome.
-/

@[expose] public noncomputable section
namespace QatlibTests.NonIidShad26

open Qatlib.Papers.NonIidShad26.Predictable
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt

set_option autoImplicit false
set_option warningAsError true

/-- Use the full closed finite law through the production module import. -/
theorem consume_run : PredictableLaw := predictable_law

/-- Any fixed real coefficient reconstructs that scalar multiple of the identity. -/
def idRound {d : ℕ} (E : FinitePOVM Bool d) (ρ : Operator d)
    (hρ : IsDensityOperator ρ) (coefficient : ℝ) : Round E where
  state := ρ
  density := hρ
  observable := (coefficient : ℂ) • (1 : Operator d)
  score := fun _ => coefficient
  reconstruction := by rw [← Finset.smul_sum, E.effect_sum]

/-- Both the next state and reconstruction can depend on the previous outcome. -/
def exampleTree {d : ℕ} (E : FinitePOVM Bool d) (ρ₀ ρ₁ : Operator d)
    (h₀ : IsDensityOperator ρ₀) (h₁ : IsDensityOperator ρ₁) : Protocol E 2 :=
  .step (idRound E ρ₀ h₀ 1) (fun bit => if bit then
    .step (idRound E ρ₁ h₁ (-2)) (fun _ => .stop)
    else .step (idRound E ρ₀ h₀ 3) (fun _ => .stop))

/-- A true first outcome selects the second density, and the tape probability
uses the Born rule for the selected state. The full accumulated error is centered. -/
theorem consume_adaptive {d : ℕ} (E : FinitePOVM Bool d) (ρ₀ ρ₁ : Operator d)
    (h₀ : IsDensityOperator ρ₀) (h₁ : IsDensityOperator ρ₁) (bit : Bool) :
    pathMass (exampleTree E ρ₀ ρ₁ h₀ h₁) (true, bit, ()) =
        (Matrix.trace (E.effect true * ρ₀)).re * (Matrix.trace (E.effect bit * ρ₁)).re ∧
      (∑ tape : Tape Bool 2, pathMass (exampleTree E ρ₀ ρ₁ h₀ h₁) tape *
        pathError (exampleTree E ρ₀ ρ₁ h₀ h₁) tape) = 0 := by
  refine ⟨?_, ((consume_run (E := E)).2 (exampleTree E ρ₀ ρ₁ h₀ h₁)).2.2⟩
  simp [exampleTree, pathMass, born, idRound, povmRecordLaw_prob]

end QatlibTests.NonIidShad26
end
