/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.MeasureOnly00.TeleportBound.MeasurementComposition

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetworkDefs
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetworkLOCCDefs
open Qatlib.Papers.MeasureOnly00.TeleportBound

/-!
# Regression anchor for the measurement-composition material

Strict consumer: restate the public interface of `MeasurementCompositionNext` as
independent propositions and prove them.
-/

set_option autoImplicit false

namespace QuantumAlgorithmRegression


/-- Mixed ⇔ pure: a density operator is a convex combination of pure states. -/
def DensityOperatorPureStateDecomposition : Prop :=
  ∀ {D : ℕ} {ρ : Operator D} (_hρ : IsDensityOperator ρ),
    ∃ (w : Fin D → ℝ) (ψ : Fin D → QState (Fin D)),
      (∀ k, 0 ≤ w k) ∧ (∀ k, Normalized (ψ k)) ∧ (∑ k, w k = 1) ∧
        ρ = ∑ k, (w k : ℂ) • outerProduct (ψ k)

example : DensityOperatorPureStateDecomposition := by
  exact Qatlib.Papers.MeasureOnly00.TeleportBound.clause3_mixed_pure_equivalence

end QuantumAlgorithmRegression

namespace QatlibTests.MeasurementCompositionIntake


example {D E : ℕ} {P : FiniteNetwork D E} (pl : PartyPlan P)
    (t : P.Transcript) (n : ℕ) :
    (resourceOfRun pl t n).macroGates = 6 * (resourceOfRun pl t n).macroMeasurements ∧
    (resourceOfRun pl t n).classicalBits = (pl.cost t n).classicalBits :=
  ⟨resourceOfRun_ratio pl t n, rfl⟩

example : Fintype.card (completeTree 3).Path = 8 ∧
    ∀ t : (completeTree 3).Path, ((completeTree 3).encode t).length = 3 :=
  ⟨by simpa using (Qatlib.Papers.MeasureOnly00.TeleportBound.clause4_message_budget 3).2.1, (Qatlib.Papers.MeasureOnly00.TeleportBound.clause4_message_budget 3).2.2⟩

end QatlibTests.MeasurementCompositionIntake
