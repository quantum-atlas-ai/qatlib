/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.MeasureOnly00.TeleportBound.MeasurementPatternsDefs
public import Qatlib.Papers.MeasureOnly00.TeleportBound.MeasurementPatterns

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuditTeleport.ResourceIff
open Qatlib.Papers.MeasureOnly00.TeleportBound

/-!
# Regression anchor for the measurement-pattern material

Strict consumer: restate the public interface of `MeasurementPatternsNext` as
independent propositions and prove them; no reference to the module's internal
implementation details.
-/

set_option autoImplicit false

namespace QuantumAlgorithmRegression

open Matrix

/-- Endpoint: any corrected pair satisfying the orthogonality hypothesis gives a four-branch endpoint. -/
def FourBranchTeleportationRestoration : Prop :=
  ∀ (u v p q : QState Bool), eq9OrthoPairsB u v p q → ∀ o : Bool × Bool,
    (((2 : ℂ) • (eq9BranchKraus u v p q o)ᴴ) ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    ∀ ρ : Operator 2,
      ((2 : ℂ) • (eq9BranchKraus u v p q o)ᴴ * eq9BranchKraus u v p q o) * ρ *
        ((2 : ℂ) • (eq9BranchKraus u v p q o)ᴴ * eq9BranchKraus u v p q o)ᴴ
          = (1 / 4 : ℂ) • ρ

/-- Branch count `4`, restore weight `1/4`, and the four branch probabilities sum to `1`. -/
def TeleportationBranchAccounting : Prop :=
  Qatlib.Papers.MeasureOnly00.TeleportBound.Clause1BranchCount = 4 ∧ Qatlib.Papers.MeasureOnly00.TeleportBound.Clause1RestoreWeight = (1 / 4 : ℂ) ∧
    Qatlib.Papers.MeasureOnly00.TeleportBound.Clause1BranchCount * Qatlib.Papers.MeasureOnly00.TeleportBound.Clause1RestoreWeight = (1 : ℂ)

/-- Mixed ⇔ pure: a density operator is a convex combination of pure states. -/
def MeasurementPatternDensityDecomposition : Prop :=
  ∀ {D : ℕ} {ρ : Operator D} (_hρ : IsDensityOperator ρ),
    ∃ (w : Fin D → ℝ) (ψ : Fin D → QState (Fin D)),
      (∀ k, 0 ≤ w k) ∧ (∀ k, Normalized (ψ k)) ∧ (∑ k, w k = 1) ∧
        ρ = ∑ k, (w k : ℂ) • outerProduct (ψ k)

example : FourBranchTeleportationRestoration := by
  exact Qatlib.Papers.MeasureOnly00.TeleportBound.clause1_endpoint_exists

/-- Consumes the constructed object rather than taking the endpoint's correctness as an extra input. -/
example (u v p q : QState Bool) (h : eq9OrthoPairsB u v p q)
    (o : Bool × Bool) (ρ : Operator 2) :
    let E := endpointOfOrtho u v p q h
    ((2 : ℂ) • (eq9BranchKraus E.u E.v E.p E.q o)ᴴ *
        eq9BranchKraus E.u E.v E.p E.q o) * ρ *
      ((2 : ℂ) • (eq9BranchKraus E.u E.v E.p E.q o)ᴴ *
        eq9BranchKraus E.u E.v E.p E.q o)ᴴ = (1 / 4 : ℂ) • ρ :=
  (endpointOfOrtho u v p q h).restores o ρ

example : TeleportationBranchAccounting := by
  exact ⟨Qatlib.Papers.MeasureOnly00.TeleportBound.clause1_branchCount, Qatlib.Papers.MeasureOnly00.TeleportBound.clause1_restoreWeight, Qatlib.Papers.MeasureOnly00.TeleportBound.clause1_branchWeights_sum⟩

example : MeasurementPatternDensityDecomposition := by
  exact Qatlib.Papers.MeasureOnly00.TeleportBound.clause2_mixed_pure_equivalence

end QuantumAlgorithmRegression
