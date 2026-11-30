/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.DimConditioning.EventCondition.RecordMixtures.AcceptedRecordMixture
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Accepted Record Mixture Regression Tests

Regression tests that a single measurement primitive yields the acceptance probability, the legal conditional state, and the posterior error together, with arithmetic checks on correlated acceptance mass and strict conditioning.
-/
open Qatlib.Concepts.HspRecovery.SieveLaw Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.MixedFidelity.TraceNormRankBound Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.SchattenDiamond.DiamondNorm

set_option autoImplicit false
namespace QatlibTests.AcceptedRecordMixtureRegression
open Matrix
open scoped BigOperators ComplexOrder

/-- A single raw instrument directly yields the acceptance probability, the legal conditional
state, and the posterior error. -/
example {R : Type} [Fintype R] [DecidableEq R] {N D : ℕ}
    (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (R × Bool) N D) (ρ : Qatlib.Foundations.PureStateMath.Operator N)
    (hρ : Qatlib.Foundations.PureStateMath.IsDensityOperator ρ) (target : Qatlib.Foundations.PureStateMath.Operator D) (ht : Qatlib.Foundations.PureStateMath.IsDensityOperator target)
    (good : Finset R) (η ζ δ : ℝ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hδ : 0 ≤ δ)
    (hsmall : ζ+δ < 1)
    (hgood : ∀ r ∈ good, ∀ hp : 0 < Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I ρ (r,true),
      (I.conditionalState ρ (r,true) hp-target).traceNorm/2 ≤ η)
    (hbad : (∑ r : R, if r ∈ good then 0 else
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I ρ (r,true)+Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I ρ (r,false)) ≤ ζ)
    (hfail : ∀ r ∈ good, Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I ρ (r,false) ≤
      δ*(Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I ρ (r,true)+Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I ρ (r,false))) :
    ∃ hs : 0 < Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.forgetRecord I) ρ true,
      1-ζ-δ ≤ Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.forgetRecord I) ρ true ∧
        ((Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.forgetRecord I).conditionalState ρ true hs-target).traceNorm/2
          ≤ η+ζ/(1-ζ-δ) :=
  Qatlib.Concepts.DimConditioning.EventCondition.AcceptedRecordMixture.output_bound I ρ hρ target ht good η ζ δ hη hζ hδ hsmall hgood hbad hfail

/-- Arithmetic negative control: acceptance and bad records are correlated, not independent
events. -/
private noncomputable def correlatedMass : Bool × Bool → ℝ
  | (false,true) => 2/5
  | (false,false) => 1/2
  | (true,true) => 1/10
  | (true,false) => 0

example : (∑ z : Bool × Bool, correlatedMass z)=1 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, correlatedMass]

example : correlatedMass (true,true)/(∑ r : Bool, correlatedMass (r,true)) = 1/5 ∧
    correlatedMass (true,true)+correlatedMass (true,false) = 1/10 ∧
    correlatedMass (true,true)/(∑ r : Bool, correlatedMass (r,true)) >
      correlatedMass (true,true)+correlatedMass (true,false) := by
  norm_num [Fintype.sum_bool, correlatedMass]

/-- `hsmall` is a strict condition: the legal joint mass under total rejection carries no
positive acceptance mass. -/
example : (∑ z : Bool × Bool, (if z.2 then (0 : ℝ) else 1/2))=1 ∧
    (∑ _r : Bool, (0 : ℝ))=0 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

end QatlibTests.AcceptedRecordMixtureRegression
