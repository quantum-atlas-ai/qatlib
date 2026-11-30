/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.DimConditioning.EventCondition.RecordMixtures.PaidRetryConditioning
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Regression Checks for the Paid Retry Measurement Loop

A concrete two-outcome measurement on the maximally mixed qubit drives the paid retry loop: fresh preparation at each attempt reaches probability three quarters, reusing the rejected state fails the geometric law, and per-path receipts, exhaustion charges, and zero-fuel branches are exact.
-/
open Qatlib.Concepts.HspRecovery.SieveLaw Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.MixedFidelity.TraceNormRankBound Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.SchattenDiamond.DiamondNorm

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.PaidRetryRegression

open Qatlib.Concepts.DimConditioning.EventCondition
open PaidRetry Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath
open Matrix
open scoped ComplexOrder

/-- Two physical projectors, with acceptance on the first basis vector. -/
def projector (b : Bool) : Operator 2 :=
  if b then Matrix.single 0 0 1 else Matrix.single 1 1 1

/-- These actual Kraus matrices form a complete measurement. -/
theorem projector_complete :
    ∑ z : Unit × Bool, (projector z.2).conjTranspose * projector z.2 = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [projector, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single,
      Matrix.conjTranspose_apply, Matrix.one_apply]

/-- A native joint instrument, constructed from the projectors rather than an
assumed terminal probability law. -/
def measurement : Instrument (Unit × Bool) 2 2 :=
  Instrument.ofKraus (fun z => projector z.2) projector_complete

/-- The input is the actual maximally mixed qubit. -/
def source : Operator 2 := ((1 / 2 : ℝ) : ℂ) • (1 : Operator 2)

/-- The chosen qubit input is positive and normalized. -/
theorem source_density : IsDensityOperator source := by
  constructor
  · exact Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  · norm_num [source, Matrix.trace_smul]

/-- A single physical measurement accepts with probability one half. -/
theorem one_attempt : instrumentProb (RecordForgottenInstrument.forgetRecord measurement)
    source true = 1 / 2 := by
  norm_num [instrumentProb, RecordForgottenInstrument.branch, measurement,
    Instrument.ofKraus_branch, projector, source, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.trace, Matrix.conjTranspose_apply, Matrix.single, Matrix.one_apply]

/-- A real replacement at each attempt gives probability three quarters at cap
two; neither the source nor its preparation is an input success-law certificate. -/
theorem fresh_two_attempts :
    instrumentProb (stopped measurement (replacement (D := 2) source source_density) 2)
      source true = 3 / 4 := by
  rw [(terminal_probabilities measurement _ source source_density
    (replacement_fresh source source_density) 2 source source_density).2, one_attempt]
  norm_num

/-- Reusing the rejected state without fresh preparation fails the geometric
law: two repeated projective measurements still accept only one half. -/
theorem reused_rejection_counterexample :
    instrumentProb (stopped measurement (QuantumChannel.id 2) 2) source true = 1 / 2 := by
  unfold instrumentProb
  rw [stopped_succ, stopped_succ, stopped_zero]
  norm_num [RecordForgottenInstrument.branch, measurement, Instrument.ofKraus_branch,
    projector, source, QuantumChannel.id, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.trace, Matrix.conjTranspose_apply, Matrix.single, Matrix.one_apply]

/-- First acceptance executes and pays for only one preparation and attempt. -/
theorem immediate_success_receipt :
    charge ⟨5, 7, 1⟩ measurement (replacement (D := 2) source source_density)
      (n := 3) (.inl ()) = 13 := by
  rfl

/-- One rejection then acceptance pays both preparations on that actual path. -/
theorem second_success_receipt :
    charge ⟨5, 7, 1⟩ measurement (replacement (D := 2) source source_density)
      (n := 3) (.inr ((), .inl ())) = 26 := by
  rfl

/-- Exhaustion pays exactly the capped number of complete attempt calls. -/
theorem exhaustion_receipt :
    charge ⟨5, 7, 1⟩ measurement (replacement (D := 2) source source_density)
      (n := 2) (.inr ((), .inr ((), ()))) = 26 := by
  rfl

/-- Zero fuel has zero accepted probability and no charged preparation. -/
theorem zero_cap :
    instrumentProb (stopped measurement (QuantumChannel.id 2) 0) source true = 0 ∧
      charge ⟨5, 7, 1⟩ measurement (QuantumChannel.id 2) (n := 0) () = 0 := by
  simp [instrumentProb, stopped_zero, charge, execute]

/-- A zero single-attempt success event stays a raw zero branch for every cap;
the test never supplies a normalized state for the impossible event. -/
theorem all_reject_literal {R : Type} [Fintype R] {N D : ℕ}
    (I : Instrument (R × Bool) N D) (P : QuantumChannel D N)
    (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (hP : ∀ A, P.map A = trace A • ρ)
    (hzero : instrumentProb (RecordForgottenInstrument.forgetRecord I) ρ true = 0)
    (cap : ℕ) (A : Operator D) :
    (stopped I P cap).branch true A = 0 ∧
      instrumentProb (stopped I P cap) A true = 0 :=
  zero_acceptance I P ρ hρ hP hzero cap A

/-- Literal consumer of the original correlated record assumptions and the
actual finite executor. The same I, P and cap govern the posterior and every
charged stopped prefix; neither desired output state nor final success law is
an input certificate. -/
theorem posterior_receipt_literal {R : Type} [Fintype R] [DecidableEq R] {N D : ℕ}
    (I : Instrument (R × Bool) N D) (P : QuantumChannel D N)
    (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (hP : ∀ A, P.map A = trace A • ρ)
    (σ : Operator D) (hσ : IsDensityOperator σ) (cap : ℕ) (hcap : 0 < cap)
    (target : Operator D) (ht : IsDensityOperator target) (good : Finset R)
    (η ζ δ : ℝ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hδ : 0 ≤ δ) (hsmall : ζ + δ < 1)
    (hgood : ∀ r ∈ good, ∀ hp : 0 < instrumentProb I ρ (r, true),
      traceNorm (I.conditionalState ρ (r, true) hp - target) / 2 ≤ η)
    (hbad : (∑ r : R, if r ∈ good then 0 else
      instrumentProb I ρ (r, true) + instrumentProb I ρ (r, false)) ≤ ζ)
    (hfail : ∀ r ∈ good, instrumentProb I ρ (r, false) ≤
      δ * (instrumentProb I ρ (r, true) + instrumentProb I ρ (r, false)))
    (prices : Prices) :
    ∃ hs : 0 < instrumentProb (stopped I P cap) σ true,
      instrumentProb (stopped I P cap) σ true =
          1 - (1 - instrumentProb (RecordForgottenInstrument.forgetRecord I) ρ true) ^ cap ∧
      traceNorm ((stopped I P cap).conditionalState σ true hs - target) / 2 ≤
          η + ζ / (1 - ζ - δ) ∧
      ∀ t : Transcript R cap, charge prices I P t ≤
        cap * (prices.prepare + prices.measure + prices.decide) := by
  obtain ⟨hs, hprob, herr⟩ := posterior_bound I P ρ hρ hP σ hσ hcap target ht
    good η ζ δ hη hζ hδ hsmall hgood hbad hfail
  exact ⟨hs, hprob, herr, fun t => charge_le prices I P t⟩

end QatlibTests.PaidRetryRegression
