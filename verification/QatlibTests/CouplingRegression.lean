/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteMaximalCoupling
public import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
public import Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteLaws
public import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
public import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.PureTargetEntrywiseBound
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for Couplings and Warm-Start Transport

Checks the finite maximal coupling whose mismatch mass equals the total-variation distance, rejection-free dyadic categorical sampling with its approximation bound, trace preservation of the conditional swap channel, and linear accumulation of per-step channel error over implemented runs.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
namespace QatlibTests.CouplingRegression

open scoped BigOperators
example (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool) :
    (∑ ij : Bool × Bool, if ij.1 ≠ ij.2 then (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling p q).prob ij else 0) =
      Qatlib.Concepts.MonteCarloMean.FinDistBounds.tvDist p q := Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_mismatch p q
example (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool) :
    (∑ ij : Bool × Bool, if ij.1 ≠ ij.2 then (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling p p).prob ij else 0) = 0 := by
  rw [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_mismatch]
  simp [Qatlib.Concepts.MonteCarloMean.FinDistBounds.tvDist]
example (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 3) (bits : Qatlib.Foundations.PureStateMath.Reg 5) :
    (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C 5 bits).1 ≠ none ∧
      (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C 5 bits).2 ≤ 3 :=
  ⟨Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_no_rejection C 5 bits,
   (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_comparisons C 5 bits).1⟩
example (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 3) :
    (∑ j, |Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C 5 j-Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass C j|)/2 ≤ 3/32 := by
  have h := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.categorical_total_variation_bound C 5
  norm_num at h
  exact h
example : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count 8 3 4 = 6 := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count 8 6 4 = 8 := by decide
example (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) :
    (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap (F:=Unit) (B:=Bool) q).IsTracePreserving :=
  Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap_tracePreserving q hq
example (T : Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel 2 2) (S : ℕ→Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel 2 2) (m : ℕ) (eta : ℝ)
    (rho : Qatlib.Foundations.PureStateMath.Operator 2) (hR : Qatlib.Foundations.PureStateMath.IsDensityOperator rho)
    (hstep : ∀ j < m, ∀ X : Qatlib.Foundations.PureStateMath.Operator 2, Qatlib.Foundations.PureStateMath.IsDensityOperator X →
      Matrix.traceNorm ((S j).map X-T.map X)/2≤eta) :
    Matrix.traceNorm ((Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun S m).map rho-
      (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.repeatedChannel T m).map rho)/2≤(m : ℝ)*eta :=
  Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun_halfTrace_error T S eta m hstep rho hR

end QatlibTests.CouplingRegression
