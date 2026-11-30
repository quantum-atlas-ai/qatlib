/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ShadowModels.UStatBackend.ReceivedStatistics.StreamingCollision.Statistics

@[expose] public section


/-!
# Regression Checks for the Streaming Collision Estimator

Checks the streaming collision estimator: its output value matches the pair-median evaluation with exact record, bank, and coefficient read counts, its mean and variance follow the shared-sample U-statistic decomposition, and concrete order-invariant fixtures allow negative estimates.
-/
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace QatlibTests.StreamingCollisionRegression

open Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision
open scoped BigOperators

-- Literal exact reference contract; no correct bank, pair sum or wanted
-- estimator output is supplied to the actual producer.
example {m n : ℕ} (a b : ℚ) (u : Vector ℚ m) (w : Fin n → Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.Raw m) :
    (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned a b u (List.ofFn w)).value =
      (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.evaluate (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.rawKernel a b u) w).1 ∧
    (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned a b u (List.ofFn w)).counts .records = n ∧
    (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned a b u (List.ofFn w)).counts .bankReads = n ∧
    (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned a b u (List.ofFn w)).counts .bankWrites = n ∧
    (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned a b u (List.ofFn w)).counts .coefficientReads = n := by
  refine ⟨Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned_ofFn a b u w, ?_⟩
  simp [Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned_counts, Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.initialCounts, Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.stepCounts, Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.weightCounts, Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.finishCounts]

example {m : ℕ} (a b : ℚ) (u : Vector ℚ m) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.Raw m))
    (n : ℕ) (hn : 2≤n) :
    (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.blockLaw p n).expect
      (fun w => ((Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned a b u (List.ofFn w)).value : ℝ)) =
      Qatlib.Concepts.ShadowModels.UStatBackend.pairKernelMean p (fun l r => (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.rawKernel a b u l r : ℝ)) ∧
    (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.blockLaw p n).variance
      (fun w => ((Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned a b u (List.ofFn w)).value : ℝ)) =
      (4*(n-2 : ℕ) : ℝ)/((n : ℝ)*(n-1 : ℕ))*
        Qatlib.Concepts.ShadowModels.UStatBackend.pairConditionalVariance p (fun l r => (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.rawKernel a b u l r : ℝ)) +
      2/((n : ℝ)*(n-1 : ℕ))*Qatlib.Concepts.ShadowModels.UStatBackend.pairKernelVariance p (fun l r => (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.rawKernel a b u l r : ℝ)) :=
  ⟨Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.stream_mean a b u p n hn, Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.stream_variance a b u p n hn⟩

-- Confidence uses the actual shared-sample variance, not independent pairs
-- and not the desired tail probability as an input condition.
example {m : ℕ} (a b : ℚ) (u : Vector ℚ m) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.Raw m))
    (n r : ℕ) (hn : 2≤n) (eps : ℝ) (heps : 0<eps)
    (hb : Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.varianceBudget p (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.rawKernel a b u) n ≤ eps^2/3) :
    (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.blockLaw p n).probEvent
      (fun w : Fin (2*r+1) → Fin n → Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.Raw m =>
        eps < |((Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.medianRun a b u n r w).value : ℝ)-
          Qatlib.Concepts.ShadowModels.UStatBackend.pairKernelMean p (fun l r => (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.rawKernel a b u l r : ℝ))|) ≤ (8/9 : ℝ)^r :=
  Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.median_failure_bound a b u p n r hn eps heps hb

private def u2 : Vector ℚ 2 := ⟨#[1,2],rfl⟩
private def records : Vector (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.Raw 2) 4 := ⟨#[(0,false),(1,false),(0,true),(0,false)],rfl⟩
private def xs : List (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.Raw 2) := records.toList

-- Weights are [1,0,-3,1]. Zero weight is still a sample; repeated site/value
-- records are still separate positions. The estimator is allowed to be negative.
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.scanSigned 2 1 u2 (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.initial 2) xs).bank.toList = [-1,0] := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.scanSigned 2 1 u2 (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.initial 2) xs).pairs = -5 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.scanSigned 2 1 u2 (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.initial 2) xs).samples = 4 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).value = (-5/3 : ℚ) := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs.reverse).value = (-5/3 : ℚ) := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).counts .records = 4 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).counts .bankReads = 4 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).counts .bankWrites = 4 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).counts .coefficientReads = 4 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).counts .rationalAdds = 8 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).counts .rationalMuls = 13 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).counts .rationalSubs = 4 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).counts .rationalDivs = 1 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).counts .initialSlots = 2 := by decide +kernel
example : 0 < (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 xs).scheduledGates := by decide +kernel

private def weightedRows : List (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.Weighted 3) := [(0,1/2),(2,3/4),(0,-1/3),(2,1/4)]
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.scan (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.initial 3) weightedRows).bank.toList = [1/6,0,1] := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.scan (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.initial 3) weightedRows).pairs = (1/48 : ℚ) := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.run weightedRows).value = (1/96 : ℚ) := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.run weightedRows).counts .rationalAdds = 8 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.run weightedRows).counts .rationalMuls = 5 := by decide +kernel

-- Prefix update order is real: the first record contributes no self-pair.
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.step (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.initial 1) (0,(2 : ℚ))).pairs = 0 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.scan (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.initial 1) [(0,(2 : ℚ)),(0,2)]).pairs = 4 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.run (m := 1) [(0,(2 : ℚ)),(0,2)]).value = (4 : ℚ) := by decide +kernel

private def emptyCoefficients : Vector ℚ 0 := ⟨#[],rfl⟩
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 1 1 emptyCoefficients []).value = 0 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 1 1 emptyCoefficients []).counts .records = 0 := by decide +kernel
-- Even the empty total-function branch executes the two normalizing operations.
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 1 1 emptyCoefficients []).counts .rationalMuls = 1 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 1 1 emptyCoefficients []).counts .rationalDivs = 1 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 [(0,false)]).value = 0 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned 2 1 u2 [(0,false)]).counts .records = 1 := by decide +kernel

private def zeroU : Vector ℚ 1 := ⟨#[0],rfl⟩
private def blocks : Fin 3 → Fin 2 → Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.Raw 1 := fun i j =>
  (0, if i = 1 then decide (j = 1) else decide (i = 2))
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.medianRun 1 0 zeroU 2 1 blocks).value = 1 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.medianRun 1 0 zeroU 2 1 blocks).counts .records = 6 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.medianRun 1 0 zeroU 2 1 blocks).counts .bankReads = 6 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.medianRun 1 0 zeroU 2 1 blocks).counts .bankWrites = 6 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.medianRun 1 0 zeroU 2 1 blocks).counts .coefficientReads = 6 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.medianRun 1 0 zeroU 2 1 blocks).counts .initialSlots = 3 := by decide +kernel
example : (Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.medianRun 1 0 zeroU 2 1 blocks).selectionComparisons ≤ 30000 := by
  exact Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.median_comparisons 1 0 zeroU 2 1 blocks

#print axioms Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.run_value
#print axioms Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.runSigned_ofFn
#print axioms Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.signed_call_counts
#print axioms Qatlib.Concepts.ShadowModels.UStatBackend.StreamingCollision.median_failure_bound
end QatlibTests.StreamingCollisionRegression
