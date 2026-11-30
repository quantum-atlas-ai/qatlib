/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ShadowModels.UStatBackend.ReceivedStatistics.SignedCollisionMedian
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for the Pair Median Program

Checks the rational pair-median program: equal records count as distinct sample indices, the counted run's work is bounded, and the median-of-means failure bound is consumed both for a general symmetric kernel and for the signed-collision estimator.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
namespace QatlibTests.MedianProgramRegression
open Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator
open scoped BigOperators Classical

-- Three equal records are three distinct sample indices, not one deduplicated item.
example : Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.evaluate (fun _ _ : Bool => (2:ℚ)) ![false,false,false]=(2,3) := by norm_num [Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.evaluate_spec,Qatlib.Concepts.ShadowModels.UStatBackend.pairIndexList,List.ofFn_succ]
example : Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.evaluate (fun _ _ : Bool => (2:ℚ)) ![false]=(0,0) := by norm_num [Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.evaluate_spec,Qatlib.Concepts.ShadowModels.UStatBackend.pairIndexList,List.ofFn_succ]
example : (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.run (fun x y : Bool => if x=y then (1:ℚ) else -1) 2 1
    ![![false,false],![false,true],![true,true]]).1=1 := by
  norm_num [Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.run,Qatlib.Concepts.MonteCarloMean.LayeredMean.nativeRationalMedian,Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.countedRun,Qatlib.Concepts.ShadowModels.SampleBudget.qSelect,Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.evaluate_spec,Qatlib.Concepts.ShadowModels.UStatBackend.pairIndexList,List.ofFn_succ,Fin.last]
  simp only [List.mergeSort_eq_insertionSort (r := fun a b : ℚ => a≤b)]
  norm_num [List.insertionSort_cons, List.insertionSort_nil,
    List.orderedInsert_cons, List.orderedInsert_nil]
example : (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.countedRun (fun x y : Bool => if x=y then (1:ℚ) else -1) 2 1
    ![![false,false],![false,true],![true,true]]).1=1 := by
  norm_num [Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.run,Qatlib.Concepts.MonteCarloMean.LayeredMean.nativeRationalMedian,Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.countedRun,Qatlib.Concepts.ShadowModels.SampleBudget.qSelect,Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.evaluate_spec,Qatlib.Concepts.ShadowModels.UStatBackend.pairIndexList,List.ofFn_succ,Fin.last]
  decide
example : (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.countedRun (fun _ _ : Bool => (2:ℚ)) 2 1
    ![![false,false],![false,false],![false,false]]).2.1=3 := by decide
example (h : Bool → Bool → ℚ) (w : Fin 5 → Fin 7 → Bool) :
    (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.countedRun h 7 2 w).2.2≤50000 := by
  simpa using (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.countedRun_spec h 7 2 w).2.2
example (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool) (h : Bool → Bool → ℚ) (n r : ℕ)
    (hn : 2≤n) (hs : ∀ x y,h x y=h y x) (eps : ℝ) (he : 0<eps)
    (hb : Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.varianceBudget p h n≤eps^2/3) :
    (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.blockLaw p n).probEvent (fun w : Fin (2*r+1) → Fin n → Bool =>
      eps < |((Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.countedRun h n r w).1:ℝ)-Qatlib.Concepts.ShadowModels.UStatBackend.pairKernelMean p (fun x y => (h x y:ℝ))|)≤(8/9:ℝ)^r :=
  Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.counted_failure_bound p h n r hn hs eps he hb

example (m : Fin 3 → ℝ) (hm : ∀ x,|m x|≤1) (a b : ℚ) (u : Fin 3 → ℚ)
    (n r : ℕ) (hn : 2≤n) (eps : ℝ) (he : 0<eps)
    (hb : Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.varianceBudget (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.signedRecordLaw m hm) (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionMedian.kernel a b u) n≤eps^2/3) :
    (Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.blockLaw (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.signedRecordLaw m hm) n).probEvent
      (fun w : Fin (2*r+1) → Fin n → Fin 3 × Bool =>
        eps < |((Qatlib.Concepts.ShadowModels.UStatBackend.RationalPairMedian.run (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionMedian.kernel a b u) n r w).1:ℝ)-
          Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator.residualMean m (fun x => (u x:ℝ)) a b|)≤(8/9:ℝ)^r :=
  Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionMedian.actual_failure m hm a b u n r hn eps he hb
end QatlibTests.MedianProgramRegression
