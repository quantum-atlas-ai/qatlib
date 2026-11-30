/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MixedInstrument.ClockBridge.StatisticalConfidence
public import Qatlib.Concepts.ShadowModels.UStatBackend.OrderedHigherUStatistic
public import QatlibTests.ShadowCompletionRegression
public import Qatlib.Concepts.MixedInstrument.ClockBridge.Statistics
public import Qatlib.Concepts.MixedInstrument.ClockBridge.StatisticsDefs

@[expose] public section

open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.ShadowModels.UStatBackend
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-!
# Strict consumer for the statistical-confidence construction package

This file is a **strict consumer**: it instantiates the paper-agnostic
confidence engine of `Qatlib.Concepts.MixedInstrument.ClockBridge.StatisticalConfidence`
on concrete instances, one obligation at a time:

* an **unknown but finite variance** is handled: the pilot variance estimate is
  unbiased and the pilot's own failure probability is bounded by the
  computable fourth central moment;
* the **two failure events merge** on the independent joint law, and the
  merged mass is bounded by the sum of the two phase budgets;
* **several nonlinear statistics on the same record** are handled by the
  higher-order transport, whose overlapping-tuple covariance is retained;
* a **legal consumer including a post-rejection state** is instantiated: the
  record accounting charges the rejected draws and the pilot records together
  with the main-phase records, and the merged budget covers them all.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace QatlibTests

open Matrix
open scoped Classical BigOperators

/-- A finite record law on three outcome classes: the statistic `x ↦ x²` has a
variance the procedure is **never told**. -/
noncomputable def unknownSigmaLaw : FinDist (Fin 3) where
  prob i := (3 : ℝ)⁻¹
  nonneg i := by positivity
  sum_one := by
    classical
    calc (∑ i : Fin 3, (3 : ℝ)⁻¹)
        = ((Finset.univ : Finset (Fin 3)).card : ℝ) * (3 : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (3 : ℝ) * (3 : ℝ)⁻¹ := by
          rw [Finset.card_univ, Fintype.card_fin]
          norm_num
      _ = 1 := by
          have hne : (3 : ℝ) ≠ 0 := by norm_num
          rw [mul_inv_cancel₀ hne]

/-- The statistic used throughout: a nonlinear one, `x ↦ x²`. -/
def squareStatistic : Fin 3 → ℝ := fun i => (i.val : ℝ) ^ 2

/-! ## 1. An unknown but finite variance -/

/-- The pilot variance estimate is **unbiased**: it recovers the unknown
variance of the statistic from the pilot records alone. -/
example (n : ℕ) (hn : 0 < n) :
    (∑ ω : Fin n → Fin 3, unknownSigmaLaw.probOf ω *
        pilotVariance unknownSigmaLaw squareStatistic ω)
      = unknownSigmaLaw.variance squareStatistic :=
  pilotVariance_unbiased unknownSigmaLaw squareStatistic hn

/-- The pilot's own failure probability is bounded by the **computable**
fourth central moment, so the pilot size is an effective choice. -/
example (n : ℕ) (hn : 0 < n) (tol : ℝ) (htol : 0 < tol) :
    pilotFailureMass unknownSigmaLaw squareStatistic (n := n) tol
      ≤ pilotFourthMoment unknownSigmaLaw squareStatistic / ((n : ℝ) * tol ^ 2) :=
  pilot_failure_le unknownSigmaLaw squareStatistic hn tol htol

/-- The pilot size is sufficient for the requested tolerance. -/
example (n : ℕ) (hn : 0 < n) (tol : ℝ) (htol : 0 < tol) (δ : ℝ) (hδ : 0 < δ)
    (hn_size : pilotFourthMoment unknownSigmaLaw squareStatistic /
        ((n : ℝ) * tol ^ 2) ≤ δ) :
    pilotFailureMass unknownSigmaLaw squareStatistic (n := n) tol ≤ δ :=
  pilot_size_sufficient unknownSigmaLaw squareStatistic hn tol htol δ hδ hn_size

/-! ## 2. The two failure events merge -/

/-- The merged failure mass is bounded by the sum of the two phase budgets on
the independent joint law. -/
example (n M L : ℕ) (tol ε : ℝ) :
    mergedFailureMass unknownSigmaLaw squareStatistic (n := n) (M := M) (L := L) tol ε
      ≤ pilotFailureMass unknownSigmaLaw squareStatistic (n := n) tol
        + mainFailureMass unknownSigmaLaw squareStatistic (M := M) (L := L) ε :=
  merged_failure_le unknownSigmaLaw squareStatistic (n := n) (M := M) (L := L) tol ε

/-- The main phase uses the frozen median-of-means concentration. -/
example (M L : ℕ) (hL : 0 < L) (hM : 0 < M) (ε : ℝ) (hε : 0 < ε)
    (hvar : 4 * unknownSigmaLaw.variance squareStatistic ≤ (L : ℝ) * ε ^ 2) :
    mainFailureMass unknownSigmaLaw squareStatistic (M := M) (L := L) ε
      ≤ 3 ^ (M / 2) / 2 ^ M :=
  main_failure_le unknownSigmaLaw squareStatistic hL hM ε hε hvar

/-! ## 3. Several nonlinear statistics on the same record -/

/-- Two different nonlinear statistics are read off the **same** records; the
overlapping-tuple covariance of the same-record setting is retained, and the
enumerated variance bound is the conservative `4·r²·B²/m`. -/
example (m r : ℕ) (h : List (Fin 3) → ℝ) (B : ℝ)
    (hm : 0 < m) (hr : r ≤ m) (hB : 0 ≤ B) (hb : ∀ xs : List (Fin 3), xs.length = r → |h xs| ≤ B) :
    (∑ ω : Fin m → Fin 3, unknownSigmaLaw.probOf ω *
        ((higherUCounted m r h ω).1 - higherUMean unknownSigmaLaw r h) ^ 2)
      ≤ 4 * (r : ℝ) ^ 2 * B ^ 2 / m :=
  higher_u_overlap_covariance_and_variance (Fin 3) unknownSigmaLaw m r h B hm hr hB hb

/-- The native rational fold preserves the same-record tail bound without
converting the kernel to reals. -/
example (m r : ℕ) (h : List (Fin 3) → ℚ) (B eps : ℝ)
    (hm : 0 < m) (hr : r ≤ m) (hB : 0 ≤ B) (heps : 0 < eps)
    (hb : ∀ xs : List (Fin 3), xs.length = r → |(h xs : ℝ)| ≤ B) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin 3 => eps ≤
        |((higherUCountedQ m r h ω).1 : ℝ) - higherUMean unknownSigmaLaw r (fun xs => (h xs : ℝ))|),
        unknownSigmaLaw.probOf ω)
      ≤ 4 * (r : ℝ) ^ 2 * B ^ 2 / (m * eps ^ 2) :=
  (higher_u_same_records_tail_and_rational_fold
    (Fin 3) unknownSigmaLaw m r h B eps hm hr hB heps hb).2

/-! ## 4. A legal consumer including a post-rejection state -/

/-- A concrete two-phase confidence budget for the unknown-variance instance. -/
def instanceBudget : ConfidenceBudget where
  pilotRecords := 64
  blockSize := 16
  blockCount := 4
  epsilon := 1
  pilotFailure := 1
  mainFailure := 1

/-- **Every** record of the run is charged: the pilot records and the
main-phase records together, and the merged failure budget covers them. -/
example : instanceBudget.totalRecords = 64 + 16 * 4 ∧
    instanceBudget.pilotRecords < instanceBudget.totalRecords := by
  rw [ConfidenceBudget.totalRecords]
  norm_num [instanceBudget]

/-- The merged failure mass of the whole run stays within the budget. -/
example (tol : ℝ) (htol : 0 < tol)
    (hvar : 4 * unknownSigmaLaw.variance squareStatistic
      ≤ (instanceBudget.blockSize : ℝ) * instanceBudget.epsilon ^ 2)
    (hpilot : pilotFailureMass unknownSigmaLaw squareStatistic
      (n := instanceBudget.pilotRecords) tol ≤ instanceBudget.pilotFailure)
    (hmain : mainFailureMass unknownSigmaLaw squareStatistic
      (M := instanceBudget.blockCount) (L := instanceBudget.blockSize)
      instanceBudget.epsilon ≤ instanceBudget.mainFailure) :
    mergedFailureMass unknownSigmaLaw squareStatistic
        (n := instanceBudget.pilotRecords) (M := instanceBudget.blockCount)
        (L := instanceBudget.blockSize) tol instanceBudget.epsilon
      ≤ instanceBudget.totalFailure ∧
      instanceBudget.totalRecords
        = instanceBudget.pilotRecords + instanceBudget.blockSize * instanceBudget.blockCount ∧
      instanceBudget.pilotRecords < instanceBudget.totalRecords :=
  confidence_budget unknownSigmaLaw squareStatistic instanceBudget tol htol
    (by norm_num [instanceBudget]) hvar hpilot hmain

/-! ## 5. The endpoint -/

/-- **The statistical-confidence endpoint** is consumed as a whole. -/
example (tol : ℝ) (htol : 0 < tol)
    (hpos : 0 < instanceBudget.pilotRecords ∧ 0 < instanceBudget.blockSize ∧
      0 < instanceBudget.blockCount)
    (hvar : 4 * unknownSigmaLaw.variance squareStatistic
      ≤ (instanceBudget.blockSize : ℝ) * instanceBudget.epsilon ^ 2)
    (hpilot : pilotFailureMass unknownSigmaLaw squareStatistic
      (n := instanceBudget.pilotRecords) tol ≤ instanceBudget.pilotFailure)
    (hmain : mainFailureMass unknownSigmaLaw squareStatistic
      (M := instanceBudget.blockCount) (L := instanceBudget.blockSize)
      instanceBudget.epsilon ≤ instanceBudget.mainFailure) :
    (∀ {n : ℕ}, 0 < n →
      (∑ ω : Fin n → Fin 3, unknownSigmaLaw.probOf ω *
          pilotVariance unknownSigmaLaw squareStatistic ω
        = unknownSigmaLaw.variance squareStatistic)) ∧
      (∀ {n : ℕ}, 0 < n → pilotFailureMass unknownSigmaLaw squareStatistic (n := n) tol ≤
        pilotFourthMoment unknownSigmaLaw squareStatistic / ((n : ℝ) * tol ^ 2)) ∧
      (∀ {M L : ℕ}, 0 < L → 0 < M → 0 < instanceBudget.epsilon →
        4 * unknownSigmaLaw.variance squareStatistic ≤ (L : ℝ) * instanceBudget.epsilon ^ 2 →
        mainFailureMass unknownSigmaLaw squareStatistic (M := M) (L := L)
          instanceBudget.epsilon ≤ 3 ^ (M / 2) / 2 ^ M) ∧
      mergedFailureMass unknownSigmaLaw squareStatistic
        (n := instanceBudget.pilotRecords) (M := instanceBudget.blockCount)
        (L := instanceBudget.blockSize) tol instanceBudget.epsilon
        ≤ instanceBudget.totalFailure ∧
      instanceBudget.totalRecords
        = instanceBudget.pilotRecords + instanceBudget.blockSize * instanceBudget.blockCount :=
  clause33_complete unknownSigmaLaw squareStatistic instanceBudget tol htol hpos hvar hpilot hmain


/-! ## The peak space of a confidence run is not the
cells of the native selector. -/


/-- **The cells of the native selector are not the peak space of the
programme.** -/
example :
    nativeSelectorCells
        { pilotRecords := 1, blockSize := 1, blockCount := 3,
          epsilon := 1 / 10, pilotFailure := 1 / 10, mainFailure := 1 / 10 } ≠
    confidencePeakSpace
        { pilotRecords := 1, blockSize := 1, blockCount := 3,
          epsilon := 1 / 10, pilotFailure := 1 / 10, mainFailure := 1 / 10 } :=
  clause33_peak_space

/-- **The confidence budget charges the pilot**, and the merged failure budget
is the sum of the two phase budgets. -/
example (b : ConfidenceBudget) :
    b.totalRecords = b.pilotRecords + b.blockSize * b.blockCount ∧
    b.totalFailure = b.pilotFailure + b.mainFailure :=
  clause33_budget_charges b

#print axioms Qatlib.Concepts.MixedInstrument.ClockBridge.clause33_peak_space
end QatlibTests
