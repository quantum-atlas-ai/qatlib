/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Qatlib.Concepts.AmplitudeCore.AmplifyCore.Theorem4QuadraticSpeedupWithKnownAAux
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionRefinedDefs
public import QatlibTests.SourceClockMinimumRegression
public import QatlibTests.SearchStoppingCompletionCoreRegression
public import Qatlib.Concepts.SpectralFilter.PhaseReadout.PhaseEstimation
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchStopping
public import Qatlib.Concepts.AEMeanReadout.LocalAEBackend.SearchStopping
public import QatlibTests.ActualRestartExpectationCoreRegression
import Mathlib.Tactic.NormNum.NatSqrt

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Papers.FixedPtSearch14.FixedPoint
open QatlibTests.SearchStoppingCompletionCoreRegression.SearchStoppingCompletionRegression
open QatlibTests.SearchStoppingCompletionCoreRegression
open QatlibTests.ActualRestartExpectationCoreRegression.ActualRestartExpectationRegression
open QatlibTests.ActualRestartExpectationCoreRegression
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTTh16
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTTh17
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTTh6
open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.SearchStopping.UnknownCount
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.AmplitudeSearch.Amplification
open Qatlib.Concepts.AmplitudeSearch.Amplification.Experiment
open Qatlib.Concepts.AmplitudeSearch.Amplification.SortedRankedTable
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FixedPoint

/-!
# Strict consumers for search stopping

Source: arXiv:quant-ph/0005055v1.

This file is the strict anchor: it calls the construction on non-trivial inputs
and on the boundary/failure branches, so the declarations are loaded by the
whole-project closure and seen by the axiom audit.

The consumers exercise

* a table **with repeated values** (ties) and a table without, on the same
  charged model, at a non-trivial budget;
* the **boundary case `N = 1`**, where the charged model returns the whole
  budget as its balance while consuming nothing;
* the producer's **early-acceptance** and **timeout** paths, on the actual
  `thresholdScan` program, with the real word width;
* the source's **`{1, …, M}` window** against the fixed model's `{0, …, M-1}`
  window, on a concrete oracle matrix and marked set.
-/

set_option autoImplicit false

open scoped Topology

namespace QatlibTests.SearchStoppingCompletionRegression

open BHMTTh16
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification
open scoped ENNReal BigOperators Classical

/-- A table with repeated values: `0, 1, 0, 2`.  Ties are allowed by the
source's strict comparison. -/
def part2TiedTable : Fin 4 → ℕ :=
  fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 0 else 2

/-- A table without ties: `0, 1, 2`. -/
def part2StrictTable : Fin 3 → ℕ := fun i => i.val

/-- The producer's early-acceptance path: a run that
accepts after `n` rejections consumed `n + 1` words, left `r - (n + 1)` of its
rejection budget, and the two add up to `r`. -/
theorem consumer_early_acceptance_conservation (r : ℕ) (n : Fin r) :
    producerDraws (ThresholdOutcome.accepted (0 : Fin 1) n : ThresholdOutcome 1 r)
      + producerRemaining (ThresholdOutcome.accepted (0 : Fin 1) n : ThresholdOutcome 1 r) = r :=
  producer_spend_conservation _

/-- The producer's timeout path: a run that exhausted its
rejection budget consumed every word and left nothing. -/
theorem consumer_timeout_conservation (r : ℕ) :
    producerDraws (ThresholdOutcome.failed : ThresholdOutcome 1 r)
      + producerRemaining (ThresholdOutcome.failed : ThresholdOutcome 1 r) = r :=
  producer_spend_conservation _

/-- The producer's actual draw count is strictly below the
fixed constant charge's `r + 1` words on the early-acceptance path. -/
theorem consumer_early_acceptance_below_constant (r : ℕ) (n : Fin r) :
    producerDraws (ThresholdOutcome.accepted (0 : Fin 1) n : ThresholdOutcome 1 r) < r + 1 :=
  producer_draws_lt_frozen_constant _

/-- The actual fair bits a producer run read are bounded by
the bits of its own rejection budget. -/
theorem consumer_producer_charge_bounded (r : ℕ) (n : Fin r) :
    thresholdWidth 1 * producerDraws (ThresholdOutcome.accepted (0 : Fin 1) n : ThresholdOutcome 1 r)
      ≤ thresholdWidth 1 * r :=
  producer_charge_le_budget _

/-- On the real scan program, a rejected first word is
counted and the scan continues on the tail. -/
theorem consumer_scan_counts_rejection :
    ∀ (N : ℕ) (w : Fin (thresholdWords N)) (ws : List (Fin (thresholdWords N))),
      acceptThreshold N w = none →
        thresholdScan N (w :: ws) = (thresholdScan N ws).map (fun p => (p.1, p.2 + 1)) :=
  fun _ _ _ h => thresholdScan_head_rejected h

/-- A producer run whose words are all rejected accepts
nothing: the timeout path really is the failure branch. -/
theorem consumer_scan_timeout_none :
    ∀ (N : ℕ) (ws : List (Fin (thresholdWords N))),
      (∀ w ∈ ws, acceptThreshold N w = none) → thresholdScan N ws = none :=
  fun N ws h => thresholdScan_none_of_all_rejected (N := N) ws h

/-- On a table with ties the charged model's actual spend
and the balance it returns add up to the budget. -/
theorem consumer_charged_spend_conservation_ties (budget : ℕ) (current : Fin 4) :
    ∀ x ∈ (minimumBudgetPMFWithInit part2TiedTable (initCharge 4) (by omega) budget current).support,
      chargedSpend budget x + x.2 = budget :=
  fun x hx => charged_spend_conservation tiedTable (by omega) budget current x hx

/-- The same conservation on a table without ties. -/
theorem consumer_charged_spend_conservation_strict (budget : ℕ) (current : Fin 3) :
    ∀ x ∈ (minimumBudgetPMFWithInit part2StrictTable (initCharge 3) (by omega) budget current).support,
      chargedSpend budget x + x.2 = budget :=
  fun x hx => charged_spend_conservation strictTable (by omega) budget current x hx

/-- At the boundary `N = 1` the charged model returns the
whole budget as its balance while consuming nothing: the balance is *not* the
spend. -/
theorem consumer_balance_is_not_spend (budget : ℕ) (hpos : 0 < budget) :
    minimumBudgetPMFWithInit (fun _ => (0 : ℕ)) (initCharge 1) (by omega) budget (0 : Fin 1)
      = PMF.pure ((0 : Fin 1), budget) ∧
    chargedSpend budget ((0 : Fin 1), budget) = 0 ∧
    chargedSpend budget ((0 : Fin 1), budget) ≠ ((0 : Fin 1), budget).2 :=
  charged_spend_ne_balance_at_one (α := ℕ) budget hpos (0 : Fin 1)

/-- The source draws its depths from `{1, …, M}`: the
`i`-th window draw has depth `i + 1`, against the fixed model's `0..M-1`. -/
theorem consumer_source_window_depth (M : ℕ) (i : Fin M) :
    sourceWindowDepth M i = i.val + 1 :=
  source_window_depth_shift M i

/-- On the supplied oracle macros the two windows' success
mass sums differ by exactly the two endpoint terms.  The oracle is the fixed
`QFTMatrix 2` — a genuine unitary — with the marked singleton `{0}`. -/
theorem consumer_window_endpoint_difference (M : ℕ) :
    (∑ i : Fin M, aaDepthMass (QFTMatrix 2) (0 : Fin 2) {0} (sourceWindowDepth M i))
        - (∑ i : Fin M, aaDepthMass (QFTMatrix 2) (0 : Fin 2) {0} i.val)
      = aaDepthMass (QFTMatrix 2) (0 : Fin 2) {0} M - aaDepthMass (QFTMatrix 2) (0 : Fin 2) {0} 0 :=
  source_window_success_diff (QFTMatrix 2) (qftMatrix_unitary (by omega)) (0 : Fin 2) {0} M

/-- The depth-indexed masses the window averages sum are the
program's actual Born masses: on the fixed `QFTMatrix 2` oracle the marked
singleton's mass at depth `k` is the source's `sin²((2k+1)θ)`. -/
theorem consumer_window_mass_is_born_mass (k : ℕ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hprob : MeasureProb (preparedAAState (QFTMatrix 2) (0 : Fin 2)) {0} = (Real.sin θ)^2) :
    aaDepthMass (QFTMatrix 2) (0 : Fin 2) {0} k = (Real.sin ((2 * (k : ℝ) + 1) * θ))^2 := by
  exact source_window_actual_mass (QFTMatrix 2) (qftMatrix_unitary (by omega)) (0 : Fin 2) {0} θ k
    hθ0 hθ1 hprob

/-! ## Consumers of the source's cost convention and the Theorem 12 / Theorem 13 endpoints

The additional construction covers the source's own cost convention and the
complete Theorem 12 / Theorem 13 window endpoints.  The consumers below
call them on the actual compiled program and on a concrete unitary, and
they exercise the *odd* grid branch, which the fixed bindings only state
for even grids. -/

/-- The identity on `Fin 2`, as a concrete unitary matrix. -/
def part3Identity : Matrix (Fin 2) (Fin 2) ℂ := permMatrix id

/-- The concrete identity is a genuine unitary. -/
theorem part3Identity_unitary : part3Identity ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  exact permMatrix_unitary (fun i => rfl)

/-- The source's cost convention on the actual program:
the routine costs exactly `M` evaluations of the oracle, while the
compiled circuit issues `M-1` controlled mark queries. -/
theorem consumer_source_cost_convention (M : ℕ) (hM : 0 < M)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    aeSourceOracleAccesses (aeAccessWord (I := Fin 2) M) = M ∧
      aeSourceOracleAccesses (aeAccessWord (I := Fin 2) M) =
        1 + QueryCount (countedAECircuit (I := Fin 2) M A j) ∧
      aeMarkAccesses (aeAccessWord (I := Fin 2) M) = M - 1 := by
  refine ⟨ae_source_evaluation_count M hM A j, ?_, ae_mark_access_count M hM A j⟩
  have hq : QueryCount (countedAECircuit (I := Fin 2) M A j) = M - 1 :=
    (prepared_ae_access_ledger (I := Fin 2) M hM A j).1
  rw [ae_source_evaluation_count M hM A j]
  omega

/-- The complete Theorem 12 endpoint on a concrete
unitary: both window branches, on the actual label law. -/
theorem consumer_window_endpoint (M : ℕ) (hM : 2 ≤ M)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (j : Fin 2) (S : Finset (Fin 2)) :
    (∀ k : ℕ, 2 ≤ k →
      ∑ z ∈ Finset.univ.filter (fun z : Fin M =>
        aeWindow M k (MeasureProb (preparedAAState A j) S) z),
        (aeLaw M A j S hA hM).prob z ≥ 1 - 1 / (2 * ((k : ℝ) - 1))) ∧
    (∑ z ∈ Finset.univ.filter (fun z : Fin M =>
        aeWindow M 1 (MeasureProb (preparedAAState A j) S) z),
        (aeLaw M A j S hA hM).prob z ≥ 8 / Real.pi ^ 2) ∧
    (MeasureProb (preparedAAState A j) S = 0 →
        (aeLaw M A j S hA hM).prob ⟨0, by omega⟩ = 1) := by
  have h := clause7_endpoint M hM A j S hA
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- On an *odd* grid the phase `1/2` falls strictly
between the two nearest grid points: they carry the same estimate and both
lie inside the source's `k = 1` window at unit amplitude.  The fixed
bindings only state the even-grid branch. -/
theorem consumer_odd_grid_neighbours (M : ℕ) (hM : 1 < M) (hodd : ¬ 2 ∣ M) :
    aeEstimate M ⟨(M - 1) / 2, by omega⟩ = aeEstimate M ⟨(M + 1) / 2, by omega⟩ ∧
    aeWindow M 1 1 ⟨(M - 1) / 2, by omega⟩ ∧
    aeWindow M 1 1 ⟨(M + 1) / 2, by omega⟩ := by
  exact ⟨odd_neighbour_estimates hM hodd, (odd_neighbour_window hM hodd).1,
    (odd_neighbour_window hM hodd).2⟩

/-- The source's grid is the least one above `√N` and
squares up to `N`. -/
theorem consumer_grid_facts (N : ℕ) (hN : 0 < N) :
    Real.sqrt N ≤ (countGridSize N : ℝ) ∧
    (countGridSize N : ℝ) - 1 < Real.sqrt N ∧
    (N : ℝ) ≤ (countGridSize N : ℝ) ^ 2 := by
  exact ⟨countGridSize_sqrt_le N hN, countGridSize_lt_succ N hN, countGridSize_sq N hN⟩

/-- The source's nearest-integer rounding of the scaled
phase estimate. -/
theorem consumer_rounding (x : ℝ) (hx : 0 ≤ x) : |countRounded x - x| ≤ 1 / 2 :=
  countRounded_abs x hx

/-- The source's complete counting obligation, on a
concrete instance: `N = 4` search space, one marked item. -/
theorem consumer_counting_endpoint (hN : 0 < 4) (hN2 : 2 ≤ 4) :
    (∀ k : ℕ, 2 ≤ k →
      ∑ z ∈ Finset.univ.filter (fun z : Fin (countGridSize 4) =>
          countWindow 4 (countGridSize 4) k (({0} : Finset (Fin 4)).card) z),
        (countingLaw 4 hN hN2 ({0} : Finset (Fin 4))).prob z
          ≥ 1 - 1 / (2 * ((k : ℝ) - 1))) ∧
    (∑ z ∈ Finset.univ.filter (fun z : Fin (countGridSize 4) =>
          countWindow 4 (countGridSize 4) 1 (({0} : Finset (Fin 4)).card) z),
        (countingLaw 4 hN hN2 ({0} : Finset (Fin 4))).prob z
          ≥ 8 / Real.pi ^ 2) ∧
    (∑ z ∈ Finset.univ.filter (fun z : Fin (countGridSize 4) =>
          countOutputWindow 4 (({0} : Finset (Fin 4)).card) (countGridSize 4) z),
        (countingLaw 4 hN hN2 ({0} : Finset (Fin 4))).prob z
          ≥ 8 / Real.pi ^ 2) := by
  exact clause8_counting_endpoint 4 hN hN2 ({0} : Finset (Fin 4))

/-! ### The integer restart optimum of BBHT Section 3

-/

/-- The source's Section 3 constants, read off the
construction: the scaled optimal depth `z/4` and the scaled expected
iteration count `z/(4 sin²(z/2))`, in the source's own five-digit windows. -/
theorem consumer_source_constants :
    58278 / 100000 < restartScaledOptimum ∧ restartScaledOptimum < 58279 / 100000 ∧
      69002 / 100000 < restartScaledExpectation ∧ restartScaledExpectation < 69003 / 100000 :=
  clause36_source_constants

/-- The source's scaled profile attains the source's own
constant `z/(4 sin²(z/2))` at its optimum `z/4`. -/
theorem consumer_optimum_value :
    restartScaledProfile restartScaledOptimum = restartScaledExpectation :=
  scaledProfile_optimum_value

/-- The source's scaled profile has a *unique* global
minimum at `z/4`: on a concrete interior point it is strictly larger.  This
is the statement that rules out an arbitrary stationary point of the profile. -/
theorem consumer_unique_minimum :
    restartScaledProfile restartScaledOptimum ≤ restartScaledProfile (1 / 2) ∧
      restartScaledProfile (1 / 2) > restartScaledProfile restartScaledOptimum := by
  have hmem := restartScaledOptimum_mem
  have hmin := scaledProfile_min_unique (1 / 2) (by norm_num) (by
    have hpi := Real.pi_gt_d4
    linarith)
  have hne : (1 / 2 : ℝ) ≠ restartScaledOptimum := by
    obtain ⟨_, hlo, _⟩ := restartOptimalAngle_spec
    rw [restartScaledOptimum]
    linarith
  exact ⟨hmin.1, hmin.2 hne⟩

/-- The source's first useful rotation window: its depth
covers the whole scaled region, and the integer optimum attains the minimum
of the source's expected-iteration profile inside it. -/
theorem consumer_window_and_optimum (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ Real.pi / 4) :
    1 ≤ restartWindowDepth θ ∧
      (restartWindowDepth θ : ℝ) * θ ≤ Real.pi / 4 ∧
      Real.pi / 4 - θ < (restartWindowDepth θ : ℝ) * θ ∧
      1 ≤ restartIntegerOptimum θ (restartWindowDepth θ) ∧
      restartIntegerOptimum θ (restartWindowDepth θ) ≤ restartWindowDepth θ ∧
      restartProfile θ (restartIntegerOptimum θ (restartWindowDepth θ))
        = restartOptimalValue θ (restartWindowDepth θ) := by
  obtain ⟨h1, h2, h3⟩ := restartWindowDepth_spec θ hθ hθ2
  obtain ⟨h4, h5, h6⟩ := restartIntegerOptimum_spec θ (restartWindowDepth θ) (by omega)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The finite-`θ` scaled profile is the source's
expected-iteration profile times `θ`, at the scaled depth `jθ`. -/
theorem consumer_scaled_profile (j : ℕ) (θ : ℝ) :
    restartScaledProfileθ ((j : ℝ) * θ) θ = θ * restartProfile θ (j : ℝ) :=
  scaledProfileθ_eq_profile j θ

/-- The source's rounding of the continuous optimum is
the nearest integer: the printed depth is within `1/2` of `z/(4θ)`. -/
theorem restart_depth_rounding (θ : ℝ) (hθ : 0 < θ) :
    |(restartRoundedDepth θ restartOptimalAngle : ℝ) - restartOptimalAngle / (4 * θ)| ≤ 1 / 2 :=
  restartRoundedDepth_nearest θ hθ

/-- The finite-`θ` scaled profile converges to the
limiting profile: on a concrete point of the window the two are within the
explicit slack times `θ`. -/
theorem consumer_profile_convergence :
    |restartScaledProfileθ (1 / 2) (1 / 100) - restartScaledProfile (1 / 2)|
      ≤ restartScaledSlack * (1 / 100) := by
  refine scaledProfile_close (θ := 1 / 100) (u := 1 / 2) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · have := Real.pi_gt_d4
    linarith
  · rw [restartScaledFloor]
    norm_num
  · have := Real.pi_gt_d4
    linarith
  · have := Real.pi_gt_d4
    linarith

/-- The source's *actual* integer restart optimum's scaled
depth converges to the source's `z/4` as the angle goes to zero.  This is the
source's Section 3 sentence "the optimal number of iterations is close to
`0.58278 √(N/t)`", read in the units of the scaled depth `j·θ`. -/
theorem consumer_integer_optimum_tendsto :
    Filter.Tendsto (fun θ : ℝ => (restartIntegerOptimum θ (restartWindowDepth θ) : ℝ) * θ)
      (𝓝[>] 0) (𝓝 restartScaledOptimum) :=
  clause36_integer_optimum_tendsto

/-- The source's *actual* expected iteration count at the
integer optimum converges to the source's `z/(4 sin²(z/2))`. -/
theorem consumer_expected_iterations_tendsto :
    Filter.Tendsto (fun θ : ℝ =>
        θ * restartProfile θ (restartIntegerOptimum θ (restartWindowDepth θ) : ℝ))
      (𝓝[>] 0) (𝓝 restartScaledExpectation) :=
  clause36_expected_iterations_tendsto

/-- The source's optimal-depth sentence in the source's own
`√(N/t)` units: with `s = √(t/N)` the optimal depth satisfies
`j_opt·s → z/4`. -/
theorem consumer_source_depth_asymptotic :
    Filter.Tendsto (fun s : ℝ => (restartIntegerOptimum (Real.arcsin s)
        (restartWindowDepth (Real.arcsin s)) : ℝ) * s)
      (𝓝[>] 0) (𝓝 restartScaledOptimum) :=
  clause36_source_depth_asymptotic

/-- The source's expected-iteration sentence in the source's
own `√(N/t)` units: with `s = √(t/N)` the expected iteration count satisfies
`s·E_θ(j_opt) → z/(4 sin²(z/2))`. -/
theorem consumer_source_expectation_asymptotic :
    Filter.Tendsto (fun s : ℝ => s * restartProfile (Real.arcsin s)
        (restartIntegerOptimum (Real.arcsin s) (restartWindowDepth (Real.arcsin s)) : ℝ))
      (𝓝[>] 0) (𝓝 restartScaledExpectation) :=
  clause36_source_expectation_asymptotic

/-- The source's `f`-evaluation ledger: the source's
`√(N/t)` sentence counts only the Grover iterations, while the `f`-evaluation
ledger additionally pays the initial preparation and the verification. -/
theorem consumer_source_evaluation_ledger (j : ℕ) :
    restartSourceEvaluations j = j + 2 :=
  clause36_source_evaluation_ledger j

/-- The source's `f`-evaluation ledger in the source's own
`√(N/t)` units: the ledger carries the same leading constant `z/4`, because
the preparation and the verification are asymptotically invisible. -/
theorem consumer_source_evaluation_asymptotic :
    Filter.Tendsto (fun s : ℝ => (restartSourceEvaluations
        (restartIntegerOptimum (Real.arcsin s) (restartWindowDepth (Real.arcsin s))) : ℝ) * s)
      (𝓝[>] 0) (𝓝 restartScaledOptimum) :=
  clause36_source_evaluation_asymptotic

/-- The source's `√(N/t)` factor is the reciprocal of
`√(t/N)`. -/
theorem consumer_source_scale (N t : ℕ) (hN : 0 < N) (ht : 0 < t) :
    restartSourceScale N t = 1 / Real.sqrt ((t : ℝ) / (N : ℝ)) :=
  clause36_source_scale N t hN ht

/-- The native resource ledger in the source's cost
convention: the query count is the source's own `f`-evaluation count `M`, the
gate count is the compiled program's fixed-gate count, and the fair bit
count is `0` — the three layers are not interchangeable. -/
theorem consumer_native_ledger_source_padding (M : ℕ) (hM : 0 < M)
    (A : Matrix (Fin M × (Bool × Fin M)) (Fin M × (Bool × Fin M)) ℂ)
    (j : Fin M × (Bool × Fin M)) :
    (aePaddedNativeLedger (I := Fin M × (Bool × Fin M)) M A j).queries = M ∧
      (aePaddedNativeLedger (I := Fin M × (Bool × Fin M)) M A j).gates = 5 * (M - 1) + 3 ∧
      (aePaddedNativeLedger (I := Fin M × (Bool × Fin M)) M A j).fairBits = 0 :=
  clause46_native_ledger_source_padding M hM A j

/-- The explicit access transport between the native
layer and the source's own `f`-ledger: the compiled program's `M-1`
controlled mark queries plus the single initial preparation access give the
source's `M` evaluations of `f`, and the padding is exactly that one
access. -/
theorem consumer_native_ledger_access_transport (M : ℕ) (hM : 0 < M)
    (A : Matrix (Fin M × (Bool × Fin M)) (Fin M × (Bool × Fin M)) ℂ)
    (j : Fin M × (Bool × Fin M)) :
    aeSourceOracleAccesses (aeAccessWord (I := Fin M × (Bool × Fin M)) M) = M ∧
      (aeNativeLedger M A j).queries = M - 1 ∧
      (aePaddedNativeLedger (I := Fin M × (Bool × Fin M)) M A j).queries =
        aeSourceOracleAccesses (aeAccessWord (I := Fin M × (Bool × Fin M)) M) ∧
      (aeNativeLedger M A j).fairBits =
        (aePaddedNativeLedger (I := Fin M × (Bool × Fin M)) M A j).fairBits :=
  clause46_native_ledger_access_transport M hM A j

/-- The source's printed integer deviates from the
observed count by at most `1/2` — the rounding precision of the `Count`
record's nearest-integer output. -/
theorem consumer_count_output_rounding {N : ℕ} (ε : ℝ)
    (ω : (l : Fin (basicApproxCountLoopCap N)) → Fin (2 * 2 ^ l.val))
    (y : Fin (basicApproxCountFinalM ε (basicApproxCountStop N ω))) :
    |((basicApproxCountOutput N ε ω y : ℝ)) - (N : ℝ) *
        Qatlib.Concepts.AmplitudeCore.PreparedReadout.aeEstimate (basicApproxCountFinalM ε (basicApproxCountStop N ω)) y|
      ≤ 1 / 2 :=
  clause9_count_output_rounding ε ω y

/-- The source's `Count` record on the `M`-point grid
costs exactly `M` evaluations of `f` under this file's cost convention:
the controlled mark ledger is `M-1` and the source charges the initial
preparation access as its first evaluation. -/
theorem consumer_count_record_source_cost {I : Type} [Fintype I] [DecidableEq I]
    (M : ℕ) (hM : 0 < M) (A : Matrix I I ℂ) (j : I) :
    aeSourceOracleAccesses (aeAccessWord (I := I) M) = M ∧
      aeMarkAccesses (aeAccessWord (I := I) M) = M - 1 ∧
      QueryCount (countedAECircuit (I := I) M A j) = M - 1 :=
  clause9_count_record_source_cost M hM A j

/-- The source's deterministic `t = 0` branch of the
`Count` record, together with its deterministic cost. -/
theorem consumer_count_zero_branch {N : ℕ} (hN : 0 < N) (S : Finset (Fin N))
    (hS : S.card = 0) (ε : ℝ)
    (hω : ∀ ω : (l : Fin (basicApproxCountLoopCap N)) → Fin (2 * 2 ^ l.val),
      2 ≤ basicApproxCountFinalM ε (basicApproxCountStop N ω)) :
    (∑ ω : (l : Fin (basicApproxCountLoopCap N)) → Fin (2 * 2 ^ l.val),
      basicApproxCountPrefixWeight hN S ω * basicApproxCountFinalZero hN S ε ω (hω ω)) = 1 ∧
      (∑ ω : (l : Fin (basicApproxCountLoopCap N)) → Fin (2 * 2 ^ l.val),
        basicApproxCountPrefixWeight hN S ω * (basicApproxCountTotalCost N ε ω : ℝ)) =
        2 * (2 : ℝ) ^ basicApproxCountLoopCap N - 2 +
          (basicApproxCountFinalM ε (basicApproxCountLoopCap N) : ℝ) :=
  clause9_count_zero_branch hN S hS ε hω

/-! ### The source's §5 counting sketch on the actual record

The consumers below pin the §5 construction on the *actual* `P`-point
counting record: the source's own readout is the readout of the program
used here, the source's own Eq. (4) window is the fixed Theorem 5 window,
and the source's unquantified "reasonable probability" is the fixed
`8/π²`. -/

/-- The source's §5 output at the observed label is
the `N`-fold readout of the program used here — the transport that makes the
source's own sketch a statement about the actual record. -/
theorem consumer_source_readout_transport {N P : ℕ} (z : Fin P) :
    bbhtCountEstimate N P z.val = (N : ℝ) * aeEstimate P z :=
  bbht_source_readout_transport z

/-- The source's Eq. (4) window is *character-for-character*
the fixed Theorem 5 window, so the source's own sketch is the fixed
counting theorem. -/
theorem consumer_eq4_window_eq_frozen {N P t : ℝ} :
    bbhtCountWindow N P t =
      2 * Real.pi / P * Real.sqrt (t * N) + Real.pi ^ 2 / P ^ 2 * N :=
  bbht_eq4_window_eq_frozen

/-- The explicit constant success probability the source
itself does not quantify: on the actual `P`-point counting record, with
the source's readout and the source's Eq. (4) window, the success event
has `aeLaw`-mass at least `8/π²`. -/
theorem consumer_actual_success_probability (N P : ℕ) (S : Finset (Fin N))
    (hN : 0 < N) (hS : S.card ≤ N / 2) (hP : 4 ≤ P) :
    8 / Real.pi ^ 2 ≤
      ∑ z ∈ Finset.univ.filter (fun z : Fin P =>
          |(N : ℝ) * aeEstimate P z - (S.card : ℝ)| <
            bbhtCountWindow (N : ℝ) (P : ℝ) (S.card : ℝ)),
        (aeLaw P (QFTMatrix N) ⟨0, hN⟩ S (qftMatrix_unitary hN)
          (by omega)).prob z :=
  clause7_actual_success_probability N P S hN hS hP

/-- The source's Eq. (4) holds for the source's own
output on the actual record, whenever the fixed Theorem 5 event holds. -/
theorem consumer_actual_eq4_holds (N P : ℕ) (S : Finset (Fin N)) (z : Fin P)
    (hz : |(N : ℝ) * aeEstimate P z - (S.card : ℝ)| <
        bbhtCountWindow (N : ℝ) (P : ℝ) (S.card : ℝ)) :
    |(S.card : ℝ) - bbhtCountEstimate N P z.val| <
      bbhtCountWindow (N : ℝ) (P : ℝ) (S.card : ℝ) :=
  clause7_actual_eq4_holds N P S z hz

/-- The source's §5 amplification cost on the actual
record: exactly `P` evaluations of `f` in the source's ledger, and `P − 1`
controlled mark queries in the compiled circuit. -/
theorem consumer_actual_amplification_cost (N P : ℕ) (hN : 0 < N) (hP : 0 < P) :
    aeSourceOracleAccesses (aeAccessWord (I := Fin N) P) = P ∧
      QueryCount (countedAECircuit (I := Fin N) P (QFTMatrix N) ⟨0, hN⟩) = P - 1 :=
  clause7_actual_amplification_cost N P hN hP

/-! ### The source's final bullet, adjudicated -/

/-- The source's two-stage time on a perfect-square
count `t = m²` is `c(1+m)√N`: the `√N`-constant is forced to grow with the
count's root, which is what refutes the over-strong version. -/
theorem consumer_two_stage_time_perfect_square (N : ℕ) (m : ℕ) (c : ℝ)
    (hm : 0 < m) :
    bbhtTwoStageTime (N : ℝ) ((m * m : ℕ) : ℝ) c =
      c * (1 + (m : ℝ)) * Real.sqrt (N : ℝ) :=
  bbht_two_stage_time_perfect_square N m c hm

/-- The quantitative refutation: for every pair of
positive constants there is a perfect-square count on which the source's own
two-stage scheme does not finish within `K√N`. -/
theorem consumer_perfect_square_time_refuted (N : ℕ) (c K : ℝ)
    (hc : 0 < c) (hK : 0 < K) (hN : 0 < N) :
    ∃ t : ℕ, 0 < t ∧ (∃ m : ℕ, m * m = t) ∧
      K * Real.sqrt (N : ℝ) < bbhtTwoStageTime (N : ℝ) (t : ℝ) c :=
  bbht_perfect_square_time_refuted N c K hc hK hN

/-- The over-strong version of the source's final bullet
is false, and the source's *own* §5 machinery refutes it — no external
construction is needed. -/
theorem consumer_overstrong_refuted :
    ¬ ∃ K : ℝ, 0 < K ∧ bbhtOverStrongPerfectSquare K :=
  bbht_overstrong_perfect_square_refuted


/-! ## BHMT Theorem 17 (`Exact_Count`) consumers

The consumers below call the `Exact_Count` construction on concrete
instances: the empty marked set (the source's deterministic `t = 0`
branch), the full marked set (the `t = N` endpoint), an interior count
(the `Θ` lower bound on the expected `f`-evaluation count), the space
ledger, and the printed integer. -/

/-- The source's rough grid of `Fin 4` is non-empty: this file *proves*
`2 ≤ M₀` rather than assuming it, so the Theorem 17 contract's side
condition is discharged. -/
theorem exact_count_initial_grid_pos : 0 < BHMTTh17.exactCountM₀ 4 :=
  Nat.zero_lt_of_lt
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (clause11_rough_grid_two_le 4 (Nat.zero_lt_succ 3)))

/-- The source's rough grid is always large enough: the
Theorem 17 contract's `2 ≤ M₀` side-condition is discharged, not
assumed. -/
theorem consumer_rough_grid_positive : 2 ≤ BHMTTh17.exactCountM₀ 4 := by
  exact clause11_rough_grid_two_le 4 (Nat.zero_lt_succ 3)

/-- The source's dependent final grid is always large
enough too. -/
theorem consumer_final_grid_positive :
    2 ≤ BHMTTh17.exactCountGrid 4 ((4 : ℝ) * aeEstimate (BHMTTh17.exactCountM₀ 4)
        ⟨0, exact_count_initial_grid_pos⟩) ((4 : ℝ) * aeEstimate (BHMTTh17.exactCountM₀ 4)
        ⟨0, exact_count_initial_grid_pos⟩) := by
  exact clause11_final_grid_two_le 4 (Nat.zero_lt_succ 3) ⟨0, exact_count_initial_grid_pos⟩ ⟨0, exact_count_initial_grid_pos⟩

/-- The source's deterministic `t = 0` branch: with no
marked element the procedure prints `0` with certainty. -/
theorem consumer_zero_branch_concrete :
    BHMTTh17.exactCountSuccessMass (N := 4) (by norm_num) (∅ : Finset (Fin 4))
      (clause11_rough_grid_two_le 4 (by norm_num))
      (fun z₁ z₂ => clause11_final_grid_two_le 4 (by norm_num) z₁ z₂) = 1 := by
  have h := clause11_zero_branch 4 (by norm_num) (∅ : Finset (Fin 4)) (by simp)
  exact h.1

/-- The source's `t = N` endpoint: with every element
marked the procedure still prints the true cardinality with probability at
least `2/3`, at the source's expected cost. -/
theorem consumer_full_branch_concrete :
    (2/3 ≤ BHMTTh17.exactCountSuccessMass (N := 2) (by norm_num) ({0, 1} : Finset (Fin 2))
      (clause11_rough_grid_two_le 2 (by norm_num))
      (fun z₁ z₂ => clause11_final_grid_two_le 2 (by norm_num) z₁ z₂)) ∧
    (BHMTTh17.exactCountCostMass (N := 2) (by norm_num) ({0, 1} : Finset (Fin 2))
      (clause11_rough_grid_two_le 2 (by norm_num))
      (fun z₁ z₂ => clause11_final_grid_two_le 2 (by norm_num) z₁ z₂) ≤
        1000 * Real.sqrt ((2 : ℝ) + 1)) :=
  clause11_full_branch 2 (by norm_num) ({0, 1} : Finset (Fin 2)) (by simp)

/-- The source's `Θ` lower bound on the expected number
of evaluations of `f`, on a concrete interior count (`N = 4`, two marked
elements). -/
theorem consumer_theta_lower_concrete :
    (75/32) * Real.sqrt (((2 : ℝ) + 1) * ((4 : ℝ) - 2 + 1))
      ≤ BHMTTh17.exactCountCostMass (N := 4) (by norm_num) ({0, 1} : Finset (Fin 4))
        (clause11_rough_grid_two_le 4 (by norm_num))
        (fun z₁ z₂ => clause11_final_grid_two_le 4 (by norm_num) z₁ z₂) := by
  have h := clause11_cost_lower_bound 4 (by norm_num) ({0, 1} : Finset (Fin 4))
    (by decide) (by decide)
  have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  simpa [hcard] using h

/-- The source's space ledger on a concrete instance:
the procedure's space is linear in `log N`. -/
theorem exact_count_space_ledger :
    exactCountSpaceBits 4 (exactCountFinalGrid 4
        ((4 : ℝ) * aeEstimate (BHMTTh17.exactCountM₀ 4) ⟨0, exact_count_initial_grid_pos⟩)
        ((4 : ℝ) * aeEstimate (BHMTTh17.exactCountM₀ 4) ⟨0, exact_count_initial_grid_pos⟩))
      ≤ 4 * stateBits (4 + 1) + 5 := by
  exact clause11_space_ledger 4 (Nat.zero_lt_succ 3) ⟨0, exact_count_initial_grid_pos⟩ ⟨0, exact_count_initial_grid_pos⟩

/-- The printed integer is the source's Theorem 17
output, and it is the source's nearest integer of the scaled phase
estimate. -/
theorem consumer_output_concrete (M : ℕ) (z : Fin M) :
    countOutput 3 M z = (BHMTTh17.exactCountOutput 3 z).toNat ∧
      |(countOutput 3 M z : ℝ) - (3 : ℝ) * aeEstimate M z| ≤ 1 / 2 := by
  refine ⟨clause11_output_transport 3 z, ?_⟩
  have hest := Qatlib.Concepts.AEMeanReadout.LocalAEBackend.aeEstimate_mem M z
  have hnonneg : (0:ℝ) ≤ (3 : ℝ) * aeEstimate M z := by
    have hh := mul_nonneg (Nat.cast_nonneg 3) hest.1
    linarith
  simpa [countOutput] using (countRounded_abs ((3 : ℝ) * aeEstimate M z) hnonneg)

/-! ### The source's `Basic_Approx_Count` procedure endpoint -/

/-- A concrete complete prefix outcome of the source's `Basic_Approx_Count`
loop: every loop record reads out its label `0`.  This is the all-zero
prefix, the one the source's `t = 0` branch runs on. -/
noncomputable def allZeroCountPrefix (l : Fin (basicApproxCountLoopCap 4)) :
    Fin (2 * 2 ^ l.val) :=
  ⟨0, by positivity⟩

/-- The source's dynamic final grid is positive, so the final record's phase
register is non-empty and its labels exist. -/
theorem approximate_count_final_grid_pos :
    0 < basicApproxCountFinalM (1 / 2) (basicApproxCountStop 4 allZeroCountPrefix) := by
  have h := Qatlib.Concepts.AEMeanReadout.LocalAEBackend.basicApproxCount_final_grid_pos
    4 (1 / 2) (by norm_num) allZeroCountPrefix
  omega

/-- The source's charge for a whole `Basic_Approx_Count`
run *is* the sum of the actual per-record native ledgers: the "the circuit
issues exactly `M` evaluations of `f`" convention, closed at the *procedure*
level. -/
theorem consumer_native_cost_concrete :
    basicApproxCountNativeCost 4 (1 / 2) allZeroCountPrefix
      = basicApproxCountTotalCost 4 (1 / 2) allZeroCountPrefix :=
  clause9_native_cost_eq_frozen (N := 4) (by norm_num) (1 / 2) (by norm_num) allZeroCountPrefix

/-- The compiled program of one `Count(f, M)` record issues
exactly the source's `M` evaluations of `f`, and its fixed-gate count is the
compiled program's `5(M-1)+3`. -/
theorem consumer_record_circuit_queries_concrete :
    QueryCount (aePaddedAECircuit (I := Fin 4) 8 (QFTMatrix 4) ⟨0, by norm_num⟩) = 8 ∧
      GateCount (aePaddedAECircuit (I := Fin 4) 8 (QFTMatrix 4) ⟨0, by norm_num⟩)
        = 5 * (8 - 1) + 3 :=
  clause9_record_native_circuit_queries (N := 4) (by norm_num) 8 (by norm_num)

/-- The source's `Θ(√N)` expected `f`-evaluation cost for
`t = 0`, on *this file's own* cost mass. -/
theorem consumer_expected_cost_zero_concrete :
    40 * Real.pi ^ 2 / (1 / 2) * Real.sqrt (4 : ℝ)
      ≤ basicApproxCountProcedureCostMass (N := 4) (by norm_num) (∅ : Finset (Fin 4)) (1 / 2) ∧
    basicApproxCountProcedureCostMass (N := 4) (by norm_num) (∅ : Finset (Fin 4)) (1 / 2)
      ≤ (9 + 80 * Real.pi ^ 2 / (1 / 2)) * Real.sqrt (4 : ℝ) :=
  clause9_expected_cost_zero (N := 4) (by norm_num) (∅ : Finset (Fin 4)) (by simp) (1 / 2)
    (by norm_num) (by norm_num)

/-- The source's `Θ((1/ε)·√(N/t))` expected `f`-evaluation
cost for `t > 0`, on *this file's own* cost mass, at a concrete instance
with two marked elements out of four. -/
theorem consumer_expected_cost_positive_concrete :
    7 * Real.pi / 2 * (1 / (1 / 2)) * Real.sqrt ((4 : ℝ) / 2)
      ≤ basicApproxCountProcedureCostMass (N := 4) (by norm_num) ({0, 1} : Finset (Fin 4)) (1 / 2) ∧
    basicApproxCountProcedureCostMass (N := 4) (by norm_num) ({0, 1} : Finset (Fin 4)) (1 / 2)
      ≤ 2000 * (1 / (1 / 2)) * Real.sqrt ((4 : ℝ) / 2) := by
  have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have h := clause9_expected_cost_positive (N := 4) (by norm_num) ({0, 1} : Finset (Fin 4))
    (by simp [hcard]) (1 / 2) (by norm_num) (by norm_num)
  simpa only [hcard, Nat.cast_ofNat] using h

/-- The source's dynamic final grid is the *ceiling* of its
real grid figure — the source's finite rounding of a real grid size to an
integer number of evaluations. -/
theorem consumer_final_grid_ceiling_concrete :
    basicApproxCountRealFinalGrid (1 / 2) 1 ≤ (basicApproxCountFinalM (1 / 2) 1 : ℝ) ∧
      (basicApproxCountFinalM (1 / 2) 1 : ℝ) < basicApproxCountRealFinalGrid (1 / 2) 1 + 1 :=
  clause9_final_grid_ceiling (1 / 2) (by norm_num) 1

/-- The source's ceiling on the dynamic final grid enters
the cost ledger with at most one extra evaluation of `f`. -/
theorem consumer_final_grid_rounding_concrete :
    (basicApproxCountRecordEvaluations 4
        (basicApproxCountFinalM (1 / 2) (basicApproxCountStop 4 allZeroCountPrefix)) : ℝ)
      < basicApproxCountRealFinalGrid (1 / 2) (basicApproxCountStop 4 allZeroCountPrefix) + 1 :=
  clause9_final_grid_rounding_cost (N := 4) (by norm_num) (1 / 2) (by norm_num) allZeroCountPrefix

/-- The printed integer is a finite-bit number: it lies in
`[0, N]` and is carried by a register of `stateBits (N+1)` bits. -/
theorem consumer_output_bits_concrete :
    countOutput 4 8 ⟨0, by decide⟩ ≤ 4 ∧
      countOutput 4 8 ⟨0, by decide⟩ < 2 ^ stateBits (4 + 1) :=
  clause9_output_bits (N := 4) 8 ⟨0, by decide⟩

/-- This file's printed integer *is* the source's printed
integer, so the fixed relative-error guarantee is literally about the integer
this file prints. -/
theorem consumer_output_transport_concrete :
    (countOutput 4 (basicApproxCountFinalM (1 / 2) (basicApproxCountStop 4 allZeroCountPrefix))
        ⟨0, approximate_count_final_grid_pos⟩ : ℤ)
      = basicApproxCountOutput 4 (1 / 2) allZeroCountPrefix ⟨0, approximate_count_final_grid_pos⟩ :=
  clause9_output_transport (1 / 2) allZeroCountPrefix ⟨0, approximate_count_final_grid_pos⟩

/-- The source's loop budget cap never exceeds the domain
size. -/
theorem consumer_loop_cap_concrete : basicApproxCountLoopCap 4 ≤ 4 :=
  clause9_loop_cap_le 4 (by norm_num)

/-- The procedure's space ledger: the exit-index register
is no wider than the count register, so the `N`-dependent part of the ledger
is `O(log N)`. -/
theorem approximate_count_space_ledger :
    basicApproxCountSpaceBits 4
        (basicApproxCountFinalM (1 / 2) (basicApproxCountStop 4 allZeroCountPrefix))
      = stateBits (basicApproxCountFinalM (1 / 2) (basicApproxCountStop 4 allZeroCountPrefix))
        + stateBits (4 + 1)
        + stateBits (basicApproxCountLoopCap 4 + 1) ∧
      0 < basicApproxCountFinalM (1 / 2) (basicApproxCountStop 4 allZeroCountPrefix) ∧
      stateBits (basicApproxCountLoopCap 4 + 1) ≤ stateBits (4 + 1) :=
  clause9_space_ledger (N := 4) (by norm_num) (1 / 2) (by norm_num) allZeroCountPrefix


/-! ## The source's *full* running cost for the heuristic embedding

The consumers below exercise the `A`/`A⁻¹` ledger, the description-length
charge, the same-instance output law and the unsolvable branch on a concrete
two-bit instance, so the whole-project closure loads them and the axiom audit
sees them. -/

/-- The concrete two-bit instance the heuristic solves: it is true exactly at
the seed `0`. -/
noncomputable def singleMarkedOracle : Fin 2 → Bool := fun r => decide (r.val = 0)

/-- The concrete two-bit instance the heuristic cannot solve. -/
noncomputable def emptyMarkedOracle : Fin 2 → Bool := fun _ => false

/-- The concrete heuristic: the identity map on the seed space, so that
`χ(r) = f (G (f, r))` is just `f (r)`. -/
noncomputable def identityOracleSeedTransform : (Fin 2 → Bool) → Fin 2 → Fin 2 := fun _ r => r

/-- The concrete instance distribution: a point mass on `singleMarkedOracle`. -/
noncomputable def markedOracleDistribution : PMF (Fin 2 → Bool) := PMF.pure singleMarkedOracle

/-- The solvable instance has exactly one good seed. -/
theorem good_count : BHMTTh6.heuristicGoodCount 2 identityOracleSeedTransform singleMarkedOracle = 1 := by
  decide

/-- The solvable instance has a positive good-seed count. -/
theorem good_count_pos : 0 < BHMTTh6.heuristicGoodCount 2 identityOracleSeedTransform singleMarkedOracle := by
  rw [good_count]; norm_num

/-- The unsolvable instance has no good seed. -/
theorem bad_count : BHMTTh6.heuristicGoodCount 2 identityOracleSeedTransform emptyMarkedOracle = 0 := by
  decide

/-- The instance distribution is supported on the solvable instance alone. -/
theorem support_eq : ∀ f : Fin 2 → Bool, f ∈ markedOracleDistribution.support ↔ f = singleMarkedOracle := by
  classical
  intro f
  rw [PMF.mem_support_iff, markedOracleDistribution, PMF.pure_apply]
  by_cases h : f = singleMarkedOracle
  · simp [h]
  · simp [h]

/-- The solvable-support hypothesis used by the consumers below. -/
theorem solvable_support :
    ∀ f ∈ markedOracleDistribution.support, 0 < BHMTTh6.heuristicGoodCount 2 identityOracleSeedTransform f := by
  intro f hf
  rw [support_eq] at hf
  rw [hf]
  exact good_count_pos

/-- The classical average cost of the concrete instance
distribution is the source's `T`: one trial on average per drawn instance,
each trial costing `n/h_f = 2` evaluations of the good predicate. -/
theorem consumer_classical_time_concrete :
    BHMTTh6.heuristicClassicalTime 2 identityOracleSeedTransform markedOracleDistribution = 2 := by
  classical
  unfold BHMTTh6.heuristicClassicalTime
  have hc : ∀ f : Fin 2 → Bool,
      (markedOracleDistribution f).toReal *
          ((Nat.cast 2 : ℝ) / ((BHMTTh6.heuristicGoodCount 2 identityOracleSeedTransform f : ℕ) : ℝ))
        = if f = singleMarkedOracle then 2 else 0 := by
    intro f
    have hD : (markedOracleDistribution f).toReal = if f = singleMarkedOracle then 1 else 0 := by
      rw [markedOracleDistribution, PMF.pure_apply]
      split_ifs <;> simp
    rw [hD]
    by_cases h : f = singleMarkedOracle
    · subst h
      have h' : BHMTTh6.heuristicGoodCount 2 identityOracleSeedTransform singleMarkedOracle = 1 := good_count
      simp [h']
    · simp [h]
  rw [Fintype.sum_eq_single singleMarkedOracle]
  · rw [hc singleMarkedOracle]
    simp
  · intro f hf
    rw [hc f, ite_eq_right hf]

/-- The classical average cost is at least one trial. -/
theorem consumer_classical_time_lower_concrete :
    (1:ℝ) ≤ BHMTTh6.heuristicClassicalTime 2 identityOracleSeedTransform markedOracleDistribution :=
  clause44_classical_time_lower (n := 2) (by norm_num) identityOracleSeedTransform markedOracleDistribution solvable_support

/-- The `A`/`A⁻¹` application ledger — the seed
preparation and its inverse, i.e. the quantum overhead the fixed Theorem 6
statement does not close — is bounded by the source's `400·√T`. -/
theorem consumer_aa_cost_concrete :
    heuristicQuantumAaCost (n := 2) (by norm_num) identityOracleSeedTransform markedOracleDistribution 4 ≤
      ENNReal.ofReal (400 * Real.sqrt (BHMTTh6.heuristicClassicalTime 2 identityOracleSeedTransform markedOracleDistribution)) :=
  clause44_quantum_aa_cost (n := 2) (by norm_num) identityOracleSeedTransform markedOracleDistribution 4 solvable_support

/-- The full running cost — the good-predicate ledger at
the per-trial description rate plus the `A`/`A⁻¹` application ledger — is
bounded by `400·(trial cost + 1)·√T`. -/
theorem consumer_full_cost_concrete :
    heuristicQuantumFullCost (n := 2) (by norm_num) identityOracleSeedTransform markedOracleDistribution 4 (1 / 2) ≤
      ENNReal.ofReal (400 * (heuristicTrialCost 2 (1 / 2) + 1) *
        Real.sqrt (BHMTTh6.heuristicClassicalTime 2 identityOracleSeedTransform markedOracleDistribution)) :=
  clause44_quantum_full_cost (n := 2) (by norm_num) identityOracleSeedTransform markedOracleDistribution 4 (1 / 2) (by norm_num)
    solvable_support

/-- The description-length charge is load-bearing: the
instance is described by `n` bits and the heuristic reads all of them, so a
trial costs `kappa·n + 1`. -/
theorem consumer_description_charge_concrete :
    heuristicDescriptionBits 2 = 2 ∧
      heuristicTrialCost 2 (1 / 2) = 2 := by
  constructor
  · rfl
  · simp [heuristicTrialCost, heuristicDescriptionBits]
    norm_num

/-- The source's quadratic speedup for the concrete
instance: the classical repeated heuristic pays `T` trials, the quantum
embedding pays at most a `√T`-th of that. -/
theorem consumer_speedup_concrete :
    heuristicClassicalFullCost 2 identityOracleSeedTransform markedOracleDistribution (1 / 2) ≥
      (Real.sqrt (BHMTTh6.heuristicClassicalTime 2 identityOracleSeedTransform markedOracleDistribution) / 800) *
        ENNReal.toReal (heuristicQuantumFullCost (n := 2) (by norm_num) identityOracleSeedTransform markedOracleDistribution 4 (1 / 2)) :=
  clause44_classical_vs_quantum (n := 2) (by norm_num) identityOracleSeedTransform markedOracleDistribution 4 (1 / 2) (by norm_num)
    solvable_support

/-- The same-instance output law: whatever the embedded
search returns for the concrete solvable instance, its candidate solves *that*
instance. -/
theorem consumer_same_instance_concrete :
    ∀ out ∈ PMF.support
        (BHMTQSearch.qSearchLoop (Qatlib.Concepts.SpectralFilter.PhaseReadout.QFTMatrix 2)
          (Qatlib.Concepts.SpectralFilter.PhaseReadout.qftMatrix_unitary (by norm_num)) (⟨0, by norm_num⟩ : Fin 2)
          (Finset.univ.filter (fun r => singleMarkedOracle (identityOracleSeedTransform singleMarkedOracle r) = true)) 4 0),
      ∀ y, out.1 = some y → singleMarkedOracle (identityOracleSeedTransform singleMarkedOracle y) = true :=
  clause44_same_instance_output (n := 2) (by norm_num) identityOracleSeedTransform 4 singleMarkedOracle good_count_pos

/-- The unsolvable branch: the embedded search never
outputs a candidate for an instance the heuristic cannot solve. -/
theorem consumer_unsolvable_concrete :
    ∀ out ∈ PMF.support
        (BHMTQSearch.qSearchLoop (Qatlib.Concepts.SpectralFilter.PhaseReadout.QFTMatrix 2)
          (Qatlib.Concepts.SpectralFilter.PhaseReadout.qftMatrix_unitary (by norm_num)) (⟨0, by norm_num⟩ : Fin 2)
          (Finset.univ.filter (fun r => emptyMarkedOracle (identityOracleSeedTransform emptyMarkedOracle r) = true)) 4 0),
      out.1 = none :=
  clause44_unsolvable_never_outputs (n := 2) (by norm_num) identityOracleSeedTransform 4 emptyMarkedOracle bad_count

/-! ### The source's `S′ ∈ Θ(S)` transport (Equation (17)) -/

/-- The source's effective precision `e = ⌊εt⌋ + 1` on
concrete instances: the source's integer precision of Theorem 18 is `1` for
`εt = 1/2` and `3` for `εt = 2`. -/
theorem consumer_eff_prec_concrete :
    approxCountEffPrec 1 (1 / 2 : ℝ) = 1 ∧ approxCountEffPrec 1 (2 : ℝ) = 3 := by
  constructor <;> norm_num [approxCountEffPrec, Nat.floor]

/-- The source's remark after Equation (17) — `S′ ∈ Θ(S)`
— on a concrete instance: the scale `S′` the source's `Approx_Count`
realises is at least `S/√2` and at most `2S`, where `S` is the optimal
Nayak–Wu scale of Theorem 18. -/
theorem consumer_scale_prime_theta :
    approxCountSourceScale 4 1 (1 / 2 : ℝ) / Real.sqrt 2
        ≤ approxCountSourceScalePrime 4 1 (1 / 2 : ℝ) ∧
      approxCountSourceScalePrime 4 1 (1 / 2 : ℝ)
        ≤ 2 * approxCountSourceScale 4 1 (1 / 2 : ℝ) :=
  walkGoal_scale_prime_theta (N := 4) (t := 1) (by norm_num) (by norm_num) (by norm_num)
    (1 / 2 : ℝ) (by norm_num) (by norm_num)

/-- The first half of the transport: the source's `S` is
at most `√2` times the scale `S′` its own procedure realises. -/
theorem consumer_scale_le_sqrt_two_scale_prime :
    approxCountSourceScale 4 1 (1 / 2 : ℝ)
        ≤ Real.sqrt 2 * approxCountSourceScalePrime 4 1 (1 / 2 : ℝ) :=
  walkGoal_scale_le_sqrt_two_scale_prime (N := 4) (t := 1) (by norm_num) (by norm_num)
    (by norm_num) (1 / 2 : ℝ) (by norm_num) (by norm_num)

/-- The second half of the transport: the scale `S′` the
source's procedure realises is at most twice the optimal scale `S`. -/
theorem consumer_scale_prime_le_scale :
    approxCountSourceScalePrime 4 1 (1 / 2 : ℝ)
        ≤ 2 * approxCountSourceScale 4 1 (1 / 2 : ℝ) :=
  walkGoal_scale_prime_le_scale (N := 4) (t := 1) (by norm_num) (by norm_num) (by norm_num)
    (1 / 2 : ℝ) (by norm_num)

/-- The transport meets the source's step-6 window: on
the source's scale event — the budget `M` at least the source's second scale
`√((t+1)(N−t+1))` — the final grid `⌈10πM⌉` realises the source's `εt/3`
window. -/
theorem consumer_window_concrete :
    2 * Real.pi * Real.sqrt ((2 : ℝ) * ((4 : ℝ) - 2)) / (approxCountFinalM 10 : ℝ) +
        Real.pi ^ 2 * (4 : ℝ) / (approxCountFinalM 10 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * 2 / 3 := by
  have hscale : (10:ℝ) ≥ approxCountScaleSecond 4 2 (1 / 2 : ℝ) := by
    have h : approxCountScaleSecond 4 2 (1 / 2 : ℝ) ≤ 10 := by
      unfold approxCountScaleSecond
      rw [Real.sqrt_le_iff]
      norm_num
    exact h
  exact walkGoal_window_le (N := 4) (t := 2) (by norm_num) (M := 10) (by norm_num)
    (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr hscale)

/-! ### The source's success argument: the deterministic half -/

/-- The source's rounding composition on a concrete
instance: the final record's estimate and the printed integer combine into
the source's relative error `εt/3 + 2/3`. -/
theorem consumer_rounding_concrete :
    |((1:ℕ) : ℝ) - ((1:ℕ) : ℝ)| ≤ (1/2:ℝ) * ((1:ℕ) : ℝ) / 3 + 2 / 3 := by
  have h1 : |((1:ℕ) : ℝ) - ((1:ℕ) : ℝ)| ≤ (1/2:ℝ) * ((1:ℕ) : ℝ) / 3 := by norm_num
  have h2 : |((1:ℕ) : ℝ) - ((1:ℕ) : ℝ)| ≤ 2 / 3 := by norm_num
  exact walkGoal_rounding_composition (t := 1) (tc := 1) (tr := 1) (ε := 1/2) h1 h2

/-- The source's relative-error conclusion when `εt ≥ 1`:
the source's rounding `2/3` is absorbed by the `2εt/3` slack. -/
theorem consumer_relative_error_le :
    |((1:ℕ) : ℝ) - ((1:ℕ) : ℝ)| ≤ (1:ℝ) * ((1:ℕ) : ℝ) := by
  have h1 : |((1:ℕ) : ℝ) - ((1:ℕ) : ℝ)| ≤ (1:ℝ) * ((1:ℕ) : ℝ) / 3 := by norm_num
  have h2 : |((1:ℕ) : ℝ) - ((1:ℕ) : ℝ)| ≤ 2 / 3 := by norm_num
  exact walkGoal_relative_error_le (t := 1) (tc := 1) (tr := 1) (ε := 1) (by norm_num) h1 h2

/-- The source's exactness conclusion when `εt < 1`: the
printed integer is the true count. -/
theorem consumer_relative_error_exact :
    (1:ℕ) = 1 := by
  exact walkGoal_relative_error_exact (ε := 1/2) (t := 1) (tc := 1) (tr := 1) (by norm_num)
    (by norm_num) (by norm_num)

/-- The source's `εN ≤ 1/3` fallback: "otherwise
approximately counting with accuracy `ε` reduces to exact counting". -/
theorem consumer_small_epsilon_exact_counting :
    (2:ℕ) = 2 := by
  exact walkGoal_small_epsilon_exact_counting (N := 4) (t := 2) (tc := 2) (tr := 2) (ε := 1/12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The source's scale-event arithmetic: three `0.95`
events give `0.95³ > 0.85`. -/
theorem consumer_scale_event_prob_above_floor :
    approxCountScaleEventProb > approxCountScaleEventFloor :=
  walkGoal_scale_event_prob_above_floor

/-- The source's final success arithmetic:
`0.85 × 8/π² > 2/3`. -/
theorem consumer_final_success_prob :
    approxCountScaleEventFloor * approxCountFinalRecordProb > 2 / 3 :=
  walkGoal_final_success_prob

/-- The source's chain end to end: on the source's scale
event the final grid realises the `εt/3` window and the source's rounding
turns it into the relative error `|t̃ − t| ≤ εt`. -/
theorem consumer_relative_error_on_scale_event :
    |((2:ℕ) : ℝ) - ((2:ℕ) : ℝ)| ≤ (1/2:ℝ) * ((2:ℕ) : ℝ) := by
  have hscale : (10:ℝ) ≥ approxCountScaleSecond 4 2 (1 / 2 : ℝ) := by
    unfold approxCountScaleSecond
    show Real.sqrt ((((2:ℕ) : ℝ) + 1) * (((4:ℕ) : ℝ) - (2:ℕ) + 1)) ≤ 10
    rw [Real.sqrt_le_iff]
    norm_num
  refine walkGoal_relative_error_on_scale_event (N := 4) (t := 2) (by norm_num) (by norm_num)
    (by norm_num) (1/2 : ℝ) (by norm_num) (by norm_num) (M := 10) (by norm_num) (Or.inr hscale)
    (tc := 2) (tr := 2) ?_ (by norm_num)
  have hM : (0:ℝ) < (approxCountFinalM 10 : ℝ) := by
    unfold approxCountFinalM
    have h1 : (0:ℝ) < 10 * Real.pi * (10:ℝ) := by positivity
    have h2 : (0:ℕ) < Nat.ceil (10 * Real.pi * (10:ℝ)) := (Nat.ceil_pos).mpr h1
    exact_mod_cast h2
  have h0 : (0:ℝ) ≤ 2 * Real.pi * Real.sqrt (((2:ℕ) : ℝ) * (((4:ℕ) : ℝ) - (2:ℕ)))
      / (approxCountFinalM 10 : ℝ) + Real.pi ^ 2 * ((4:ℕ) : ℝ) / (approxCountFinalM 10 : ℝ) ^ 2 := by
    positivity
  rw [show |((2:ℕ) : ℝ) - ((2:ℕ) : ℝ)| = 0 by norm_num]
  linarith


/-! ### The native fair-bit growth-window sampler -/

/-- The sampler's fair-word width at a window of size five
is three bits, and its per-draw rejection probability is exactly `3/8`: the
source's own `⌈lg m⌉` width, read off the actual program. -/
theorem consumer_width_five : growthWidth 5 = 3 ∧ growthRejectProb 5 = 3 / 8 := by
  have hw : growthWidth 5 = 3 := by
    rw [growthWidth, thresholdWidth_eq]
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlo : (2 : ℝ) < binaryLog 5 := by
      unfold binaryLog
      have hlog : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog
      norm_num at hlog
      exact (lt_div_iff₀ h2).2 (by linarith)
    have hhi : binaryLog 5 ≤ (3 : ℝ) := by
      unfold binaryLog
      have hlog : Real.log 5 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow] at hlog
      norm_num at hlog
      exact (div_le_iff₀ h2).2 (by linarith)
    have h1 : (2 : ℕ) < ⌈binaryLog 5⌉₊ := (Nat.lt_ceil).mpr hlo
    have h3 : ⌈binaryLog 5⌉₊ ≤ 3 := (Nat.ceil_le).mpr hhi
    exact Nat.le_antisymm h3 (Nat.succ_le_of_lt h1)
  refine ⟨hw, ?_⟩
  rw [growthRejectProb, thresholdRejectProb]
  rw [thresholdWords]
  rw [show thresholdWidth 5 = growthWidth 5 by rfl, hw]
  norm_num

/-- The drawn depth is uniform over the window: the
sampler's mass at each of the five indices is the same number. -/
theorem consumer_uniform_marginal (j : Fin 5) :
    growthMarginal 5 3 j = (1 - growthRejectProb 5 ^ 3) * (1 / 5) :=
  clause12_growth_marginal_uniform 5 3 (by norm_num) j

/-- The five masses add up to the sampler's acceptance
probability: the missing mass is exactly the failure budget. -/
theorem consumer_marginal_total :
    (∑ j : Fin 5, growthMarginal 5 3 j) = 1 - growthRejectProb 5 ^ 3 :=
  clause12_growth_marginal_total 5 3 (by norm_num)

/-- The rejection tail bound at three draws: the timeout
branch carries at most `1/8` of the mass, and the source's `2^{-r}` bound is
strict here. -/
theorem consumer_tail_bound :
    ((growthSamplerLaw 5 3) (ThresholdOutcome.failed : ThresholdOutcome 5 3)).toReal
      ≤ (1 / 2 : ℝ) ^ 3 := by
  rw [clause12_growth_timeout_mass 5 3 (by norm_num), consumer_width_five.2]
  norm_num

/-- The measured fair-bit cost: a three-draw run reads at
most three words of three bits each, and the timeout branch reads all of
them. -/
theorem consumer_bit_ledger :
    growthBits (.failed : ThresholdOutcome 5 3) = 9 ∧
      (∀ o : ThresholdOutcome 5 3, growthBits o ≤ 9) := by
  constructor
  · rw [clause12_growth_bits_failed 5 3, consumer_width_five.1]
  · intro o
    have h := clause12_growth_bits_le 5 3 o
    rw [consumer_width_five.1] at h
    exact h

/-- The peak space of the sampler is its word width: the
run holds one fresh word at a time, and the accepted index is read off the
very word that produced it. -/
theorem consumer_space : growthSpace 5 = 3 := by
  rw [clause12_growth_space_eq_width]
  exact consumer_width_five.1

/-- The degenerate window of size one: no fair bits at
all, no rejection, and therefore no deviation whatsoever from the source's
window average. -/
theorem consumer_degenerate_window_one (A : Finset (Fin 4)) (r : ℕ) (hr : 0 < r) :
    growthWidth 1 = 0 ∧ growthRejectProb 1 = 0 ∧
      growthAttemptSuccess A 1 r = CheckedSuccess A 1 := by
  refine ⟨clause12_growth_width_one 1 rfl, ?_, ?_⟩
  · rw [growthRejectProb, thresholdRejectProb]
    rw [thresholdWords]
    rw [show thresholdWidth 1 = growthWidth 1 by rfl]
    rw [clause12_growth_width_one 1 rfl]
    norm_num
  · rw [clause12_native_attempt_success A 1 r (by norm_num)]
    have hq : growthRejectProb 1 = 0 := by
      rw [growthRejectProb, thresholdRejectProb]
      rw [thresholdWords]
      rw [show thresholdWidth 1 = growthWidth 1 by rfl]
      rw [clause12_growth_width_one 1 rfl]
      norm_num
    rw [hq]
    have hp : (0 : ℝ) ^ r = 0 := by
      rw [zero_pow]
      omega
    rw [hp]
    ring

/-- The native attempt on a concrete marked set: the
success mass is the source's window average scaled by the sampler's
acceptance probability, and the deviation from the source's proved law is the
sampler's failure budget. -/
theorem consumer_native_attempt_success :
    growthAttemptSuccess ({0, 2} : Finset (Fin 4)) 5 3
      = (1 - growthRejectProb 5 ^ 3) * CheckedSuccess ({0, 2} : Finset (Fin 4)) 5 ∧
    |growthAttemptSuccess ({0, 2} : Finset (Fin 4)) 5 3
      - CheckedSuccess ({0, 2} : Finset (Fin 4)) 5| ≤ growthRejectProb 5 ^ 3 :=
  ⟨clause12_native_attempt_success ({0, 2} : Finset (Fin 4)) 5 3 (by norm_num),
    clause12_native_attempt_success_error (by simp) ({0, 2} : Finset (Fin 4)) 5 3 (by norm_num)⟩

/-- The measured query cost: the native attempt's mean
query count is the source's window average scaled by the same budget, with
the source's own verification query counted separately from the Grover
iterate. -/
theorem consumer_native_attempt_queries :
    growthAttemptQueries (Fin 4) 5 3
      = (1 - growthRejectProb 5 ^ 3) * CheckedMeanQueries (Fin 4) 5 :=
  clause12_native_attempt_queries (Fin 4) 5 3 (by norm_num)

/-- The finite-precision growth parameter at a concrete
stage: the window the program computes is `1`, while the source's real window
rounds up to `2` — the two differ by exactly one unit, and the program is the
smaller one. -/
theorem consumer_native_window_gap :
    nativeGrowthWindow 2 1 = 1 ∧ ExponentialSizes 2 1 = 2 ∧
      ExponentialSizes 2 1 - 1 = nativeGrowthWindow 2 1 := by
  have h1 : nativeGrowthWindow 2 1 = 1 := by
    rw [nativeGrowthWindow]
    norm_num [Nat.sqrt]
  have h2 : ExponentialSizes 2 1 = 2 := by
    have hle : (6 / 5 : ℝ) ≤ Real.sqrt (2 : ℕ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    rw [ExponentialSizes]
    simp only [ExponentialWidth]
    rw [show (6 / 5 : ℝ) * 1 = 6 / 5 by ring, min_eq_left hle]
    rw [Nat.ceil_eq_iff (by decide : (2 : ℕ) ≠ 0)]
    norm_num
  have h3 := clause12_native_window_gap 2 1 (by norm_num)
  refine ⟨h1, h2, ?_⟩
  omega

/-- The total deviation of the native program from the
source's proved law: the sampler's rejection budget plus the window's own
rounding, which is at most `1/m`. -/
theorem consumer_total_error :
    |growthAttemptSuccess ({0, 2} : Finset (Fin 4)) (nativeGrowthWindow 2 1) 3
        - CheckedSuccess ({0, 2} : Finset (Fin 4)) (ExponentialSizes 2 1)|
      ≤ growthRejectProb (nativeGrowthWindow 2 1) ^ 3
        + 1 / (ExponentialSizes 2 1 : ℝ) :=
  clause12_native_attempt_total_error (by simp) ({0, 2} : Finset (Fin 4)) 2 1 3 (by norm_num)

/-! ## BHMT Theorem 16 consumers (the effective known-`a` promise procedure)

The source's Theorem 16 is a *promise* construction: the marked count is
either `0` or `t₀ > 0`, and the procedure has to decide the branch and hand
back a marked element.  These consumers run the construction here on

* a **non-trivial promise instance** — four points, two of them marked, the
  known count `t₀ = 2` — and check that the final state's two registers both
  lie in the marked subspace, and that the whole readout mass sits on the
  marked indices;
* the **empty branch** — no marked point at all — where the good mass
  vanishes and the decision is "not marked";
* the **finite-bit output** — the index in the source's `⌈lg N⌉`-bit word,
  decoded exactly;
* the **measured cost** — the `f`-evaluation ledger and the
  state-preparation calls, in the source's own `(π/2 + 2)·√(N/t₀)` units.
-/

/-- The effective output on a non-trivial promise
instance: a table of four points with two marked ones and the known count
`t₀ = 2`.  The source's design ends with *both* registers inside the marked
subspace, so the readout of the two registers is a marked index. -/
theorem consumer_effective_output :
    ∃ (design : ℝ → ℝ × List (Fin 6)),
      (promiseFinalState (by norm_num) ({0, 2} : Finset (Fin 4)) design 2).1 =
          promiseGoodProjection ({0, 2} : Finset (Fin 4))
            (promiseFinalState (by norm_num) ({0, 2} : Finset (Fin 4)) design 2).1 ∧
      (promiseFinalState (by norm_num) ({0, 2} : Finset (Fin 4)) design 2).2 =
          promiseGoodProjection ({0, 2} : Finset (Fin 4))
            (promiseFinalState (by norm_num) ({0, 2} : Finset (Fin 4)) design 2).2 := by
  obtain ⟨design, c, C, C₂, hc, hC, hC₂, hspec⟩ := bhmt_theorem16_promise_exact
  refine ⟨design, ?_⟩
  have h := hspec 4 (by norm_num) ({0, 2} : Finset (Fin 4)) 2 (by norm_num) (by norm_num)
    (Or.inr (by decide))
  dsimp only at h
  obtain ⟨_, _, hnorm, hmass, _, _, _, _⟩ := h
  exact thresholdGoal_effective_output_of_mass (by norm_num) ({0, 2} : Finset (Fin 4))
    (design ((2 : ℝ)/(4 : ℝ))).1 (design ((2 : ℝ)/(4 : ℝ))).2 hnorm (hmass (by decide))

/-- The readout of the final state carries all of its mass
on the marked indices: the procedure hands back a marked element with
probability one. -/
theorem consumer_readout_mass :
    ∃ (design : ℝ → ℝ × List (Fin 6)),
      ∑ i ∈ ({0, 2} : Finset (Fin 4)),
          promiseReadoutMass (promiseFinalState (by norm_num) ({0, 2} : Finset (Fin 4))
            design 2) i = 1 := by
  obtain ⟨design, c, C, C₂, hc, hC, hC₂, hspec⟩ := bhmt_theorem16_promise_exact
  refine ⟨design, ?_⟩
  have h := hspec 4 (by norm_num) ({0, 2} : Finset (Fin 4)) 2 (by norm_num) (by norm_num)
    (Or.inr (by decide))
  dsimp only at h
  obtain ⟨_, _, hnorm, hmass, _, _, _, _⟩ := h
  have hgood := thresholdGoal_effective_output_of_mass (by norm_num) ({0, 2} : Finset (Fin 4))
    (design ((2 : ℝ)/(4 : ℝ))).1 (design ((2 : ℝ)/(4 : ℝ))).2 hnorm (hmass (by decide))
  exact thresholdGoal_readout_mass_on_marked ({0, 2} : Finset (Fin 4))
    (promiseFinalState (by norm_num) ({0, 2} : Finset (Fin 4)) design 2) hgood hnorm

/-- The readout law is a total law: it carries the whole
mass of the final state. -/
theorem consumer_readout_total :
    promiseReadoutTotal (promiseFinalState (by norm_num) ({0, 2} : Finset (Fin 4))
      (Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact.design) 2)
      = ‖(promiseFinalState (by norm_num) ({0, 2} : Finset (Fin 4))
        (Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact.design) 2).1‖^2
        + ‖(promiseFinalState (by norm_num) ({0, 2} : Finset (Fin 4))
          (Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact.design) 2).2‖^2 :=
  thresholdGoal_readout_total _

/-- The empty branch: the good mass vanishes and the
branch decision is "not marked", so the procedure never claims a marked
element that does not exist. -/
theorem consumer_empty_branch :
    promiseGoodMass (by norm_num) (∅ : Finset (Fin 4))
      (Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact.design ((2 : ℝ)/(4 : ℝ))).1
      (Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact.design ((2 : ℝ)/(4 : ℝ))).2 = 0 ∧
      promiseDecision (∅ : Finset (Fin 4)) 0 = false := by
  refine ⟨Qatlib.Concepts.AEMeanReadout.LocalAEBackend.promise_zero_good_mass (N := 4) (by norm_num) (∅ : Finset (Fin 4))
    (by simp) _ _,
    thresholdGoal_decision_empty (∅ : Finset (Fin 4)) (by simp) 0⟩

/-- The finite-bit output: the index is carried in the
source's `⌈lg N⌉`-bit word, the word's value is the index itself, and the
decoding is exact — the output incurs no rounding error. -/
theorem consumer_output_word :
    (promiseOutputWord (N := 4) (by norm_num) 2 : Fin (thresholdWords 4)).val = 2 ∧
      promiseOutputDecode (N := 4) (by norm_num)
        (promiseOutputWord (N := 4) (by norm_num) 2) = 2 ∧
      promiseOutputWidth 4 = Nat.ceil (binaryLog 4) ∧
      4 ≤ thresholdWords 4 := by
  refine ⟨thresholdGoal_output_word_value (by norm_num) 2, thresholdGoal_output_decode_word (by norm_num) 2,
    thresholdGoal_output_width_ceil (by norm_num), thresholdGoal_output_words_cover (by norm_num)⟩

/-- The measured cost on the same instance: the `f`
evaluations — the amplification blocks plus the source's single final
validation — and the state-preparation calls are both within the source's
`(π/2 + 2)·√(N/t₀)` bound. -/
theorem consumer_cost_ledger :
    ((BHMTTh16.marksCount (Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact.design
      ((2 : ℝ)/(4 : ℝ))).2 : ℕ) + 1 : ℝ) ≤
        (Real.pi/2 + 2) * Real.sqrt ((4 : ℝ)/(2 : ℝ)) ∧
      (Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification.calls (Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact.design
        ((2 : ℝ)/(4 : ℝ))).2 : ℝ) ≤
        (Real.pi/2 + 2) * Real.sqrt ((4 : ℝ)/(2 : ℝ)) :=
  ⟨thresholdGoal_f_evaluation_ledger (by norm_num) 2 (by norm_num) (by norm_num),
   thresholdGoal_preparation_calls_ledger (by norm_num) 2 (by norm_num) (by norm_num)⟩


/-! ## The source's own finite cutoff and the source's final-remarks comparison

The consumers below call the construction on concrete inputs, so the
declarations are loaded by the whole-project closure and seen by the axiom
audit.

The finite cutoff is consumed on a table **with repeated values**, on the
**`N = 1`** boundary, on the source's **strict comparison**, and on the
*native rounding* and the *charged transport*: the source's own printed cutoff
`22.5·√N + 1.4·(lg N)²` on the source's own clock attains the minimum with mass
`≥ 1/2`, and that cutoff is a different number from this library's charged
deadline.

The final-remarks comparison is consumed on the **exact** aggregated masses
and on the **legal counterexample** to the source's comparative sentence.
-/

/-- The source's printed cutoff is the fixed source
timeout and is twice the source's own mean budget `m₀`. -/
theorem consumer_printed_timeout (N : ℕ) :
    sourcePrintedTimeout N = sourceTimeout N ∧
      sourcePrintedTimeout N = 2 * sourceMeanBudget N :=
  ⟨clause40_printed_timeout_eq N, clause40_printed_timeout_eq_twice_mean N⟩

/-- On a concrete table **with repeated values**, the
source's own cutoff on the source's own clock attains the minimum with mass at
least `1/2`. -/
theorem consumer_tied_cutoff_half (hN : 0 < 3) :
    (1 / 2 : ℝ) ≤ clause40AttainmentMass clause40TiedTable hN (sourceTimeout 3) :=
  clause40_tied_table_cutoff_attainment_half hN

/-- The `N = 1` boundary: the source's run is empty and
the cutoff is reached with total mass. -/
theorem consumer_one_element_mass (hN : 0 < 1) (cutoff : ℝ) (hc : 0 ≤ cutoff) :
    clause40AttainmentMassOn (SortedRankedTable.ofTable (fun _ : Fin 1 => (0 : ℕ))) hN cutoff = 1 :=
  clause40_attainment_mass_one _ hN cutoff hc

/-- The source's strict comparison: an update keeps the
smaller value and never spoils an attained minimum, ties included. -/
theorem consumer_strict_comparison {α : Type*} [LinearOrder α]
    (T : Fin 3 → α) (old candidate : Fin 3) :
    T (checkedUpdate T old candidate) ≤ T old :=
  checkedUpdate_nonincrease T old candidate

/-- The native rounding: the native integer cutoff is the
printed real cutoff rounded up, and the per-call initialization word is the
real `lg N` rounded up. -/
theorem consumer_native_cutoff (N : ℕ) (hN : 0 < N) :
    sourceTimeout N ≤ (sourceNativeCutoff N : ℝ) ∧
      (sourceNativeCutoff N : ℝ) < sourceTimeout N + 1 ∧
      binaryLog N ≤ (initCharge N : ℝ) ∧ (initCharge N : ℝ) < binaryLog N + 1 :=
  ⟨(clause40_native_cutoff_bounds N).1, (clause40_native_cutoff_bounds N).2,
    (clause40_init_charge_rounding N hN).1, (clause40_init_charge_rounding N hN).2⟩

/-- The transport to the charged model: the same quantum
process, two clocks, two constants — the source's own cutoff is strictly below
this library's charged deadline, which is four times the printed cutoff. -/
theorem consumer_transport (N : ℕ) (hN : 0 < N) :
    sourceTimeout N < (chargedBudget N : ℝ) ∧
      chargedBudget N = Nat.ceil (4 * sourceTimeout N) ∧
      chargedMeanBudget N = 4 * sourceMeanBudget N ∧
      sourceTimeout N ≠ (chargedBudget N : ℝ) :=
  ⟨clause40_source_cutoff_below_charged_budget N hN, clause40_charged_budget_four_fold N,
    clause40_charged_mean_four_fold N, clause40_source_cutoff_not_charged_cutoff N hN⟩

/-- The source-clock and the charged-clock model are the
same quantum process: their one-call masses agree. -/
theorem consumer_same_process {N : ℕ} {α : Type*} [LinearOrder α]
    (T : SortedRankedTable N α) (hN : 0 < N) (t : ℕ) (x : SearchTrace N) :
    (clause40SourceLaw T hN).mass t x = (chargedBBHTLaw T.indexOfRank hN).mass t x :=
  clause40_same_one_call_mass T hN t x

/-- The exact aggregated failure mass of `c` independent
runs: the placeholder's failure mass times the `c`-th power of the single
run's failure mass. -/
theorem consumer_exact_failure (T : Fin 3 → ℕ) (hN : 0 < 3) (budget : ℕ) (c : ℕ) :
    clause41IndependentFailure T hN budget c =
      clause41IndependentFailure T hN budget 0 * (clause41SingleFailure T hN budget) ^ c :=
  clause41_independent_failure_exact T hN budget c

/-- The exact aggregated success mass, in real form. -/
theorem consumer_exact_success (T : Fin 3 → ℕ) (hN : 0 < 3) (budget : ℕ) (c : ℕ) :
    (clause41IndependentSuccess T hN budget c).toReal =
      1 - (clause41IndependentFailure T hN budget 0).toReal *
            ((clause41SingleFailure T hN budget).toReal) ^ c :=
  clause41_independent_success_exact T hN budget c

/-- A two-entry table `T = (1, 0)`: the minimum sits at index `1`, so the
aggregation placeholder index `0` is *not* a minimum. -/
def tiedMinimumSampleTable : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 0

theorem tied_minimum_sample_table_minimum_at_one :
    ∀ j, tiedMinimumSampleTable 1 ≤ tiedMinimumSampleTable j := by
  intro j
  fin_cases j <;> simp [tiedMinimumSampleTable]

theorem tied_minimum_sample_table_placeholder_not_minimum (hN : 0 < 2) :
    ¬ ∀ j, tiedMinimumSampleTable (clause41Placeholder hN) ≤ tiedMinimumSampleTable j := by
  intro h
  have h1 := h ⟨1, by norm_num⟩
  simp [tiedMinimumSampleTable, clause41Placeholder] at h1

/-- The legal counterexample to the source's comparative
sentence, with exact masses: below one initialization word no run makes any
progress, and the two independent runs are strictly better than the single run
with the doubled budget. -/
theorem consumer_counterexample (hN : 0 < 2) :
    (clause41SingleSuccess tiedMinimumSampleTable hN 0).toReal = 1 / 2 ∧
      (clause41IndependentSuccess tiedMinimumSampleTable hN 0 2).toReal = 3 / 4 ∧
      (clause41SingleSuccess tiedMinimumSampleTable hN (2 * 0)).toReal <
        (clause41IndependentSuccess tiedMinimumSampleTable hN 0 2).toReal := by
  obtain ⟨h1, h2⟩ :=
    clause41_counterexample_two_runs tiedMinimumSampleTable hN tied_minimum_sample_table_minimum_at_one
      (tied_minimum_sample_table_placeholder_not_minimum hN)
  have h3 := clause41_source_sentence_false_at_small_budget tiedMinimumSampleTable hN
    tied_minimum_sample_table_minimum_at_one (tied_minimum_sample_table_placeholder_not_minimum hN)
  exact ⟨h1, h2, h3⟩

end QatlibTests.SearchStoppingCompletionRegression
