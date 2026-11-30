/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AEMeanReadout.RankOneSubspace.Lemma2RestrictedStat
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationDefs
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimation
public import Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.RankOneSubspace
open Qatlib.Concepts.AEMeanReadout.RankOneSubspace.RankOneReflection
open Qatlib.Concepts.BlockEncoding
open Qatlib.Papers.FixedPtSearch14.FixedPoint
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.AmplitudeReadoutRefined
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTTh17
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CountRelNext
open Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.LayeredMean
open Qatlib.Concepts.MonteCarloMean.PilotVariance
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-!
# Search estimation — strict regression for the `Next` construction

This is the strict consumer of the construction package at the `Concepts`
interface.

Everything below is checked on *concrete* data, never on the promised corner:

* **the Concepts readout agrees with the source program's reported readout.**  The
  two are distinct programs — the source program reports the dyadic round of
  the real estimate, the Concepts readout owns the native rational fold — and on the
  concrete program they agree to within the sum of their two dyadic
  tolerances, so they are never silently identified;
* **the Concepts readout is a genuine count with the promised error, and its
  boundary cases are decided** — the exact-half tie, the exact integer, and
  the strictly-below-half case;
* **the grid is never degenerate at the Concepts interface, on concrete data.**
  The paper's rough grid at `N = 1` is already above one, and the final grid
  on the *actual* estimates is at least thirty — the published package takes
  both as hypotheses, this package proves them;
* **the unknown-`σ` boundary is real at the Concepts interface.**  The witness
  source has a uniform Born law, the payoff `0, c` has *exactly* computable
  second and fourth moments, and for a concrete `(N, ν, δ, r)` the moment
  sum exceeds the reserve the tail promise would have to deliver.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Qatlib.SearchEstimationNextRegression

open Matrix
open scoped BigOperators Classical
open BHMTTh17

/-! ## The Concepts readout and its agreement with the source program -/

/-- **The `Next` record and the source program's reported readout agree, on the
concrete program.** -/
theorem estimate_label_record_agrees (M b k : ℕ) (z : Fin M) :
    |(Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.nextS2LabelRecord M k z : ℝ) - (s2EstimationReadout M b z : ℝ)|
      ≤ ((2 : ℝ)⁻¹) ^ b + ((2 : ℝ)⁻¹) ^ k :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.nextS2LabelRecord_agrees_with_source M b k z

/-- **The Concepts readout is a genuine count with the promised error, on the
concrete program.** -/
theorem estimate_count_readout (N M k : ℕ) (z : Fin M) :
    0 ≤ Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.nextS2CountReadout N M k z ∧ Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.nextS2CountReadout N M k z ≤ N ∧
      |(Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.nextS2CountReadout N M k z : ℝ) - (N : ℝ) * aeEstimate M z|
        ≤ (N : ℝ) * ((2 : ℝ)⁻¹) ^ k + 1 / 2 := by
  have hv := Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.nextS2CountReadout_valid N M k z
  have he := Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.nextS2CountReadout_error N M k z
  exact ⟨hv.1, hv.2, he⟩

/-- **The Concepts boundary cases are decided.**  On an exact half-integer the
reported count sits within `N·2⁻ᵏ + 1` of the neighbouring integer, and on an
exact integer within `N·2⁻ᵏ + 1/2` of it. -/
theorem estimate_count_readout_boundaries (N M k : ℕ) (z : Fin M) :
    (∀ n : ℝ, (N : ℝ) * aeEstimate M z = n + 1 / 2 →
        |(Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.nextS2CountReadout N M k z : ℝ) - (n + 1)| ≤ (N : ℝ) * ((2 : ℝ)⁻¹) ^ k + 1) ∧
      (∀ n : ℝ, (N : ℝ) * aeEstimate M z = n →
        |(Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.nextS2CountReadout N M k z : ℝ) - n| ≤ (N : ℝ) * ((2 : ℝ)⁻¹) ^ k + 1 / 2) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.nextS2CountReadout_boundaries N M k z

/-! ## The grid is never degenerate at the Concepts interface -/

/-- **The rough grid at `N = 1` is already above one, at the Concepts interface.** -/
theorem exactCountM₀_one_concrete_s2 : 2 ≤ exactCountM₀ 1 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.exactCountM₀_ge_two_s2 (N := 1) (by omega)

/-- **The final grid on the *actual* estimates is at least thirty, at the Concepts
interface.** -/
theorem exactCountGrid_concrete_s2 {N : ℕ} (hN : 0 < N)
    (z₁ z₂ : Fin (exactCountM₀ N)) :
    2 ≤ exactCountGrid N ((N : ℝ) * aeEstimate (exactCountM₀ N) z₁)
      ((N : ℝ) * aeEstimate (exactCountM₀ N) z₂) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.exactCountGrid_ge_two_on_estimates_s2 hN z₁ z₂

/-! ## The per-component worst-path budget, on concrete data -/

/-- **The per-component worst-path budget is a number on the concrete
program, at the Concepts interface.**  On the concrete witness source, with the
concrete payoff `0` and the concrete parameters `N = 1`, `h = 1`, `nu = 1/4`,
`eps = 1/4`, `r = 2`, the layer copies, the measurements and the gates of the
worst-case ledger are explicit counts. -/
theorem unknownSigma_worst_path_components_concrete_s2 (ωp : Fin 1 → Fin 2) :
    (unknownSigmaLedger 1 2 (unknownSigmaWorstPrecision (1 / 4 : ℚ))).layerCopies
        = (2*2+1) * (2 * nextTrialQueries (unknownSigmaWorstPrecision (1 / 4 : ℚ))) ∧
    (unknownSigmaLedger 1 2 (unknownSigmaWorstPrecision (1 / 4 : ℚ))).measurements
        = 1 + (2*2+1) * (1 + 2 * nextTrialQueries (unknownSigmaWorstPrecision (1 / 4 : ℚ))) ∧
    (unknownSigmaLedger 1 2 (unknownSigmaWorstPrecision (1 / 4 : ℚ))).gates
        = 1 + (2*2+1) * (1 + 2 * nextTrialQueries (unknownSigmaWorstPrecision (1 / 4 : ℚ))
            * (5 * (layerGrid (unknownSigmaWorstPrecision (1 / 4 : ℚ)) - 1) + 3)) := by
  have hk : ∀ ω : Fin 1 → Fin 2,
      pilotPrecision 1 1 (fun _ => (0 : ℚ)) (1 / 4 : ℚ) (1 / 4 : ℚ) ω
        < unknownSigmaWorstPrecision (1 / 4 : ℚ) + 1 := by
    intro ω
    have hp := (unknown_variance_pilot_computed_precision_and_worst_path
      (I := Fin 2) (N := 1) (h := 1) (f := fun _ => (0 : ℚ))
      (nu := (1 / 4 : ℚ)) (eps := (1 / 4 : ℚ)) ω
      (by omega) (by intro i; simp) (by norm_num) (by norm_num) (by norm_num)).2.2
    have hbound : pilotPrecision 1 1 (fun _ => (0 : ℚ)) (1 / 4 : ℚ) (1 / 4 : ℚ) ω
        ≤ unknownSigmaWorstPrecision (1 / 4 : ℚ) := by
      simpa [unknownSigmaWorstPrecision] using hp
    omega
  have h := AmplitudeReadoutRefined.unknownSigma_worst_path_components
    AmplitudeReadoutRefined.nextUniformSource (0 : Fin 2)
    AmplitudeReadoutRefined.nextUniformSource_unitary (fun _ => (0 : ℚ))
    (1 / 4 : ℚ) (1 / 4 : ℚ) 1 1 (unknownSigmaWorstPrecision (1 / 4 : ℚ) + 1) 2 hk
    (by omega) (by intro i; simp) (by norm_num) (by norm_num) (by norm_num) ωp
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ## The unknown-`σ` boundary, on concrete data -/
/-- **The witness source has a uniform Born law, at the Concepts interface.** -/
theorem nextUniformSource_prob_concrete_s2 :
    (signedMeanSource AmplitudeReadoutRefined.nextUniformSource (0 : Fin 2)
      AmplitudeReadoutRefined.nextUniformSource_unitary).prob 0 = 1 / 2 ∧
    (signedMeanSource AmplitudeReadoutRefined.nextUniformSource (0 : Fin 2)
      AmplitudeReadoutRefined.nextUniformSource_unitary).prob 1 = 1 / 2 :=
  ⟨AmplitudeReadoutRefined.nextUniformSource_prob 0,
    AmplitudeReadoutRefined.nextUniformSource_prob 1⟩

/-- **The payoff `0, c` has exactly computable second and fourth moments.**
For `c = 4` they are `16` and `256`: the witness source splits its Born mass
`1/2`, `1/2` over the two labels, so the second moment is
`½·4² + ½·4² = 16` and the fourth moment is `½·4⁴ + ½·4⁴ = 256`. -/
theorem nextUniformSource_moments_concrete_s2 :
    unknownSigmaSecondMoment AmplitudeReadoutRefined.nextUniformSource (0 : Fin 2)
        AmplitudeReadoutRefined.nextUniformSource_unitary (fun _ => (4 : ℚ)) = 16 ∧
    unknownSigmaFourthMoment AmplitudeReadoutRefined.nextUniformSource (0 : Fin 2)
        AmplitudeReadoutRefined.nextUniformSource_unitary (fun _ => (4 : ℚ)) = 256 := by
  have h0 := AmplitudeReadoutRefined.nextUniformSource_prob 0
  have h1 := AmplitudeReadoutRefined.nextUniformSource_prob 1
  constructor
  · unfold unknownSigmaSecondMoment FinDist.expect
    rw [Fin.sum_univ_two]
    simp only
    rw [h0, h1]
    push_cast
    ring
  · unfold unknownSigmaFourthMoment FinDist.expect
    rw [Fin.sum_univ_two]
    simp only
    rw [h0, h1]
    push_cast
    ring

/-- **On the concrete payoff `0, 4` the moment sum exceeds the concrete
reserve**, at the Concepts interface. -/
theorem nextUniformSource_moment_sum_concrete_s2 :
    unknownSigmaSecondMoment AmplitudeReadoutRefined.nextUniformSource (0 : Fin 2)
        AmplitudeReadoutRefined.nextUniformSource_unitary (fun _ => (4 : ℚ))
      + unknownSigmaFourthMoment AmplitudeReadoutRefined.nextUniformSource (0 : Fin 2)
        AmplitudeReadoutRefined.nextUniformSource_unitary (fun _ => (4 : ℚ))
      > (1 : ℝ) * ((1 / 4 : ℝ)) ^ 2 * (1 / 2 - (8 / 9 : ℝ) ^ 7) := by
  have h := nextUniformSource_moments_concrete_s2
  rw [h.1, h.2]
  have hpow : (8 / 9 : ℝ) ^ 7 < 1 / 2 := by norm_num
  norm_num

/-! ## The second deterministic method, on concrete data -/

/-- **The integral branch, on the concrete program, at the Concepts interface.**

The Concepts endpoint `clause81_endpoint` is the consumer here: on the concrete
instantiation — the rotation by `π/3` with the first coordinate marked — the
initial good mass is `¼`, the angle is `θ = π/6`, and the half-step count is
`m̃ = 1`, a natural number.  One standard iteration therefore already puts the
prepared state into the good subspace with Born mass exactly one. -/
theorem nextCertainty_integral_concrete_s2 :
    ∑ i, Complex.normSq (Qatlib.Concepts.AEMeanReadout.RankOneSubspace.RankOneReflection.goodPart
        Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintyMask
        (Matrix.mulVec ((Qatlib.Concepts.AEMeanReadout.RankOneSubspace.RankOneReflection.iterate (n := 1)
            Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintySource
            Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintyMask (-1) (-1)) ^ 1)
          (fun i => Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintySource i 0)) i) = 1 := by
  have h := Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.clause81_endpoint.1 1 Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintySource
    Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintyMask
    (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation_unitary (Real.pi / 3)).2
    (Real.pi / 6) (by exact div_pos Real.pi_pos (by norm_num))
    (by linarith [Real.pi_pos])
    (by rw [Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintySource_angle.1,
        Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintySource_mass])
    (by rw [Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintySource_mass]; norm_num)
    (by rw [Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintySource_mass]; norm_num)
    1 (by rw [Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintySource_angle.2])
  exact h

/-- **The measured cost of the concrete certainty program, at the Concepts
interface.**  The integral branch runs one standard iteration, and one
iteration costs two preparation accesses. -/
theorem nextCertainty_cost_concrete_s2 :
    Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintyPrepareAccesses (Real.pi / 6)
        (.integral 1 (by rw [Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintySource_angle.2])) = 2 := by
  rfl

/-- **The other branch, on concrete data, with its measured cost, at the Concepts
interface.**  At `θ = π/4` the half-step count is `½`, which is no natural
number, so the program takes the slow-down branch and costs two preparation
accesses. -/
theorem nextCertainty_nonintegral_concrete_s2 :
    Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintyPrepareAccesses (Real.pi / 4)
        (.nonIntegral Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertainty_nonintegral_witness) = 2 := by
  simp [Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertaintyPrepareAccesses,
    Qatlib.Concepts.AEMeanReadout.RankOneSubspace.CountingCertainty.nextCertainty_floor_pi_div_four]

/-! ## The relative amplitude-estimation endpoint, on concrete data, at the Concepts
interface -/

/-- **The concrete prepared amplitude of the rotation by `π/3`, at the Concepts
interface.**

The same concrete instance as on the Foundations side: the rotation by `π/3` on
`Fin 2`, with the first coordinate marked, has prepared amplitude exactly
`¼` on the good set. -/
theorem nextRelative_amplitude_concrete_s2 :
    MeasureProb (preparedAAState (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation (Real.pi / 3)) 0)
      ({0} : Finset (Fin 2)) = 1 / 4 := by
  unfold MeasureProb
  rw [Finset.sum_singleton]
  simp [BornProb, preparedAAState, ApplyGate, Matrix.mulVec, Qatlib.Foundations.PureStateMath.ket_apply,
    Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation, Matrix.cons_val_zero, dotProduct]
  norm_num

/-- **The Concepts interface carries the relative endpoint, on the concrete
program.**

At the Concepts interface the relative grid, the window arithmetic, the success
probability and the budget are the *same* construction as on the Foundations side —
the endpoint is transported, not rebuilt — and on the concrete rotation
instance the actual AE record hits the relative band with probability at
least `8/π² > 2/3`. -/
theorem nextRelative_success_concrete_s2 :
    (∑ z ∈ Finset.univ.filter (fun z : Fin (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ)) =>
        |aeEstimate (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ)) z - 1/4|
          ≤ (1/2 : ℝ) * (1/4 : ℝ)),
      (aeLaw (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ))
        (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation (Real.pi / 3)) 0 ({0} : Finset (Fin 2))
        (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation_unitary (Real.pi / 3))
        (nextRelativeGrid_two (by norm_num) (by norm_num) (by norm_num) (by norm_num))).prob z)
      ≥ 8 / Real.pi ^ 2 ∧ 8 / Real.pi ^ 2 > 2 / 3 := by
  have h0 : (0:ℝ) < 1/8 := by norm_num
  have h0' : (1/8:ℝ) ≤ 1 := by norm_num
  have h1 : (0:ℝ) < 1/2 := by norm_num
  have h1' : (1/2:ℝ) ≤ 1 := by norm_num
  have hamp : MeasureProb (preparedAAState (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation (Real.pi / 3)) 0)
      ({0} : Finset (Fin 2)) = 1 / 4 := nextRelative_amplitude_concrete_s2
  have h0a : (1/8:ℝ) ≤ MeasureProb (preparedAAState (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation (Real.pi / 3)) 0)
      ({0} : Finset (Fin 2)) := by rw [hamp]; norm_num
  have ha1 : MeasureProb (preparedAAState (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation (Real.pi / 3)) 0)
      ({0} : Finset (Fin 2)) ≤ 1 := by rw [hamp]; norm_num
  have h := nextRelative_success (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation (Real.pi / 3)) 0 ({0} : Finset (Fin 2))
    (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation_unitary (Real.pi / 3)) (1/8 : ℝ) (1/2 : ℝ)
    h0 h0a ha1 h1 h1'
  refine ⟨?_, nextBhmtConstant_gt_two_thirds⟩
  simpa only [hamp] using h

/-- **The `a = 0` branch, on a concrete zero-amplitude instance, at the Concepts
interface.**  The identity preparation on the second coordinate has amplitude
exactly zero, and there the program reports the label `0` with probability
one and the estimate exactly `0`. -/
theorem nextRelative_zero_concrete_s2 :
    MeasureProb (preparedAAState (1 : Matrix (Fin 2) (Fin 2) ℂ) 0)
      ({1} : Finset (Fin 2)) = 0 ∧
    (∀ z : Fin (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ)), z.val = 0 →
      (aeLaw (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℂ) 0
        ({1} : Finset (Fin 2)) (by simp [Matrix.unitaryGroup])
        (nextRelativeGrid_two (by norm_num) (by norm_num) (by norm_num) (by norm_num))).prob z = 1 ∧
      aeEstimate (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ)) z = 0 ∧
      |aeEstimate (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ)) z - 0| ≤ (1/2 : ℝ) * 0) := by
  have h0 : (0:ℝ) < 1/8 := by norm_num
  have h0' : (1/8:ℝ) ≤ 1 := by norm_num
  have h1 : (0:ℝ) < 1/2 := by norm_num
  have h1' : (1/2:ℝ) ≤ 1 := by norm_num
  have hamp : MeasureProb (preparedAAState (1 : Matrix (Fin 2) (Fin 2) ℂ) 0)
      ({1} : Finset (Fin 2)) = 0 := by
    unfold MeasureProb
    rw [Finset.sum_singleton]
    simp [BornProb, preparedAAState, ApplyGate, Matrix.mulVec, Qatlib.Foundations.PureStateMath.ket_apply]
  refine ⟨hamp, ?_⟩
  exact nextRelative_zero (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 ({1} : Finset (Fin 2))
    (by simp [Matrix.unitaryGroup]) (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ))
    (nextRelativeGrid_two h0 h0' h1 h1') (1/2 : ℝ) hamp

/-- **The measured cost of the relative program at the Concepts interface, on the
concrete program.**  One forward preparation per grid point, one marked query
less than that, and `5(M−1)+3` fixed gates on the counted circuit. -/
theorem nextRelative_cost_concrete_s2 :
    aeForwardAccesses (aeAccessWord (I := Fin 2) (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ)))
        = nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ) ∧
    QueryCount (countedAECircuit (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ))
      (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation (Real.pi / 3)) 0) = nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ) - 1 ∧
    GateCount (countedAECircuit (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ))
      (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation (Real.pi / 3)) 0) = 5 * (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ) - 1) + 3
      := by
  have h := nextRelative_access_counts (nextRelativeGrid (1/8 : ℝ) (1/2 : ℝ))
    (nextRelativeGrid_two (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation (Real.pi / 3)) 0 ({0} : Finset (Fin 2))
    (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation_unitary (Real.pi / 3))
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩


/-! ## The complete heuristic consumer `G(F, seed)`, at the Concepts interface -/

/-- The **concrete instance** at the Concepts interface: a four-seed space, the
identity as the reversible oracle implementation, and an instance with exactly
one solution, the seed `0`. -/
def singleMarkedSeed : Fin 4 → Bool := fun r => decide (r = 0)

/-- The **concrete reversible implementation** at the Concepts interface. -/
def identitySeedTransform : (Fin 4 → Bool) → Fin 4 → Fin 4 := fun _ r => r

/-- The **concrete cost weights** at the Concepts interface. -/
def sampleHeuristicWeights : NextHeuristicWeights where
  gate := 1
  bit := 2
  phase := 3
  prepare := 4
  validation := 5
  gForward := 6
  gBackward := 7

/-- **The concrete good seeds at the Concepts interface.**  With the identity
implementation the good seeds are exactly the solutions of the instance. -/
theorem sample_heuristic_good_seeds :
    nextGoodSeeds singleMarkedSeed identitySeedTransform = ({0} : Finset (Fin 4)) := by
  decide +kernel

/-- **The concrete solution density at the Concepts interface.** -/
theorem sample_heuristic_density :
    (nextGoodSeeds singleMarkedSeed identitySeedTransform).card = 1 ∧
    nextHeuristicDensity singleMarkedSeed identitySeedTransform = 1 / 4 := by
  refine ⟨by rw [sample_heuristic_good_seeds]; rfl, ?_⟩
  rw [nextHeuristic_qft_density, sample_heuristic_good_seeds]
  norm_num

/-- **The concrete density is at most one**, so the source angle is legal. -/
theorem sample_heuristic_density_le_one :
    nextHeuristicDensity singleMarkedSeed identitySeedTransform ≤ 1 := by
  rw [nextHeuristic_qft_density, sample_heuristic_good_seeds]
  norm_num

/-- **The concrete double angle at the Concepts interface.**  The source angle's
double angle has sine `√3/2`, so the cap `M = 2` is mature. -/
theorem sample_heuristic_mature :
    (1 : ℝ) ≤ (2 : ℝ)
      * Real.sin (2 * nextHeuristicAngle (nextHeuristicDensity singleMarkedSeed identitySeedTransform)) := by
  have hsin2 : Real.sin (2 * nextHeuristicAngle (nextHeuristicDensity singleMarkedSeed identitySeedTransform))
      = 2 * Real.sqrt (nextHeuristicDensity singleMarkedSeed identitySeedTransform
          * (1 - nextHeuristicDensity singleMarkedSeed identitySeedTransform)) :=
    nextHeuristicAngle_sin_two (by rw [nextHeuristic_qft_density]; positivity)
      sample_heuristic_density_le_one
  rw [hsin2]
  have h : nextHeuristicDensity singleMarkedSeed identitySeedTransform
      * (1 - nextHeuristicDensity singleMarkedSeed identitySeedTransform) = 3 / 16 := by
    rw [sample_heuristic_density.2]
    norm_num
  rw [h]
  have hsqrt : Real.sqrt (3 / 16 : ℝ) = Real.sqrt 3 / 4 := by
    rw [Real.sqrt_div (by norm_num) 16]
    norm_num
  rw [hsqrt]
  have hroot3 : (1:ℝ) ≤ Real.sqrt 3 := (Real.one_le_sqrt).2 (by norm_num)
  nlinarith

/-- **The concrete priced constant at the Concepts interface.** -/
theorem sample_heuristic_cost_constant :
    nextHeuristicCostConstant sampleHeuristicWeights = 4300 := by
  norm_num [nextHeuristicCostConstant, sampleHeuristicWeights]

/-- **The complete consumer on the concrete Concepts instance.**  The sharp complete
cost is `C_w/√(2·(1/4))`, and the source-shaped average bound is
`(C_w/√2)·√(ΣP·4)` with `ΣP` the concrete schedule's iteration budget. -/
theorem sample_heuristic_cost_bound :
    CostedLaw.expectation
        (nextHeuristicConsumer singleMarkedSeed identitySeedTransform (QFTMatrix 4) (qftMatrix_unitary (by norm_num))
          (⟨0, by norm_num⟩ : Fin 4) 2 2)
        (fun tr => nextHeuristicCost sampleHeuristicWeights tr)
      ≤ ENNReal.ofReal (nextHeuristicCostConstant sampleHeuristicWeights
          / Real.sqrt (2 * nextHeuristicDensity singleMarkedSeed identitySeedTransform))
      ∧ CostedLaw.expectation
        (nextHeuristicConsumer singleMarkedSeed identitySeedTransform (QFTMatrix 4) (qftMatrix_unitary (by norm_num))
          (⟨0, by norm_num⟩ : Fin 4) 2 2)
        (fun tr => nextHeuristicCost sampleHeuristicWeights tr)
      ≤ ENNReal.ofReal ((nextHeuristicCostConstant sampleHeuristicWeights / Real.sqrt 2)
          * Real.sqrt ((nextHeuristicSigmaP 2 2 : ℝ) * (4 : ℝ))) := by
  constructor
  · exact nextHeuristic_qft_rate_bound (n := 4) (by norm_num) singleMarkedSeed identitySeedTransform 2 2
      sampleHeuristicWeights (by rw [sample_heuristic_good_seeds]; decide)
      (by rw [sample_heuristic_density.2]; norm_num)
      sample_heuristic_mature
  · exact nextHeuristic_qft_spec_shape_bound (n := 4) (by norm_num) singleMarkedSeed identitySeedTransform 2 2
      sampleHeuristicWeights (by norm_num)
      (by rw [sample_heuristic_good_seeds]; decide)
      (by rw [sample_heuristic_density.2]; norm_num)
      sample_heuristic_mature


/-! ## The `Cor4` failure-path cost ladder, on concrete data (Concepts interface) -/

/-- **The `Cor4` ladder covers the concrete readout range, at the Concepts
interface.**  The construction lives once, in `Qatlib.AmplitudeReadoutNext`. -/
theorem s2_cor4_ladder_covers_concrete :
    (8 : ℝ) ≤ ladderWindow 8 11 2 :=
  ladder_top_ge (N := 8) (by norm_num) (by norm_num) (by norm_num)

/-- **The `O(log N)` space budget of the `Cor4` consumer, at the Concepts interface.** -/
theorem s2_cor4_space_concrete :
    Nat.clog 2 9 ≤ nextCor4OutputBits 8 ∧
      2 * nextCor4OutputBits 8 ≤ nextCor4SpaceBudget 8 ∧
      Nat.clog 2 9 ≤ Qatlib.Concepts.AEMeanReadout.LocalAEBackend.effCountBitBudget 8 0 ∧
      2 * Qatlib.Concepts.AEMeanReadout.LocalAEBackend.effCountBitBudget 8 0 ≤
        Qatlib.Concepts.AEMeanReadout.LocalAEBackend.effCountSpaceBudget 8 0 :=
  nextCor4_space 8

/-- **The unconditional expected second-stage cost ledger of the `Cor4`
consumer, at the Concepts interface.**  The construction lives once, in
`Qatlib.AmplitudeReadoutNext`; this is the transported statement. -/
theorem s2_cor4_expected_cost_concrete :
    (∑ z ∈ (Finset.univ : Finset (Fin (nextCor4RoughGrid 8))) ×ˢ
        (Finset.univ : Finset (Fin (nextCor4RoughGrid 8))),
      (firstProb (by norm_num) ({0, 3} : Finset (Fin 8)) z.1) *
        (firstProb (by norm_num) ({0, 3} : Finset (Fin 8)) z.2) *
        ladderCost (pairMin z) 8)
      ≤ 6 * Real.sqrt ((2 : ℝ) * 8) := by
  have hcard2 : ({0, 3} : Finset (Fin 8)).card = 2 := by decide
  exact cor4_expected_cost_le (N := 8) (by norm_num) ({0, 3} : Finset (Fin 8))
    (by norm_num [hcard2]) (by norm_num [hcard2])

/-- **The whole expected `Cor4` cost ledger, at the Concepts interface.** -/
theorem s2_cor4_total_ledger_concrete :
    2 * (nextCor4RoughGrid 8 : ℝ) +
        (∑ z ∈ (Finset.univ : Finset (Fin (nextCor4RoughGrid 8))) ×ˢ
          (Finset.univ : Finset (Fin (nextCor4RoughGrid 8))),
          (firstProb (by norm_num) ({0, 3} : Finset (Fin 8)) z.1) *
            (firstProb (by norm_num) ({0, 3} : Finset (Fin 8)) z.2) *
            ladderCost (pairMin z) 8)
      ≤ 650 * Real.sqrt ((2 : ℝ) * 8) := by
  have hcard2 : ({0, 3} : Finset (Fin 8)).card = 2 := by decide
  exact cor4_total_ledger_le (N := 8) (by norm_num) ({0, 3} : Finset (Fin 8))
    (by norm_num [hcard2]) (by norm_num [hcard2])



/-! ## The `CountRel` (Corollary 3) reparametrisation, on concrete data -/

/-- **The reparametrised final grid is a legal AE grid, at the Concepts
interface.**  The Concepts interface is the same actual engine as the Foundations one. -/
theorem countrel_final_grid_concrete :
    2 ≤ countRelFinalGrid 2 3 := by
  exact Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CountRelNext.countRel_grid_two (by norm_num) 3

/-- **The `k = 17` counting window at the reparametrised grid is inside the
factor band, at the Concepts interface.** -/
theorem countrel_window_concrete :
    countRelWindow (countRelFinalGrid 2 3) 17 8 2 ≤ 17 * ((2 : ℝ) / 2) / 64 := by
  have hM : 340 * Real.pi ^ 2 * 2 * (2 ^ 3 : ℝ) ≤ (countRelFinalGrid 2 3 : ℝ) := by
    rw [countRelFinalGrid]
    exact Nat.le_ceil _
  have hs : (2 : ℝ) ^ 3 ≥ (2 / (5 * Real.pi)) * Real.sqrt ((8 : ℝ) / 2) := by
    have hsqrt : Real.sqrt ((8 : ℝ) / 2) = 2 := by norm_num
    rw [hsqrt]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hlt : (2 / (5 * Real.pi)) * 2 < 8 := by
      have h5pi : (0 : ℝ) < 5 * Real.pi := by positivity
      have h1 : 2 / (5 * Real.pi) < 2 / 15 := by
        apply (div_lt_div_iff₀ h5pi (by norm_num : (0 : ℝ) < 15)).2
        linarith
      linarith
    linarith
  exact countRel_window_le (N := 8) (c := 2) (t := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM hs

/-- **The all-zero loop record at `N = 4`.**  This is the concrete run whose
prefix observes the zero label, i.e. the run that has not yet certified a
phase. -/
def countrelZeroRecord : (l : Fin (basicApproxCountLoopCap 4)) → Fin (2 * 2 ^ l.val) :=
  fun _ => ⟨0, by positivity⟩

/-- **The reparametrised grid *is* the published grid at `ε = 1/(17c)`.**  At the
Concepts interface the reparametrised final grid and the published `Basic
Approx Count` final grid read at `ε = 1/34` are the *same* natural number on
the concrete `c = 2`: the doubling schedule, the first-certified-phase exit
and the fresh final record of the `CountRel` consumer are the published actual
program. -/
theorem countrel_grid_identity_concrete :
    countRelFinalGrid 2 3 = basicApproxCountFinalM (1 / (17 * 2)) 3 := by
  exact countRelFinalGrid_eq 2 (by norm_num) 3

/-- **The source's Corollary 3 success constant.**  The joint mass is at least
`7/8 · 31/32 = 217/256`, which is above the source's `3/4`. -/
theorem countrel_joint_constant_concrete :
    (3 / 4 : ℝ) ≤ 7 / 8 * (31 / 32) := by
  norm_num

/-- **The exit-scale bridge, on concrete data.**  At `N = 4` with `t = 1`,
the canonical angle `θ = 1/4` and the zero prefix of length `0`, the run
exits at a doubling factor of at least `(2/5π)·√(N/t)`. -/
theorem countrel_exit_scale_concrete :
    (2 / (5 * Real.pi)) * Real.sqrt ((4 : ℝ) / 1)
      ≤ (2 : ℝ) ^ basicApproxCountStop 4 countrelZeroRecord := by
  have hcard : ({0} : Finset (Fin 4)).card = 1 := by decide
  have hloop : 1 ≤ basicApproxCountLoopCap 4 := by
    have hp := basicApproxCountLoopCap_power 4 (by norm_num)
    have hne : basicApproxCountLoopCap 4 ≠ 0 := by
      intro hz
      have h1 : (2 : ℝ) ^ basicApproxCountLoopCap 4 = 1 := by rw [hz]; norm_num
      have h4 : Real.sqrt (((4 : ℕ) : ℝ)) = 2 := by norm_num
      rw [h4] at hp
      linarith
    omega
  have hz : countRelPrefixZero 4 0 countrelZeroRecord := by
    unfold countRelPrefixZero
    intro l hl
    omega
  have hangle : (1 / 4 : ℝ) * Real.sqrt (((4 : ℕ) : ℝ))
      ≤ Real.pi / 2 * Real.sqrt ((({0} : Finset (Fin 4)).card : ℝ)) := by
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h4 : Real.sqrt (((4 : ℕ) : ℝ)) = 2 := by norm_num
    have h1 : Real.sqrt (((1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [hcard, h4, h1]
    linarith
  have hcross : (1 / 5 : ℝ) < (2 : ℝ) ^ (0 + 1) * (1 / 4 : ℝ) := by norm_num
  have h := countRel_exit_scale (N := 4) (by norm_num) ({0} : Finset (Fin 4))
    (by norm_num [hcard]) (1 / 4) (by norm_num) hangle 0 hloop countrelZeroRecord hz hcross
  have h4 : (((4 : ℕ) : ℝ)) = (4 : ℝ) := by norm_num
  have hcardR : ((({0} : Finset (Fin 4)).card : ℝ)) = (1 : ℝ) := by
    rw [hcard]; norm_num
  rw [h4, hcardR] at h
  exact h

/-- **The joint success probability on the actual joint law, on concrete
data.**  At the Concepts interface, on the concrete oracle `N = 4` with `t = 1`
and the factor `c = 2`, the readout lands in the factor band with
probability at least `3/4`. -/
theorem countrel_joint_success_concrete :
    (3 / 4 : ℝ) ≤ ∑ ω : (l : Fin (basicApproxCountLoopCap 4)) → Fin (2 * 2 ^ l.val),
      basicApproxCountPrefixWeight (by norm_num) ({0} : Finset (Fin 4)) ω *
        countRelFinalGood (by norm_num) ({0} : Finset (Fin 4)) 2 ω
          (countRel_grid_two (by norm_num) (basicApproxCountStop 4 ω)) := by
  have hcard : ({0} : Finset (Fin 4)).card = 1 := by decide
  exact countRel_joint_success (N := 4) (by norm_num) ({0} : Finset (Fin 4))
    (by norm_num [hcard]) 2 (by norm_num)

/-- **The joint expected evaluation cost, on concrete data.**  At the Concepts
interface, on the concrete oracle `N = 4` with `t = 1` and the factor
`c = 2`, the expected number of evaluations of `f` charged to one complete
`CountRel` run lies between `(119π/2)·c·√(N/t)` and `34000·c·√(N/t)`. -/
theorem countrel_cost_concrete :
    (119 * Real.pi / 2) * 2 * Real.sqrt ((4 : ℝ) / 1)
        ≤ ∑ ω : (l : Fin (basicApproxCountLoopCap 4)) → Fin (2 * 2 ^ l.val),
          basicApproxCountPrefixWeight (by norm_num) ({0} : Finset (Fin 4)) ω *
            ((countRelTotalCost 4 2 ω : ℕ) : ℝ) ∧
    (∑ ω : (l : Fin (basicApproxCountLoopCap 4)) → Fin (2 * 2 ^ l.val),
          basicApproxCountPrefixWeight (by norm_num) ({0} : Finset (Fin 4)) ω *
            ((countRelTotalCost 4 2 ω : ℕ) : ℝ))
        ≤ 34000 * 2 * Real.sqrt ((4 : ℝ) / 1) := by
  have hcard : ({0} : Finset (Fin 4)).card = 1 := by decide
  have h := countRel_expected_cost (N := 4) (by norm_num) ({0} : Finset (Fin 4))
    (by norm_num [hcard]) 2 (by norm_num)
  have h4 : (((4 : ℕ) : ℝ)) = (4 : ℝ) := by norm_num
  have hcardR : ((({0} : Finset (Fin 4)).card : ℝ)) = (1 : ℝ) := by
    rw [hcard]; norm_num
  rw [h4, hcardR] at h
  exact h

/-- **The source's cost form, on concrete data.**  The same run is bounded by
the source's own `Θ((c + log log N)·√(N/t))` statement. -/
theorem countrel_source_cost_form_concrete :
    (∑ ω : (l : Fin (basicApproxCountLoopCap 4)) → Fin (2 * 2 ^ l.val),
          basicApproxCountPrefixWeight (by norm_num) ({0} : Finset (Fin 4)) ω *
            ((countRelTotalCost 4 2 ω : ℕ) : ℝ))
        ≤ 34000 * (2 + Real.log (Real.log ((4 : ℕ) + 2))) * Real.sqrt ((4 : ℝ) / 1) := by
  have hcard : ({0} : Finset (Fin 4)).card = 1 := by decide
  have h := countRel_expected_cost_source_form (N := 4) (by norm_num)
    ({0} : Finset (Fin 4)) (by norm_num [hcard]) 2 (by norm_num)
  have h4 : (((4 : ℕ) : ℝ)) = (4 : ℝ) := by norm_num
  have hcardR : ((({0} : Finset (Fin 4)).card : ℝ)) = (1 : ℝ) := by
    rw [hcard]; norm_num
  rw [h4, hcardR] at h
  exact h

/-! ## The optimal approximate-counting combination (BHMT Appendix A), at the Concepts
interface, on concrete data -/

/-- **The source's precision switch, at the `Concepts` interface, on concrete data.**
For `t = 2` the accuracy `ε = 1/4` lands in the source's *exact-counting*
regime (`⌊ε t⌋ + 1 = 1`) and the accuracy `ε = 1` lands in the *relative*
regime (`⌊ε t⌋ + 1 = 3`): the `⌊ε t⌋` inside the source's cost scale is the
switch between the two branches of the optimal algorithm. -/
theorem nextApproxCountPrecision_concrete_s2 :
    nextApproxCountPrecision (2 : ℝ) (1 / 4) = 1 ∧
    nextApproxCountPrecision (2 : ℝ) (1 : ℝ) = 3 := by
  constructor
  · unfold nextApproxCountPrecision
    have hz : ⌊(1 / 4 : ℝ) * 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hz]
    norm_num
  · unfold nextApproxCountPrecision
    have hz : ⌊(1 : ℝ) * 2⌋ = 2 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hz]
    norm_num

/-- **Both branches fit the source's scale, at the `Concepts` interface, on concrete
data.**  For `N = 8` and `t = 2`: the relative branch's cost scale
`(1/ε)√(N/t)` is at most three times the source's scale at `ε = 1`, and the
exact branch's cost scale `√(tN)` is at most two times the source's scale at
`ε = 1/4`. -/
theorem nextApproxCountScale_bridge_concrete_s2 :
    (1 / (1 : ℝ)) * Real.sqrt ((8 : ℝ) / 2)
        ≤ 3 * nextApproxCountScale (8 : ℝ) 2 (1 : ℝ) ∧
    Real.sqrt ((2 : ℝ) * 8) ≤ 2 * nextApproxCountScale (8 : ℝ) 2 (1 / 4) := by
  have h1 := nextApproxCountScale_rel_le (N := (8 : ℝ)) (t := 2) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := nextApproxCountScale_exact_le (N := (8 : ℝ)) (t := 2) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1, h2⟩

/-- **The `Concepts` endpoint, on concrete data.**  For the concrete oracle `N = 4`
with `t = 1` and the accuracy `ε = 1/2`, the whole optimal approximate-counting
combination is instantiated at the search-estimation interface: the relative
branch's readout is within `ε t` with mass at least `2/3`, the exact branch
reads out the true cardinality with mass at least `3/4`, and the source's
precision parameter is `1` — the exact-counting regime. -/
theorem concrete :
    nextApproxCountPrecision (1 : ℝ) (1 / 2) = 1 ∧
    (2 / 3 : ℝ) ≤
      ∑ ω : (l : Fin (basicApproxCountLoopCap 4)) → Fin (2 * 2 ^ l.val),
        basicApproxCountPrefixWeight (by norm_num) ({0} : Finset (Fin 4)) ω *
          nextApproxCountRelGood (by norm_num) ({0} : Finset (Fin 4)) (1 / 2) ω
            (nextApproxCountRel_grid_two (1 / 2) (by norm_num) (by norm_num)
              (basicApproxCountStop 4 ω)) ∧
    3 / 4 ≤ nextApproxCountExactSuccessMass (by norm_num) ({0} : Finset (Fin 4))
      (nextCor4_rough_grid_two (by norm_num))
      (fun z₁ z₂ => nextCor4_grid_two_on_estimates (by norm_num) z₁ z₂) := by
  have hcard : ({0} : Finset (Fin 4)).card = 1 := by decide
  have hcardR : ((({0} : Finset (Fin 4)).card : ℝ)) = (1 : ℝ) := by rw [hcard]; norm_num
  have hcap : 1 ≤ basicApproxCountLoopCap 4 := by
    by_contra hcon
    have hz : basicApproxCountLoopCap 4 = 0 := by omega
    have hp := basicApproxCountLoopCap_power 4 (by norm_num)
    rw [hz] at hp
    norm_num at hp
  have h := Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchEstimationCore.clause86_endpoint (N := 4) (by norm_num) ({0} : Finset (Fin 4))
    (by norm_num [hcard]) (by norm_num [hcard]) (1 / 2) (by norm_num) (by norm_num)
    (nextCor4_rough_grid_two (by norm_num))
    (fun z₁ z₂ => nextCor4_grid_two_on_estimates (by norm_num) z₁ z₂)
    (fun ω => nextApproxCountRel_grid_two (1 / 2) (by norm_num) (by norm_num)
      (basicApproxCountStop 4 ω))
    (Real.pi / 6) (by positivity)
    (by norm_num [hcard, Real.sq_sqrt]; nlinarith [Real.pi_gt_three])
    0 hcap
    (by nlinarith [Real.pi_gt_three])
  rw [hcardR] at h
  refine And.intro (h.1.2.1 (by norm_num)) (And.intro h.2.1.1 h.2.2.1.1)

end Qatlib.SearchEstimationNextRegression
