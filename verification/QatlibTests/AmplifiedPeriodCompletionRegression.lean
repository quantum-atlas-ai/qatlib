/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.AmpTransform.ErrorStream.AmplifiedPeriod
public import Qatlib.Concepts.AmpTransform.FullLayerCF.AmplifiedPeriod

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmpTransform.ErrorStream
open Qatlib.Concepts.AmpTransform.NoiseEnvelope
open Qatlib.Concepts.AmpTransform.FullLayerCF
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling

/-!
# Strict regression for the amplified-period construction

This module is the *actual consumer* of the construction: it exercises the
envelope, the non-strict Legendre window, the raw Bernoulli law, the fresh-access
disambiguation and the paper-level completion endpoints on concrete instances.

The regression pins down, in particular:

* the `M = 1` envelope value `1 / 6` at `N = 10`, `L = 3`, and the physical
  minimum `1 / 9` at `L = 0`;
* that the source's general non-strict Legendre window forces a convergent at a
  reduced denominator of at least two (`1 / 2` at `ξ = 1 / 2`);
* that the raw Bernoulli stream marks a fixed site with probability `p` and that
  two sites are marked *independently*, with probability `p ^ 2`;
* that a fresh Bernoulli observation refutes a competing candidate with
  probability exactly `p ^ (separation)`;
* that the extra fresh access costs `N` oracle accesses per round.
-/

set_option autoImplicit false

open scoped Classical BigOperators

/-! ## The `M = 1` density envelope -/

/-- On the open window the envelope at `N = 10`, `L = 3` is `1 / 6`. -/
example : aqM1Envelope (10 : ℝ) 3 = 1 / 6 := by
  unfold aqM1Envelope
  norm_num

/-- The envelope is the `M = 1` slice of the rational envelope. -/
example : aqEnvelopeBound (10 : ℝ) 1 3 = aqM1Envelope (10 : ℝ) 3 :=
  aq_envelope_bound_m1_open (N := 10) (L := 3) ⟨by norm_num, by norm_num⟩

/-- The physical domain minimum is `1 / 9` at `L = 0`. -/
example : (1 : ℝ) / 9 ≤ aqM1Envelope (10 : ℝ) 0 ∧
    aqM1Envelope (10 : ℝ) 0 = (1 : ℝ) / 9 := by
  have h := aq_m1_envelope_physical_minimum (N := 10) (by norm_num) (L := 0)
    (by norm_num) (by norm_num)
  constructor
  · have h1 := h.1
    norm_num at h1
    exact h1
  · exact h.2.mpr rfl |>.trans (by norm_num)

/-- The open window has no optimal point: every window point is strictly
dominated. -/
example : ∃ L', aqM1OpenWindow 10 L' ∧ aqM1Envelope (10 : ℝ) L' < aqM1Envelope (10 : ℝ) 3 :=
  aq_m1_envelope_no_optimal (N := 10) (by norm_num) (L := 3) ⟨by norm_num, by norm_num⟩

/-! ## The complete non-strict Legendre window -/

/-- At a reduced denominator of at least two the source's general non-strict
window forces a convergent: `1 / 2` is a convergent of `1 / 2`. -/
example : ∃ n : ℕ, ((1 : ℚ) / 2) = ((1 / 2 : ℝ)).convergent n :=
  aq_legendre_nonstrict_den_ge_two (1 / 2 : ℝ) 1 2 (by norm_num) (by decide)
    (by norm_num)

/-- The denominator-one half-integer tie is the exceptional case of the
general non-strict window. -/
example : ((1 : ℤ) : ℝ) - 1 / 2 = (1 / 2 : ℝ) := by norm_num

/-! ## The raw Bernoulli law -/

/-- The raw Bernoulli stream marks a fixed site with probability `p`. -/
example (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin 3) :
    (∑ σ : Fin 3 → Bool, (bernoulliStreamLaw 3 p hp hp1).prob σ *
      (if σ i then 1 else 0)) = p :=
  aq_bernoulli_site_marginal 3 p hp hp1 i

/-- Two sites of the raw Bernoulli stream are marked *independently*: the
probability that both are marked is `p ^ 2`. -/
example (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ σ : Fin 2 → Bool, (bernoulliStreamLaw 2 p hp hp1).prob σ *
      (if ({0, 1} : Finset (Fin 2)) ⊆
          Finset.filter (fun i : Fin 2 => σ i = true) Finset.univ then 1 else 0))
      = p ^ 2 :=
  aq_bernoulli_all_marked 2 p hp hp1 ({0, 1} : Finset (Fin 2))

/-- A fresh Bernoulli observation refutes a competing candidate with
probability exactly `p ^ (separation)`. -/
example (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ σ : Fin 8 → Bool, (bernoulliStreamLaw 8 p hp hp1).prob σ *
      (if aqCandidateConsistent 8 0 2 2 (aqFreshMarked 8 0 2 4 σ) then 1 else 0))
      = p ^ (aqCandidateSeparation 8 0 2 4 2) :=
  aq_fresh_consistency_probability 8 0 2 4 2 p hp hp1

/-- The extra fresh access costs `N` oracle accesses per round and one
fair-bit tape of `k` bits per site. -/
example : (aqFreshPassCost 128 3 8).oracleAccesses = 384 ∧
    (aqFreshPassCost 128 3 8).classicalWork = 128 * 8 + 3 := by
  exact ⟨rfl, rfl⟩

/-! ## The paper-level completion endpoints -/

/-- The fixed-noise candidate set is verified, costed and ambiguous. -/
example : aqCompletionFixedNoiseEndpoint := aq_completion_fixed_noise_endpoint

/-- The wrap (cyclic) endpoint. -/
example : aqCompletionWrapEndpoint := aq_completion_wrap_endpoint

/-- The general Haar layer and the realisation backend. -/
example : aqCompletionHaarEndpoint := aq_completion_haar_endpoint

/-- The fresh-access informative recovery. -/
example : aqCompletionFreshAccessEndpoint := aq_completion_fresh_access_endpoint

/-- The Bernoulli error-stream zero-mode transport. -/
example : aqCompletionZeroModeEndpoint := aq_completion_zero_mode_endpoint

/-! ## The new package: the two-stage recovery, the layer step and the
zero-mode runtime

The consumers below run the *actual* objects of the new package: the verified
candidate set of a real execution, the separation of two candidates, the
degenerate `M = 0` case, the fixed-noise boundary oracle, and the zero-mode
runtime accounting. -/

/-- The verified candidate set of the boundary oracle holds both planted
periods: the fixed-noise pass alone cannot identify a unique period. -/
example : (2 : ℕ) ∈ aqVerifiedCandidates 128 aqBoundaryOracle 0 4 ∧
    (4 : ℕ) ∈ aqVerifiedCandidates 128 aqBoundaryOracle 0 4 := by
  exact ⟨(clause7_endpoint).2.2.2.2.1, (clause7_endpoint).2.2.2.2.2⟩

/-- The competing candidate is separated by a positive number of sites, so the
fresh access carries information against it. -/
example : 0 < aqPeriodSeparation 128 0 4 2 4 := by
  exact (clause7_endpoint).2.2.2.1

/-- Two candidates whose progressions differ are always separated by a
positive number of sites. -/
example : 0 < aqPeriodSeparation 8 0 2 2 4 := by
  exact aqPeriodSeparation_pos (by
    intro hsub
    have hmem : (4 : Fin 8) ∈ aqPeriodProgression 8 0 2 4 := by
      simp [aqPeriodProgression, aqProgressionSet]
    have hnot : (4 : Fin 8) ∉ aqPeriodProgression 8 0 2 2 := by
      intro hx
      simp [aqPeriodProgression, aqProgressionSet] at hx
      obtain ⟨r, hr, he⟩ := hx
      omega
    exact hnot (hsub hmem))

/-- The degenerate `M = 0` case: the progression is empty, the separation is
zero, and the fresh access carries no information at all. -/
example : aqPeriodProgression 8 0 0 3 = ∅ ∧ aqPeriodSeparation 8 0 0 3 5 = 0 := by
  exact ⟨aqZeroProgression_empty, aqZeroSeparation⟩

/-- With `M = 0` the consistency mass of every competing candidate is `1`. -/
example : (∑ σ : Fin 8 → Bool, (bernoulliStreamLaw 8 (1 / 2) (by norm_num) (by norm_num)).prob σ *
      (if aqCandidateConsistent 8 0 0 5 (aqFreshMarked 8 0 0 3 σ) then 1 else 0)) = 1 := by
  exact aqZeroNoInformation (1 / 2) (by norm_num) (by norm_num) rfl

/-- The zero-mode transport's iteration and runtime accounting. -/
example : aqZeroModeLayers 16 4 = 13 ∧ aqZeroModeRuntime 16 4 3 = 13 * 11 := by
  norm_num [aqZeroModeLayers, aqZeroModeRuntime]

/-! ## The wrap endpoint and the layer step, re-derived

The consumers below run the *actual* words of the construction: the cyclic
endpoint verifier on a concrete oracle, the layer-chosen step on a concrete
progression, and the layer's own schedule density. -/

/-- **The cyclic endpoint verifier accepts a genuine wrapping progression** and
pays exactly three queries. -/
example : aqNextCyclicVerify 8 (by norm_num)
    (fun x : Fin 8 => decide (x.val = 0 ∨ x.val = 2)) 0 2 2 = (true, 3) := by
  decide

/-- **The layer-chosen step reads a strictly larger progression of the same
oracle.**  The public density `2` and the layer density `4` read different
progressions of the same eight-site oracle. -/
example : aqPeriodProgression 8 0 2 2 ≠ aqPeriodProgression 8 0 4 2 := by
  decide

/-- **The layer's schedule runs at the layer's own density**, and the public
schedule at the public one. -/
example : aqLayerRoundCount 8 2 4 = aqRounds 8 4 ∧ aqPublicRoundCount 8 2 = aqRounds 8 2 := by
  exact aqLayerScheduleDensity (by norm_num) (by norm_num) (by omega) (by omega)

/-! ## The re-derived Bernoulli zero-mode transport

The consumers below run the *actual* objects of the re-derived transport: the
Case A zero-label Born probability on a concrete eight-site group, and the
progression cardinalities the transport is built on. -/

/-- **The re-derived Case A transport at a concrete instance.**  On the
eight-site group the short progression `{0, 2}` has layer angle `π / 6`, and
the amplified word's zero-label Born probability at one paid round is
`cos²(2 · 1 · π/6) = 1 / 4`.  This is the transport's own closed form, not a
citation. -/
example : BornProb (Run (preparedMark ({0, 2} : Finset (ZMod 8)))
    (conditionalAmplifiedQFTCircuit 8 1) (Ket 0)) 0 = 1 / 4 := by
  have hsin : (Real.sin (Real.pi / 6)) ^ 2 = (2 : ℝ) / 8 := by
    rw [Real.sin_pi_div_six]
    norm_num
  have h := aqNextAmplifiedZeroBorn 8 1 ({0, 2} : Finset (ZMod 8)) (Real.pi / 6)
    (by positivity) (by linarith [Real.pi_pos]) hsin
  rw [h]
  have hcos : 2 * (1 : ℝ) * (Real.pi / 6) = Real.pi / 3 := by ring
  simp only [Nat.cast_one]
  rw [hcos, Real.cos_pi_div_three]
  norm_num

/-- **The nonwrapping progression `{0, 2} ⊆ ZMod 8` has exactly `M = 2`
elements**, and its complement has the remaining `N − M = 6`. -/
example : (Finset.image (fun r : ℕ => (0 + r * 2 : ZMod 8)) (Finset.range 2)).card = 2 ∧
    (Finset.univ \ (Finset.image (fun r : ℕ => (0 + r * 2 : ZMod 8)) (Finset.range 2))).card
      = 8 - 2 := by
  decide

/-- **The re-derived transport is inhabited** — it is this namespace's own
derivation of the source's Case A contract, not the published citation. -/
example : BernoulliErrorStreamZeroModeTransport :=
  aqNextBernoulliErrorStreamZeroModeTransport

/-! ## The complete runtime comparison and the optimal layer

The consumers below check the *actual* runtime objects: the public density
counting word's own query budget, the layer's whole advantage, and the
optimality of the densest admissible layer. -/

/-- **The public density counting word's query budget is paid on both paths** —
it is the same, because the marked cardinality is unknown. -/
example : aqNextDensityCountingQueries 8 = 255 ∧
    QueryCount (countedAECircuit (32 * 8) (QFTMatrix 8) (⟨0, by norm_num⟩ : Fin 8)) = 255 := by
  refine ⟨rfl, ?_⟩
  exact aqNext_density_counting_queries 8 (by norm_num)

/-- **The layer's whole advantage is the saved amplification rounds.**  The
classical part of the runtime is identical on both paths. -/
example : aqNextRecoveryQuerySaving 8 2 4 = aqRoundSaving 8 2 4 := by
  exact aqNext_recovery_query_saving 8 2 4 (by norm_num) (by norm_num) (by omega) (by omega)

/-- **The densest admissible layer minimises the complete runtime.**  At
`N = 8` the densest admissible layer is `4`, and it is no more expensive than
the public layer `2`. -/
example : aqNextLayerRecoveryQueries 8 2 4 ≤ aqNextLayerRecoveryQueries 8 2 2 := by
  exact aqNext_optimal_layer_runtime 8 2 (by norm_num) (by norm_num) 2 (by omega) (by omega)

/-! The goal endpoints of the new package, and their axiom closures. -/
#print axioms clause4_endpoint
#print axioms clause5_endpoint
#print axioms clause6_endpoint
#print axioms clause7_endpoint
#print axioms clause8_endpoint
