/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.Waterfill.LevelFidelity.CoherentReweightingBoundary
public import Qatlib.Papers.RejectSample11.MainResults.ReweightingApplicationsEffective

@[expose] public section

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.WaterLevel.WaterPrecision
open Qatlib.Concepts.Waterfill.LevelFidelity
open Qatlib.Concepts.Waterfill.LevelFidelity.WaterLevelFidelity
open Qatlib.Concepts.Waterfill.LevelSearch
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Papers.RejectSample11.MainResults

/-!
# Strict consumer for the coherent reweighting construction

This module consumes the endpoint theorems of the construction directly:

* the extended-domain transport of the water-level chain (`gext1_complete`),
  checked on the one-label degenerate bracket, where the bracket collapses to a
  singleton and realizes exactly the top fidelity;
* the certified effective level selection (`gext2_complete`), whose
  certificate, the explicit domination of every exact realization and the
  certified precision are consumed;
* the uniform source-access lower bound (`gext3_complete`), whose easy
  boundary instance — one label, one hidden dimension, the empty paid word —
  is checked not to be excluded;
* the application of the actual paid program (`gext4_complete`), whose clipped
  profile is checked to be the clipped family of the program and to agree with
  the real BHSP clip.
-/
set_option autoImplicit false

namespace QatlibTests

open scoped BigOperators

/-- The one-label source table of the degenerate instance. -/
def degeneratePi : Fin 1 → ℝ := fun _ => 1

/-- The one-label target table of the degenerate instance. -/
def degenerateSig : Fin 1 → ℝ := fun _ => 1

/-- The one-label instance is a closed (degenerate) bracket of the
extended-domain transport: the end conditions and both tight witnesses hold
at the single level `1`. -/
theorem degenerate_extendedBracket :
    ExtendedBracket degeneratePi degenerateSig 1 1 := by
  have hne : ∀ i : Fin 1, i = 0 := by
    intro i
    have hlt := i.isLt
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro i; simp [degeneratePi]
  · intro i; simp [degenerateSig]
  · intro i h
    rw [hne i] at h
    simp [degenerateSig] at h
  · intro i hi
    rw [hne i] at hi
    simp [degeneratePi, degenerateSig] at hi ⊢
  · intro i hi
    rw [hne i] at hi
    simp [degeneratePi, degenerateSig] at hi ⊢
  · refine ⟨0, ?_, ?_⟩
    · simp [degeneratePi]
    · rw [hne 0]
      simp [degeneratePi, degenerateSig]
  · refine ⟨0, ?_, ?_, ?_⟩
    · simp [degenerateSig]
    · simp [degeneratePi]
    · rw [hne 0]
      simp [degeneratePi, degenerateSig]

/-- Consumer of `gext1_complete`: on the degenerate bracket the clipped family
is the source table, the clipped mass is the full source mass, and the bracket
realizes *exactly* the top fidelity — no other fidelity is realizable there. -/
theorem gext1_degenerate_realizes_pmax :
    realDot degeneratePi degenerateSig 1 ^ 2
        = 1 * realMass degeneratePi degenerateSig 1 ↔
      1 = realPmax degeneratePi degenerateSig := by
  have hπn : (∑ i, degeneratePi i ^ 2) = 1 := by
    unfold degeneratePi
    rw [Fin.sum_univ_one]
    norm_num
  have hσn : (∑ i, degenerateSig i ^ 2) = 1 := by
    unfold degenerateSig
    rw [Fin.sum_univ_one]
    norm_num
  have hEB := degenerate_extendedBracket
  have hpmin : realPmin degeneratePi degenerateSig ≤ 1 := by
    unfold realPmin degeneratePi degenerateSig
    rw [Fin.sum_univ_one]
    norm_num
  have hpmax : 1 ≤ realPmax degeneratePi degenerateSig := by
    unfold realPmax degeneratePi degenerateSig
    rw [Fin.sum_univ_one]
    norm_num
  have h := gext1_complete 1 degeneratePi degenerateSig 1 1 1 hπn hσn hEB hpmin hpmax
  exact h.2.2.2.2.2.2.2.2.1 rfl

/-- Consumer of `gext1_complete`: the zero-σ coordinates cancel out of the
clipped family on the degenerate instance. -/
theorem gext1_zero_sigma_cancels :
    ∀ i, degenerateSig i = 0 → realFill degeneratePi degenerateSig 1 i = 0 := by
  have hπn : (∑ i, degeneratePi i ^ 2) = 1 := by
    unfold degeneratePi
    rw [Fin.sum_univ_one]
    norm_num
  have hσn : (∑ i, degenerateSig i ^ 2) = 1 := by
    unfold degenerateSig
    rw [Fin.sum_univ_one]
    norm_num
  have hEB := degenerate_extendedBracket
  have hpmin : realPmin degeneratePi degenerateSig ≤ 1 := by
    unfold realPmin degeneratePi degenerateSig
    rw [Fin.sum_univ_one]
    norm_num
  have hpmax : 1 ≤ realPmax degeneratePi degenerateSig := by
    unfold realPmax degeneratePi degenerateSig
    rw [Fin.sum_univ_one]
    norm_num
  have h := gext1_complete 1 degeneratePi degenerateSig 1 1 1 hπn hσn hEB hpmin hpmax
  exact h.1

/-- Consumer of `gext2_complete`: the certificate of the `k`-step rational
fidelity search is exposed together with the explicit domination of every
exact realization and the certified precision of the selected level. -/
theorem gext2_certificate_exposed :
    ∀ (m : ℕ) (π σ : Fin m → ℚ) (p : ℚ) (k : ℕ),
      (∀ i, 0 ≤ π i) → (∀ i, 0 ≤ σ i) →
      (∑ i, (π i : ℝ) ^ 2) = 1 → (∑ i, (σ i : ℝ) ^ 2) = 1 →
      computedFidelity π σ (computedWaterHigh π σ) < p →
      p ≤ computedPmax π σ →
      CertifiedBracket π σ p k ∧
      (searchWork m k).divisions = m ∧
      (searchWork m k).energyEvaluations = m * k ∧
      (searchWork m k).comparisons = k ∧
      (∀ γt,
        0 < realMass (fun i => (π i : ℝ)) (fun i => (σ i : ℝ)) γt →
        realDot (fun i => (π i : ℝ)) (fun i => (σ i : ℝ)) γt ^ 2 =
          (p : ℝ) * realMass (fun i => (π i : ℝ)) (fun i => (σ i : ℝ)) γt →
        γt ≤ selectedLevel π σ p k) ∧
      (∃ γt,
        realDot (fun i => (π i : ℝ)) (fun i => (σ i : ℝ)) γt ^ 2 =
          (p : ℝ) * realMass (fun i => (π i : ℝ)) (fun i => (σ i : ℝ)) γt ∧
        (selectedLevel π σ p k : ℝ) - ((computedWaterHigh π σ : ℝ) / 2 ^ k) ≤ γt ∧
        γt ≤ (selectedLevel π σ p k : ℝ) + ((computedWaterHigh π σ : ℝ) / 2 ^ k)) ∧
      (∀ γt, 0 ≤ γt →
        |γt - (selectedLevel π σ p k : ℝ)| ≤ ((computedWaterHigh π σ : ℝ) / 2 ^ k) →
        |realMass (fun i => (π i : ℝ)) (fun i => (σ i : ℝ)) γt
            - realMass (fun i => (π i : ℝ)) (fun i => (σ i : ℝ)) (selectedLevel π σ p k)|
          ≤ 2 * ((computedWaterHigh π σ : ℝ) / 2 ^ k) * (∑ i, (σ i : ℝ) * (π i : ℝ))) :=
  fun m π σ p k hπ hσ hπn hσn hfid hmax =>
    gext2_complete m π σ p hπ hσ hπn hσn hfid hmax k

/-- Consumer of `gext3_complete`: the easy boundary instance is *not* excluded
by the hard-family lower bound — on one label and one hidden dimension the
empty paid word already succeeds, and the state-conversion / filtered-γ₂
consumer is refuted there. -/
theorem gext3_easy_instance_not_excluded :
    ReweightingSuccess (D := 1) ((0, 0) : Fin 1 × Fin 1) easyPi easySig (1 : ℝ) 1
        (List.nil : List (PreparedStep ((Fin 1 × Fin 1) × Bool))) ∧
      ¬ FilteredGamma2LowerConsumer (D := 1) easyPi easySig (1 : ℝ) 1 (0 : ℝ) 1 1 := by
  refine ⟨easyInstance_success, ?_⟩
  have hmass : 0 < levelMass easyPi easySig (1 : ℝ) := by
    have hm : levelMass easyPi easySig (1 : ℝ) = 1 := by
      unfold levelMass levelFill easyPi easySig
      rw [Fin.sum_univ_one]
      norm_num
    rw [hm]; norm_num
  exact gext3_filtered_consumer_of_zero_query_word easyPi easySig (1 : ℝ) 1 1 1 0 hmass
    easyInstance_success (by
      show preparedInputQueries (List.nil : List (PreparedStep ((Fin 1 × Fin 1) × Bool))) = 0
      rfl)

/-- Consumer of `gext3_complete`: the state-conversion / filtered-γ₂ consumer
delivers the source-optimal query lower bound. -/
theorem gext3_consumer_gives_query_lower_bound :
    ∀ (m D : ℕ) (π σ : Fin m → ℚ) (γ p δ c cδ : ℝ),
      0 < levelMass π σ γ →
      (FilteredGamma2LowerConsumer (D := D) π σ γ p δ c cδ →
        SourceQueryBound (D := D) π σ γ p c) := by
  intro m D π σ γ p δ c cδ hmass
  exact (gext3_complete m D π σ γ p δ c cδ hmass).1

/-- Consumer of `gext4_complete`: the rational clipped profile of the
application is the clipped family of the paid program, and it agrees with the
real BHSP clip at the `n = 2` instance. -/
theorem gext4_clip_identification :
    ∀ (n : ℕ) (fHat : Fin (2 ^ n) → ℚ) (c : ℚ) (γ : ℝ) (w : Fin (2 ^ n)),
      bhspClipQ fHat c γ w = levelFill (bhspPiQ fHat) (flatSigmaQ (2 ^ n) c) γ w ∧
      (n = 2 → bhspClipQ fHat (1 / 2 : ℚ) γ w = bhspEps (fun x => (fHat x : ℝ)) γ w) :=
  fun _n fHat c γ w =>
    ⟨bhspClipQ_identification fHat c γ w, fun h2 => bhspClipQ_eq_bhspEps h2 fHat γ w⟩

end QatlibTests
