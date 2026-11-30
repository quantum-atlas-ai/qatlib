/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CompressedQuery.BosonicNorm

@[expose] public section

open Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CompressedQuery.CompressOracle
open Qatlib.Concepts.CompressedQuery.BosonicNorm

/-! The consumers of the legacy auxiliary-operator chain keep its algebraic meaning; the newer
checks additionally cover genuine query unitarity and the normalization counterexample of the
old model. -/

set_option autoImplicit false
noncomputable section

namespace QatlibTests.BosonicQueryRecurrenceRegression

open scoped Matrix.Norms.L2Operator

/-- Single-step norm bound for the legacy non-unitary creation auxiliary operator. -/
example (v : QState (JointBasis (Fin 2) Unit 1 2)) :
    ‖toEuclidean_fromVec (ApplyGate (badRecordProjector (I := Fin 2) (W := Unit) 2)
      (ApplyGate (queryStep (I := Fin 2) (W := Unit) (1 / 2) (0 : Fin 1) true) v))‖ ≤
        Real.sqrt 2 * ‖toEuclidean_fromVec v‖ :=
  (bosonic_bad_record_norm_and_born_mass_bounds (1 / 2) (by norm_num) (by norm_num) (0 : Fin 1) true 2 1 v).1

/-- Norm bound after three iterations of the legacy auxiliary-operator chain. -/
example (v : QState (JointBasis (Fin 2) Unit 1 2)) :
    ‖toEuclidean_fromVec (ApplyGate (badRecordProjector (I := Fin 2) (W := Unit) 2)
      (queryTrajectory (queryStep (I := Fin 2) (W := Unit) (1 / 2) (0 : Fin 1) true) 3 v))‖ ≤
        (Real.sqrt 2) ^ 3 * ‖toEuclidean_fromVec v‖ :=
  (bosonic_bad_record_norm_and_born_mass_bounds (1 / 2) (by norm_num) (by norm_num) (0 : Fin 1) true 2 3 v).2.1

/-- Born-mass bound after three steps of the legacy auxiliary operator, not interpreted as a
normalized probability. -/
example (v : QState (JointBasis (Fin 2) Unit 1 2)) :
    MeasureProb (queryTrajectory (queryStep (I := Fin 2) (W := Unit) (1 / 2)
        (0 : Fin 1) true) 3 v) (badRecordEvent (I := Fin 2) (W := Unit) 2) ≤
      (2 : ℝ) ^ 3 * MeasureProb v Finset.univ :=
  (bosonic_bad_record_norm_and_born_mass_bounds (1 / 2) (by norm_num) (by norm_num) (0 : Fin 1) true 2 3 v).2.2

/-- The annihilation branch uses the same fixed single-word norm bound. -/
example (v : QState (JointBasis (Fin 2) Unit 1 2)) :
    ‖toEuclidean_fromVec (ApplyGate (badRecordProjector (I := Fin 2) (W := Unit) 2)
      (ApplyGate (queryStep (I := Fin 2) (W := Unit) (1 / 2) (0 : Fin 1) false) v))‖ ≤
        Real.sqrt 2 * ‖toEuclidean_fromVec v‖ :=
  badRecord_single_step_norm (1 / 2) (by norm_num) (by norm_num) (0 : Fin 1) false 2 v

/-- The Born mass after projection equals the probability of the same computational-basis
event in the original state. -/
example (v : QState (JointBasis (Fin 2) Unit 1 2)) :
    MeasureProb (ApplyGate (badRecordProjector (I := Fin 2) (W := Unit) 2) v) Finset.univ =
      MeasureProb v (badRecordEvent (I := Fin 2) (W := Unit) 2) :=
  badRecordProjector_mass 2 v

/-- The zero-step recurrence keeps the original state, and the bad-record event probability of
a normalized initial state is at most one. -/
example (v : QState (JointBasis (Fin 2) Unit 1 2)) (hv : Normalized v) :
    MeasureProb v (badRecordEvent (I := Fin 2) (W := Unit) 2) ≤ 1 := by
  have h := badRecord_multi_step_probability_normalized (1 / 2) (by norm_num) (by norm_num)
    (0 : Fin 1) true 2 0 v hv
  simpa [queryTrajectory] using h

example : Normalized (Ket legacyCounterexampleBasis) ∧
    ¬ Normalized (ApplyGate (queryStep (I := Fin 1) (W := Unit) (Q := 0)
      0 (0 : Fin 1) true) (Ket legacyCounterexampleBasis)) := legacyQueryStep_counterexample

example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : QState (XorBasis (Fin 2) Unit)) (hv : Normalized v) :
    Normalized (ApplyGate (Qatlib.Concepts.QueryComplexity.DegreeMethod.databaseXorOracle p) v) :=
  physicalQuery_normalized p hp0 hp1 v hv


/-- The genuine matrix entries of the local one-mode creation operator and the fixed norm
bridge. -/
example : bitCreation true false = 1 ∧ ‖bitCreation‖ ≤ 1 := by
  exact ⟨by simp [bitCreation_entry], bitCreation_norm⟩

/-- One query gives an actual bad-record probability bound strictly below one, allowing
arbitrary algorithm-side unitary gates. -/
example (ψ : QState (((Fin 2) × Bool) × Unit)) (hψ : Normalized ψ)
    (U : AlgorithmMatrix (Fin 2) Unit) (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    MeasureProb (physicalRun (1 / 100) [U] (physicalInitial ψ)) (recordEvent 1) ≤ 99 / 2500 := by
  have hG : algorithmGatesValid [U] := by
    intro V hV
    simpa only [List.mem_singleton.mp hV] using hU
  have h := physicalRun_bad_probability (1 / 100) (by norm_num) (by norm_num) ψ hψ [U] hG 1
  have hc := recordCoupling_sq (1 / 100) (by norm_num) (by norm_num)
  norm_num only [List.length_cons, List.length_nil, Nat.choose_self, Nat.cast_one,
    one_pow, one_mul, Nat.mul_one] at h
  rw [hc] at h
  norm_num at h ⊢
  exact h

/-- Threshold events beyond the query count are strictly zero, not merely bounded by the
constant one. -/
example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ψ : QState (((Fin 2) × Bool) × Unit)) (hψ : Normalized ψ)
    (gates : List (AlgorithmMatrix (Fin 2) Unit)) (hG : algorithmGatesValid gates)
    (k : ℕ) (hk : gates.length < k) :
    MeasureProb (physicalRun p gates (physicalInitial ψ)) (recordEvent k) = 0 := by
  have h := physicalRun_bad_probability p hp0 hp1 ψ hψ gates hG k
  rw [Nat.choose_eq_zero_of_lt hk] at h
  norm_num at h
  exact le_antisymm h (by rw [recordEvent_eq_amplitude_sq]; positivity)

/-- Neither `p = 0` nor `p = 1` can produce a nonempty record. -/
example (p : ℝ) (hp : p = 0 ∨ p = 1)
    (ψ : QState (((Fin 2) × Bool) × Unit)) (hψ : Normalized ψ)
    (gates : List (AlgorithmMatrix (Fin 2) Unit)) (hG : algorithmGatesValid gates) :
    MeasureProb (physicalRun p gates (physicalInitial ψ)) (recordEvent 1) = 0 := by
  rcases hp with rfl | rfl
  · have h := physicalRun_bad_probability 0 (by norm_num) (by norm_num) ψ hψ gates hG 1
    norm_num [recordCoupling] at h
    exact le_antisymm h (by rw [recordEvent_eq_amplitude_sq]; positivity)
  · have h := physicalRun_bad_probability 1 (by norm_num) (by norm_num) ψ hψ gates hG 1
    norm_num [recordCoupling] at h
    exact le_antisymm h (by rw [recordEvent_eq_amplitude_sq]; positivity)

/-- Repeating the same physical query twice restores the initial state, covering address
superposition and database entanglement. -/
example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : QState (XorBasis (Fin 2) Unit)) : physicalRun p [1,1] v = v :=
  physicalRun_repeat p hp0 hp1 v

/-- With zero queries the `k = 0` event has probability one, and the positive-threshold
amplitude is zero. -/
example (ψ : QState (((Fin 2) × Bool) × Unit)) (hψ : Normalized ψ) :
    MeasureProb (physicalRun 0 [] (physicalInitial ψ)) (recordEvent 0) = 1 ∧
    recordAmplitude 1 (physicalRun 0 [] (physicalInitial ψ)) = 0 := by
  constructor
  · rw [recordEvent_eq_amplitude_sq, physicalRun, List.foldl_nil, recordAmplitude_zero,
      normalized_euclidean_norm _ (physicalInitial_normalized ψ hψ)]
    norm_num
  · exact recordAmplitude_initial_pos 0 ψ

/-- The full amplitude of the same final state after decompression, consuming the plain
random-oracle law directly. -/
example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ψ : QState (((Fin 2) × Bool) × Unit))
    (gates : List (AlgorithmMatrix (Fin 2) Unit)) (q : ((Fin 2) × Bool) × Unit) (x : Fin 2 → Bool) :
    ApplyGate (TensorGate (1 : Matrix _ _ ℂ) (decompressGate p))
      (physicalRun p gates (physicalInitial ψ)) (q,x) =
        bernoulliState p x * Qatlib.Foundations.QueryWordCore.Circuit.Run (workspaceBitOracle x) (physicalCircuit gates) ψ q :=
  physicalRun_oracle_law p hp0 hp1 gates ψ q x

end QatlibTests.BosonicQueryRecurrenceRegression
