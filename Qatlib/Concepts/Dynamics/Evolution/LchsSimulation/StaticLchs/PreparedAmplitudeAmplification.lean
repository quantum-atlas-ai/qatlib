/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedRotation
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedQueryCircuit
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.HybridError
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.ReadoutError

@[expose] public section

/-!
# Prepared amplitude amplification with separate access counters

`preparedAAState`, `preparedMark`, and `preparedAAIterate` describe amplitude amplification from
a state produced by a preparation unitary. The imported prepared rotation relates the query circuit to its
two-component rotation, computes its Born success, and handles the zero and unit success
endpoints. `preparedAAWord` records data queries, preparation queries, and fixed gates
separately.

The mathematical background is described in [BrassardEtAl2002].

## Main statements

* `prepared_aa_actual_circuit`: identifies the circuit action and exact gate and query counts.
* `prepared_aa_born_success`: gives success probability `sin ((2 * k + 1) * θ) ^ 2`.
* `prepared_aa_separate_access_word`: proves correctness and separate access counts of the
  prepared word.

## References

* [Brassard et al., 2002][BrassardEtAl2002]
-/

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.PhaseGeometry.Phase

set_option autoImplicit false

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralReadout.PhaseReadout Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath.BornBridge

namespace Qatlib.Concepts.LchsSimulation.StaticLchs

open Matrix Qatlib.Concepts.PhaseGeometry.Phase
open scoped Matrix.Norms.L2Operator

/-- The prepared instruction word for `k` amplification iterations, with data access,
preparation access, and fixed reflections represented separately. -/
noncomputable def preparedAAWord {I : Type} [Fintype I] [DecidableEq I] (j₀ : I) (k : ℕ) :
    List (PreparedStep I) :=
  (List.replicate k
    [PreparedStep.prepareForward, .gate (ReflectionAbout (outerProduct (Ket j₀))),
      .prepareBackward, .dataForward]).flatten ++ [.prepareForward]

/-- The marked and unmarked components sum to the normalized prepared state, are orthogonal, and
have squared norms equal to the marked probability and its complement. -/
theorem prepared_aa_good_bad_geometry {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (j₀ : I) (S : Finset I) (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    let ψ := preparedAAState A j₀
    let good := Collapse ψ S
    let bad := ψ-good
    good+bad = ψ ∧ Qatlib.Foundations.PureStateMath.Inner good bad = 0 ∧
    ‖toEuclidean_fromVec good‖^2 = MeasureProb ψ S ∧
    ‖toEuclidean_fromVec bad‖^2 = 1-MeasureProb ψ S ∧ 0 ≤ MeasureProb ψ S ∧ MeasureProb ψ S ≤ 1 := by
  simp only [norm_toEuclidean_fromVec_sq]
  exact prepared_aa_component_masses A j₀ S hA

/-- Replacing the marking reflection by a unitary oracle changes the output norm by at most `k *
‖O - preparedMark S‖` and the marked probability by at most twice that quantity. -/
theorem prepared_aa_oracle_error {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (j₀ : I) (S : Finset I) (O : Matrix I I ℂ) (k : ℕ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) :
    ‖toEuclidean_fromVec (Run O (preparedAACircuit A j₀ k) (Ket j₀) -
      Run (preparedMark S) (preparedAACircuit A j₀ k) (Ket j₀))‖ ≤ (k:ℝ)*‖O-preparedMark S‖ ∧
    |MeasureProb (Run O (preparedAACircuit A j₀ k) (Ket j₀)) S -
      MeasureProb (Run (preparedMark S) (preparedAACircuit A j₀ k) (Ket j₀)) S| ≤
      2*(k:ℝ)*‖O-preparedMark S‖ := by
  have hC := (prepared_aa_actual_circuit A j₀ S k hA).1
  have hM := (prepared_aa_reflection_and_access A j₀ S hA).1
  have h1 := norm_run_sub_run_le_queryCount O (preparedMark S) (preparedAACircuit A j₀ k)
    (Ket j₀) hO hM hC
  rw [(normalized_iff_norm_toEuclidean_fromVec (Ket j₀)).mp (normalized_ket j₀), mul_one,
    (prepared_aa_actual_circuit A j₀ S k hA).2.1] at h1
  refine ⟨h1, ?_⟩
  have h2 := measureProb_run_sub_le_queryCount O (preparedMark S)
    (preparedAACircuit A j₀ k) (Ket j₀) S hO hM hC (normalized_ket j₀)
  rw [(prepared_aa_actual_circuit A j₀ S k hA).2.1] at h2
  exact h2

section Word

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Evaluating a flattened list of `k` copies of a prepared block gives the `k`th power of its
evaluation. -/
private theorem evaluatePrepared_flatten_replicate (U B : Matrix I I ℂ)
    (block : List (PreparedStep I)) (k : ℕ) :
    evaluatePrepared U B (List.replicate k block |>.flatten)
      = (evaluatePrepared U B block)^k := by
  induction k with
  | zero => simp [evaluatePrepared]
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, evaluatePrepared_append, ih, pow_succ']

omit [Fintype I] [DecidableEq I] in

/-- Replicating a prepared block `k` times multiplies each data-query, input-query, and
fixed-gate count by `k`. -/
private theorem counts_flatten_replicate (block : List (PreparedStep I)) (k : ℕ) :
    preparedDataQueries (List.replicate k block |>.flatten)
      = k * preparedDataQueries block ∧
    preparedInputQueries (List.replicate k block |>.flatten)
      = k * preparedInputQueries block ∧
    preparedFixedGates (List.replicate k block |>.flatten)
      = k * preparedFixedGates block := by
  induction k with
  | zero => simp [preparedDataQueries, preparedInputQueries, preparedFixedGates]
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons]
      obtain ⟨e1, e2, e3⟩ := preparedCounts_append block (List.replicate k block).flatten
      obtain ⟨d1, i1, f1⟩ := ih
      rw [e1, e2, e3, d1, i1, f1]
      exact ⟨by ring, by ring, by ring⟩

/-- The prepared amplification word is valid, uses `k` data queries, `2 * k + 1` input queries
and `k` fixed gates, and evaluates to the actual prepared amplification action. -/
theorem prepared_aa_separate_access_word {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (j₀ : I) (S : Finset I) (k : ℕ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    PreparedCircuitValid (preparedAAWord j₀ k) ∧ preparedDataQueries (preparedAAWord j₀ k) = k ∧
    preparedInputQueries (preparedAAWord j₀ k) = 2*k+1 ∧ preparedFixedGates (preparedAAWord j₀ k) = k ∧
    evaluatePrepared (preparedMark S) A (preparedAAWord j₀ k) = (preparedAAIterate A j₀ S)^k * A ∧
    ApplyGate (evaluatePrepared (preparedMark S) A (preparedAAWord j₀ k)) (Ket j₀) =
      Run (preparedMark S) (preparedAACircuit A j₀ k) (Ket j₀) := by
  have hwordeq : preparedAAWord j₀ k
      = (List.replicate k
          [PreparedStep.prepareForward, .gate (ReflectionAbout (outerProduct (Ket j₀))),
            .prepareBackward, .dataForward]).flatten ++ [.prepareForward] := rfl
  have hblockEval : evaluatePrepared (preparedMark S) A
      [PreparedStep.prepareForward, .gate (ReflectionAbout (outerProduct (Ket j₀))),
        .prepareBackward, .dataForward]
      = preparedAAIterate A j₀ S := by
    simp only [evaluatePrepared, preparedInstruction]
    rw [Matrix.mul_one]
    simp only [← Matrix.mul_assoc]
    rfl
  have hblockData : preparedDataQueries
      ([PreparedStep.prepareForward, .gate (ReflectionAbout (outerProduct (Ket j₀))),
        .prepareBackward, .dataForward] : List (PreparedStep I)) = 1 := rfl
  have hblockInput : preparedInputQueries
      ([PreparedStep.prepareForward, .gate (ReflectionAbout (outerProduct (Ket j₀))),
        .prepareBackward, .dataForward] : List (PreparedStep I)) = 2 := rfl
  have hblockFixed : preparedFixedGates
      ([PreparedStep.prepareForward, .gate (ReflectionAbout (outerProduct (Ket j₀))),
        .prepareBackward, .dataForward] : List (PreparedStep I)) = 1 := rfl
  obtain ⟨q1, q2, q3⟩ := counts_flatten_replicate
    ([PreparedStep.prepareForward, .gate (ReflectionAbout (outerProduct (Ket j₀))),
      .prepareBackward, .dataForward] : List (PreparedStep I)) k
  have hlastData : preparedDataQueries
      ([PreparedStep.prepareForward] : List (PreparedStep I)) = 0 := rfl
  have hlastInput : preparedInputQueries
      ([PreparedStep.prepareForward] : List (PreparedStep I)) = 1 := rfl
  have hlastFixed : preparedFixedGates
      ([PreparedStep.prepareForward] : List (PreparedStep I)) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨t, ht, hct⟩ := List.mem_flatten.mp hc
      have htb : t = [PreparedStep.prepareForward,
          .gate (ReflectionAbout (outerProduct (Ket j₀))), .prepareBackward,
          .dataForward] := (List.mem_replicate.mp ht).2
      rw [htb] at hct
      rcases List.mem_cons.mp hct with h | h
      · subst h; trivial
      · rcases List.mem_cons.mp h with h | h
        · subst h
          exact outerProduct_reflection_unitary (normalized_ket j₀)
        · rcases List.mem_cons.mp h with h | h
          · subst h; trivial
          · rcases List.mem_cons.mp h with h | h
            · subst h; trivial
            · simp at h
    · have hc' : c = PreparedStep.prepareForward := List.mem_singleton.mp hc
      subst hc'
      trivial
  · rw [hwordeq]
    obtain ⟨e1, _, _⟩ := preparedCounts_append
      ((List.replicate k
          [PreparedStep.prepareForward, .gate (ReflectionAbout (outerProduct (Ket j₀))),
            .prepareBackward, .dataForward]).flatten)
      [PreparedStep.prepareForward]
    rw [e1, q1, hblockData, hlastData]
    simp
  · rw [hwordeq]
    obtain ⟨_, e2, _⟩ := preparedCounts_append
      ((List.replicate k
          [PreparedStep.prepareForward, .gate (ReflectionAbout (outerProduct (Ket j₀))),
            .prepareBackward, .dataForward]).flatten)
      [PreparedStep.prepareForward]
    rw [e2, q2, hblockInput, hlastInput]
    omega
  · rw [hwordeq]
    obtain ⟨_, _, e3⟩ := preparedCounts_append
      ((List.replicate k
          [PreparedStep.prepareForward, .gate (ReflectionAbout (outerProduct (Ket j₀))),
            .prepareBackward, .dataForward]).flatten)
      [PreparedStep.prepareForward]
    rw [e3, q3, hblockFixed, hlastFixed]
    simp
  · rw [hwordeq, evaluatePrepared_append, evaluatePrepared_flatten_replicate, hblockEval]
    simp [evaluatePrepared, preparedInstruction]
  · rw [hwordeq, evaluatePrepared_append, evaluatePrepared_flatten_replicate, hblockEval]
    simp only [evaluatePrepared, preparedInstruction, Matrix.mul_one]
    rw [(prepared_aa_actual_circuit A j₀ S k hA).2.2.2, applyGate_mul]
    rfl

end Word

end Qatlib.Concepts.LchsSimulation.StaticLchs
