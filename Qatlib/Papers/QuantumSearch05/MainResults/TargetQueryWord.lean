/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.StepAlgebra
public import Qatlib.Papers.QuantumSearch05.MainResults.UncertaintyLaw

@[expose] public section

/-!
# Target-query accounting for fixed-point search

[Grover2005], Section 4, Equation (3), recursively interleaves preparation, its inverse,
and two selective phase shifts. The word here charges the target phase and its adjoint
as target queries. Source phases are fixed gates, and calls to the base preparation
and its adjoint are counted separately. The branch probabilities and the query counts
refer to this same executable word.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QuantumSearch05.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU.LCUFixedPoint
open Qatlib.Papers.QuantumSearch05.MainResults

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The depth-`m` prepared word, with a distinct label for each use of the target phase.
Each inserted inverse word includes adjoints of both oracle types. -/
def fixedPointTargetWord (s : H) : ℕ → List (PreparedStep H)
  | 0 => [.prepareForward]
  | m + 1 =>
      let w := fixedPointTargetWord s m
      w ++ [.gate (sourcePhaseShift (outerProduct (Ket s)))] ++ inverseWord w ++
        [.dataForward] ++ w

/-- Executing the target-query word is exactly the recursive fixed-point iterate. -/
theorem fixed_point_target_word_evaluate (U P : Matrix H H ℂ) (s : H) (m : ℕ) :
    evaluatePrepared (sourcePhaseShift P) U (fixedPointTargetWord s m) = iterate U P s m := by
  induction m with
  | zero => simp [fixedPointTargetWord, evaluatePrepared, preparedInstruction]
  | succ m ih =>
      simp [fixedPointTargetWord, evaluatePrepared_append, evaluatePrepared, preparedInstruction,
        inverseWord_evaluate, ih, iterate_succ, fixedPointStep_eq, Matrix.mul_assoc]

/-- The actual word uses `qₘ` target calls, `2qₘ+1` input-preparation calls, and
`qₘ` fixed source-phase gates, counting forward and inverse calls equally. -/
theorem fixed_point_target_word_counts (s : H) (m : ℕ) :
    preparedDataQueries (fixedPointTargetWord s m) = queries m ∧
    preparedInputQueries (fixedPointTargetWord s m) = 2 * queries m + 1 ∧
    preparedFixedGates (fixedPointTargetWord s m) = queries m := by
  induction m with
  | zero =>
      simp [fixedPointTargetWord, queries, preparedDataQueries, preparedInputQueries,
        preparedFixedGates]
  | succ m ih =>
      have h := inverseWord_counts (fixedPointTargetWord s m)
      simp only [fixedPointTargetWord, data_append, input_append, gates_append, h.1, h.2.1,
        h.2.2, ih.1, ih.2.1, ih.2.2, preparedDataQueries, preparedInputQueries,
        preparedFixedGates, queries_succ]
      omega

/-- With a unitary preparation and an orthogonal target projector, the output of the actual
word is normalized. The failure probability is the initial failure raised to twice the
word's target-query count plus one, and the success probability is its complement. -/
theorem fixed_point_target_word_readout (U P : Matrix H H ℂ) (s : H)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hP : IsOrthogonalProjector P)
    (ε : ℝ) (hε : ProjectiveBranchMass P true (U *ᵥ Ket s) = 1 - ε) (m : ℕ) :
    let w := fixedPointTargetWord s m
    let ψ := ApplyGate (evaluatePrepared (sourcePhaseShift P) U w) (Ket s)
    preparedDataQueries w = queries m ∧
    preparedInputQueries w = 2 * queries m + 1 ∧
    preparedFixedGates w = queries m ∧
    Normalized ψ ∧
    ProjectiveBranchMass P false ψ = ε ^ (2 * preparedDataQueries w + 1) ∧
    ProjectiveBranchMass P true ψ = 1 - ε ^ (2 * preparedDataQueries w + 1) := by
  have hnorm : Normalized (iterate U P s m *ᵥ Ket s) :=
    normalized_applyGate (iterate_unitary U P s hU hP m) (normalized_ket s)
  have hsuccess := iterate_success_eq_one_sub_pow_queries U P s hU hP ε hε m
  have htotal := projectiveBranchMass_add hP (iterate U P s m *ᵥ Ket s)
  rw [measureProb_univ hnorm, hsuccess] at htotal
  have hfail : ProjectiveBranchMass P false (iterate U P s m *ᵥ Ket s) =
      ε ^ (2 * queries m + 1) := by linarith only [htotal]
  have hcounts := fixed_point_target_word_counts s m
  dsimp only
  rw [fixed_point_target_word_evaluate, hcounts.1]
  exact ⟨rfl, hcounts.2.1, hcounts.2.2, hnorm, hfail, hsuccess⟩

/-- With the Hadamard preparation and a computational marked set, the executed word
has the ordinary Born success probability computed from the marked fraction and the actual
number of target queries. -/
theorem hadamard_fixed_point_marked_probability (n : ℕ) (M : Finset (Reg n)) (m : ℕ) :
    let s := ZeroStr n
    let w := fixedPointTargetWord s m
    let ψ := ApplyGate (evaluatePrepared (sourcePhaseShift (Projector M)) (HadamardN n) w)
      (Ket s)
    MeasureProb ψ M =
      1 - (1 - (M.card : ℝ) / Fintype.card (Reg n)) ^ (2 * preparedDataQueries w + 1) := by
  have hprob : ProjectiveBranchMass (Projector M) true
      (HadamardN n *ᵥ Ket (ZeroStr n)) =
      1 - (1 - (M.card : ℝ) / Fintype.card (Reg n)) := by
    rw [show HadamardN n *ᵥ Ket (ZeroStr n) = ApplyGate (HadamardN n) (Ket (ZeroStr n)) from rfl,
      applyGate_hadamardN_ket_zero, projectiveBranchMass_projector, measureProb_uniform]
    ring
  have h := fixed_point_target_word_readout (HadamardN n) (Projector M) (ZeroStr n)
    (hadamardN_unitary n) (projector_isOrthogonalProjector M) _ hprob m
  dsimp only
  rw [← projectiveBranchMass_projector M]
  exact h.2.2.2.2.2

end Qatlib.Papers.QuantumSearch05.MainResults
