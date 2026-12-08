/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QemShadows23.MainResults.SignedPovm
import Mathlib.Tactic

/-! Actual six-outcome qubit consumers of the signed PEC score. -/

@[expose] public section

namespace QatlibTests.QemSignedPovm

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Papers.QemShadows23.MainResults.SignedPovm
open scoped BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- An ordinary module consumes the signed finite-POVM result. -/
theorem use_signed_povm : SignedPovmSpec :=
  proves_signed_povm

/-- Two physically identical preparation channels can occur as different terms with
coefficients two and minus one. -/
def twoCoefficients : Bool → ℝ := fun k => if k then 2 else -1

/-- The two-term example has strictly positive sampling overhead. -/
theorem two_coefficients_pos : 0 < overhead twoCoefficients := by
  norm_num [overhead, twoCoefficients, Fintype.sum_bool]

/-- The actual six-outcome Pauli inverse snapshot has unit trace on every outcome. -/
private theorem pauli_identity_score (o : Fin 3 × Fin 2) :
    povmStatistic pauliEnsemblePOVM pauliEnsemblePOVM_bijective 1 o = 1 := by
  have h := congrArg Matrix.trace
    (povmMeasurementMap_snapshot pauliEnsemblePOVM pauliEnsemblePOVM_bijective o)
  rw [povmMeasurementMap_pauliEnsemble, Matrix.trace_smul,
    ensembleMeasurementMap_trace uniformPauliAxes pauliBasisMatrix pauliBasisMatrix_unitary,
    pauliEnsemblePOVM_effect, Matrix.trace_smul,
    ensembleProjector_trace pauliBasisMatrix pauliBasisMatrix_unitary] at h
  simp only [smul_eq_mul] at h
  have htrace := mul_left_cancel₀ (by norm_num : (1 / 3 : ℂ) ≠ 0) h
  simp [povmStatistic, htrace]

/-- The moment effect of the identity has unit trace pairing with any density input. -/
private theorem pauli_identity_moment (ρ : Operator 2) (hρ : IsDensityOperator ρ) :
    (Matrix.trace ((povmMomentEffect pauliEnsemblePOVM pauliEnsemblePOVM_bijective 1) * ρ)).re =
      1 := by
  rw [← povm_expect_statistic_sq pauliEnsemblePOVM pauliEnsemblePOVM_bijective ρ hρ 1]
  simp only [pauli_identity_score, one_pow, FinDist.expect, mul_one]
  exact (povmRecordLaw pauliEnsemblePOVM ρ hρ).sum_one

/-- The actual qubit PEC record has mean one, second moment nine, and variance eight.
Its ordinary variance bound uses the squared overhead, since the unsigned shadow bound is one. -/
theorem two_signed_terms_identity (ρ : Operator 2) (hρ : IsDensityOperator ρ) :
    let record := pecRecord pauliEnsemblePOVM twoCoefficients two_coefficients_pos
      (fun _ => ρ) (fun _ => hρ)
    let score := signedScore pauliEnsemblePOVM pauliEnsemblePOVM_bijective twoCoefficients 1
    record.expect score = 1 ∧ record.expect (fun z => score z ^ 2) = 9 ∧
      record.variance score = 8 ∧
      overhead twoCoefficients * shadowBound pauliEnsemblePOVM pauliEnsemblePOVM_bijective 1 = 3 := by
  intro record score
  have signed_sum : (∑ k : Bool, (twoCoefficients k : ℂ) • ρ) = ρ := by
    rw [← Finset.sum_smul]
    have h : (∑ k : Bool, (twoCoefficients k : ℂ)) = 1 := by
      norm_num [twoCoefficients, Fintype.sum_bool]
    rw [h, one_smul]
  have unsigned_sum : averagePreparation twoCoefficients two_coefficients_pos (fun _ => ρ) = ρ := by
    rw [averagePreparation, ← Finset.sum_smul, ← Complex.ofReal_sum,
      (termLaw twoCoefficients two_coefficients_pos).sum_one, Complex.ofReal_one, one_smul]
  have cost : overhead twoCoefficients = 3 := by
    norm_num [overhead, twoCoefficients, Fintype.sum_bool]
  have hmean : record.expect score = 1 := by
    have h := (use_signed_povm Bool (Fin 3 × Fin 2) 2 pauliEnsemblePOVM
      pauliEnsemblePOVM_bijective twoCoefficients two_coefficients_pos
      (fun _ => ρ) (fun _ => hρ) ρ 1 signed_sum).2.1
    simpa [record, score, hρ.2] using h
  have hsquare : record.expect (fun z => score z ^ 2) = 9 := by
    dsimp only [record, score]
    rw [signed_score_second_moment, unsigned_sum, pauli_identity_moment ρ hρ, cost]
    norm_num
  have hshadow : shadowBound pauliEnsemblePOVM pauliEnsemblePOVM_bijective 1 = 1 := by
    unfold shadowBound
    have hset : {x : ℝ | ∃ σ : Operator 2, IsDensityOperator σ ∧
        x = (Matrix.trace (povmMomentEffect pauliEnsemblePOVM pauliEnsemblePOVM_bijective 1 * σ)).re}
          = ({1} : Set ℝ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        exact pauli_identity_moment σ hσ
      · intro hx
        exact ⟨ρ, hρ, hx.trans (pauli_identity_moment ρ hρ).symm⟩
    rw [hset, csSup_singleton]
  refine ⟨hmean, hsquare, ?_, by rw [cost, hshadow, mul_one]⟩
  rw [FinDist.variance_eq_expect_sq_sub, hmean, hsquare]
  norm_num

end QatlibTests.QemSignedPovm
