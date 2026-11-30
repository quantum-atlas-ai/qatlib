/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdaptiveTest26.MainResults.PureCertification

/-!
# Pure-reference certification on a qubit

The reference has two nonzero amplitudes, and the unknown state is a computational
basis projection. The one-copy passing probability is strictly between zero and one.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AdaptiveTest26.MainResults
open Qatlib.Papers.AdaptiveTest26.MainResults

set_option autoImplicit false
set_option warningAsError true

/-- The qubit with amplitudes three fifths and four fifths. -/
private noncomputable def reference : QState (Fin 2) :=
  fun i => ((if i = 0 then (3 / 5 : ℝ) else 4 / 5 : ℝ) : ℂ)

/-- The two squared amplitudes sum to one. -/
private theorem reference_normalized : Normalized reference := by
  norm_num [Normalized, reference, Fin.sum_univ_two, Complex.norm_real]

/-- Measuring the reference projection on the first basis state passes with probability
nine twenty-fifths. -/
private theorem reference_pass_probability :
    outcomeProb (pureReferenceEffects reference) (basisProj 2 0) 0 = 9 / 25 := by
  norm_num [pureReferenceEffects, outcomeProb, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, outerProduct_apply, basisProj, reference, ← Complex.ofReal_mul]

example : IsPovmEffects (pureReferenceEffects reference) :=
  isPovmEffects_pureReferenceEffects reference_normalized

example : RootFidelity (basisProj 2 0) (outerProduct reference) ^ 2 = 9 / 25 :=
  (pure_reference_outcome_eq_rootFidelity_sq reference_normalized
    (isDensityOperator_basisProj 0)).symm.trans reference_pass_probability

example :
    randomizedAcceptProb (pureReferenceCertifier reference 2)
      (basisProj 2 0) (outerProduct reference) = 81 / 625 := by
  rw [pure_reference_certifier_acceptance reference_normalized (isDensityOperator_basisProj 0),
    ← pure_reference_outcome_eq_rootFidelity_sq reference_normalized
      (isDensityOperator_basisProj 0), reference_pass_probability]
  norm_num

example :
    ∃ S : RandomizedNonAdaptiveStrategy 2 2,
      IsCorrectNonAdaptiveCertifier S (outerProduct reference) (1 / 4) := by
  obtain ⟨_, _, h⟩ := exists_pure_reference_certifier
  obtain ⟨S, hS, _⟩ := h 2 reference reference_normalized (1 / 4) (by norm_num) (by norm_num)
  exact ⟨S, hS⟩

/-- The first computational basis vector, used as a reference for the copy lower bound. -/
private def basisReference : QState (Fin 2) := fun i => if i = 0 then 1 else 0

/-- The basis-vector reference is normalized. -/
private theorem basisReference_normalized : Normalized basisReference := by
  norm_num [Normalized, basisReference, Fin.sum_univ_two]

/-- The pure density operator of the basis vector is the first basis projection. -/
private theorem basisReference_projector : outerProduct basisReference = basisProj 2 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [outerProduct_apply, basisReference, basisProj, Matrix.diagonal_apply]

/-- Ten copies measured in the reference basis, viewed as a history-independent adaptive
strategy. -/
private noncomputable def basisSchedule : AdaptiveStrategy 2 2 :=
  let component := (pureReferenceCertifier basisReference 10).component ⟨0, Nat.zero_lt_one⟩
  { steps := component.steps
    stream := fun t _ => component.stream t
    povm := fun t _ => component.povm t
    decide := component.decide }

/-- This ten-copy strategy is correct for a root-fidelity gap of one quarter. -/
private theorem basisSchedule_correct :
    IsCorrectAdaptiveCertifier basisSchedule (basisProj 2 0) (1 / 4) := by
  have hprob {ρ : Operator 2} (hρ : IsDensityOperator ρ) :
      adaptiveAcceptProb basisSchedule ρ (basisProj 2 0) =
        (RootFidelity ρ (basisProj 2 0) ^ 2) ^ 10 := by
    rw [← basisReference_projector]
    rw [← pure_reference_certifier_acceptance basisReference_normalized hρ 10]
    simp only [adaptiveAcceptProb, randomizedAcceptProb,
      pureReferenceCertifier, nonAdaptiveAcceptProb, basisSchedule, one_mul]
    let weight (h : OutcomeRecord 2 10) : ℝ :=
      (if decide (h = (fun _ => 0)) then 1 else 0) *
        ∏ t : Fin 10, outcomeProb (pureReferenceEffects basisReference) ρ (h t)
    change (∑ h, weight h) = ∑ _ : Fin 1, ∑ h, weight h
    rw [Fin.sum_univ_one]
  refine ⟨fun _ _ => isPovmEffects_pureReferenceEffects basisReference_normalized,
    fun _ _ => rfl, ?_, ?_⟩
  · rw [hprob (isDensityOperator_basisProj 0), rootFidelity_self (isDensityOperator_basisProj 0)]
    norm_num [SuccessFloor]
  · intro ρ hρ hf
    have hnonneg := rootFidelity_nonneg ρ (basisProj 2 0)
    have hgap : RootFidelity ρ (basisProj 2 0) ≤ 3 / 4 := by
      change RootFidelity ρ (basisProj 2 0) ≤ 1 - 1 / 4 at hf
      linarith
    rw [hprob hρ]
    calc
      _ ≤ (((3 / 4 : ℝ) ^ 2) ^ 10) := by gcongr
      _ ≤ 1 - SuccessFloor := by norm_num [SuccessFloor]

example : (49 / (100 * (1 / 4)) : ℝ) ≤ basisSchedule.steps :=
  adaptive_certifier_basis_reference_copy_lower_bound (i := (0 : Fin 2)) (j := 1)
    (by decide) (by norm_num) (by norm_num) basisSchedule basisSchedule_correct

#print axioms isPovmEffects_pureReferenceEffects
#print axioms pure_reference_outcome_eq_rootFidelity_sq
#print axioms pure_reference_certifier_acceptance
#print axioms exists_pure_reference_certifier
#print axioms adaptive_certifier_basis_reference_copy_lower_bound
