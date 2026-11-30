/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSDPSolvers17.MainResults.MasterTranscript
import Qatlib.Papers.QSDPSolvers17.MainResults.SwapConcentration
import Qatlib.Papers.QSDPSolvers17.MainResults.LowerBound
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Public consumer tests for SDP stopping and trace readout

The examples exercise a two-dimensional SDP with nonzero constraints and an independent
SWAP experiment with distinct normalized components and two nonzero trace weights.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open ProbabilityTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QSDPSolvers17.MainResults.Model
open Qatlib.Papers.QSDPSolvers17.MainResults.LowerBound
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Papers.StateHSP24.MainResults
open Qatlib.Papers.QSDPSolvers17.MainResults.MasterTranscript
open Qatlib.Papers.QSDPSolvers17.MainResults.SwapConcentration
open scoped ComplexOrder MatrixOrder Classical

noncomputable section

/-- A nonzero constraint family whose trace bounds are met by every density operator. -/
private def instanceWithIdentity : SdpInstance 2 2 :=
  ⟨fun _ => 1, fun i => if i = 0 then 1 else 2⟩

/-- Identity constraints lie in the required spectral interval. -/
private theorem instance_spectrum (i : Fin 2) :
    (-1 : Operator 2) ≤ instanceWithIdentity.A i ∧ instanceWithIdentity.A i ≤ 1 := by
  change (-1 : Operator 2) ≤ 1 ∧ (1 : Operator 2) ≤ 1
  exact ⟨(neg_nonpos.mpr (Matrix.PosSemidef.one.nonneg : (0 : Operator 2) ≤ 1)).trans
    Matrix.PosSemidef.one.nonneg, le_rfl⟩

/-- A horizon of 64 suffices for dimension two at tolerance one half. -/
private theorem horizon : 16 * Real.log (2 : ℕ) / (1 / 2 : ℝ) ^ 2 ≤ (64 : ℕ) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h ⊢
  linarith

/-- A stop at the first Gibbs iterate is a valid oracle reply on the identity constraints. -/
private theorem stop_valid (t : ℕ) :
    ValidReply instanceWithIdentity (1 / 2) 0 (fun _ => none) t := by
  have hd := (Qatlib.Concepts.MatrixWeights.WeightsCore.matrix_mw_actual_gibbs_iterates_density
    2 (fun _ => instanceWithIdentity.gain 0) (-(1 / 2 / 4)) t (by decide)
    (fun _ => (gain_posSemidef instanceWithIdentity (instance_spectrum 0).2).isHermitian)).2
  change ∀ j, (Matrix.trace (instanceWithIdentity.A j *
    stateAt instanceWithIdentity (1 / 2) 0 (fun _ => none) t)).re ≤ _
  intro j
  change IsDensityOperator (stateAt instanceWithIdentity (1 / 2) 0 (fun _ => none) t) at hd
  change (Matrix.trace ((1 : Operator 2) * _)).re ≤ (if j = 0 then 1 else 2) + 1 / 2
  rw [one_mul, hd.2, Complex.one_re]
  split <;> norm_num

example : CorrectOutcome instanceWithIdentity (1 / 2) 0 (fun _ => none) 64 :=
  correct_outcome_of_valid_replies _ _ _ _ (by decide) (by norm_num) le_rfl horizon
    instance_spectrum (fun t _ => stop_valid t)

/-- A bad seed returns a spurious violation in the first round. -/
private def noisyReply (badSeed : Bool) (t : ℕ) : Option (Fin 2) :=
  if badSeed && (t == 0) then some 0 else none

/-- Both seeds have positive mass, with the spurious reply occurring with probability
`1/4096`. -/
private def seedLaw : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 4096, by constructor <;> norm_num⟩

example :
    (0.96 : ℝ) ≤ seedLaw.real
      {ω : Bool | CorrectOutcome instanceWithIdentity (1 / 2) 0 (noisyReply ω) 64} := by
  let : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance
  apply master_success_probability _ _ _ _ _ (by decide) (by norm_num) le_rfl horizon
    instance_spectrum
  · exact fun _ => (Set.toFinite _).measurableSet
  · intro t
    have hsubset : FirstError instanceWithIdentity (1 / 2) 0 noisyReply t ⊆ {true} := by
      intro ω h
      cases ω with
      | false =>
        have heq : noisyReply false = fun _ => none := by
          funext s
          simp [noisyReply]
        exact (h.2 (heq.symm ▸ stop_valid t)).elim
      | true => simp
    calc
      _ ≤ seedLaw.real {true} :=
        measureReal_mono hsubset (measure_ne_top _ _)
      _ ≤ _ := by
        rw [seedLaw, bernoulliMeasure_real_apply _ (MeasurableSet.singleton true)]
        norm_num

/-- A computational-basis projector on the two-dimensional register. -/
private def basisProjector (i : Fin 2) : Operator 2 :=
  Matrix.diagonal (fun j => if j = i then 1 else 0)

/-- Each computational-basis projector is a normalized positive component. -/
private theorem basis_projector_density (i : Fin 2) : IsDensityOperator (basisProjector i) := by
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr (fun j => ?_), ?_⟩
  · split <;> simp
  · simp [basisProjector, Matrix.trace_diagonal]

example :
    (Matrix.trace (swapProjectorGen (Fin 2) *
      TensorGate (basisProjector 0) (maximallyMixed 2))).re = 3 / 4 := by
  rw [swap_probability_eq_born _ _ (maximallyMixed_density (by decide))
    (basis_projector_density 0), swapProbability, trace_mul_maximallyMixed,
    (basis_projector_density 0).2]
  norm_num

example :
    swapProbability (maximallyMixed 2) (basisProjector 1) ∈ Set.Icc 0 1 :=
  swap_probability_mem_Icc _ _ (maximallyMixed_density (by decide)) (basis_projector_density 1)

example :
    eventMass (readoutLaw 16 (maximallyMixed 2) (basisProjector 0) (basisProjector 1)
        (maximallyMixed_density (by decide)) (basis_projector_density 0) (basis_projector_density 1))
      (fun ω => (1 / 16 : ℝ) ≤ |estimate 1 (1 / 2) ω -
        (Matrix.trace (signedConstraint (basisProjector 0) (basisProjector 1) 1 (1 / 2) *
          maximallyMixed 2)).re|) ≤ 2 * Real.exp (-1 / 128) := by
  have h := trace_estimate_tail (q := 16) (B := 2) (ε := 1 / 8) (u := 1) (v := 1 / 2)
    (by decide) _ _ _ (maximallyMixed_density (by decide))
    (basis_projector_density 0) (basis_projector_density 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 2 <;> norm_num

example :
    eventMass (readoutLaw 128 (maximallyMixed 2) (basisProjector 0) (basisProjector 1)
        (maximallyMixed_density (by decide)) (basis_projector_density 0) (basis_projector_density 1))
      (fun ω => estimate 1 (1 / 2) ω ≤ -1 / 2) ≤ 1 / 2 := by
  let A := signedConstraint (basisProjector 0) (basisProjector 1) 1 (1 / 2)
  have htrue : (Matrix.trace (A * maximallyMixed 2)).re = 1 / 4 := by
    rw [trace_mul_maximallyMixed]
    norm_num [A, signedConstraint, Matrix.trace_sub, Matrix.trace_smul,
      (basis_projector_density 0).2, (basis_projector_density 1).2, Complex.real_smul]
  have hbudget : 8 * (2 : ℝ) ^ 2 * Real.log (2 / (1 / 2)) / 1 ^ 2 ≤ (128 : ℕ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    norm_num at h ⊢
    linarith
  have h := trace_test_error (q := 128) (a := -1) (u := 1) (v := 1 / 2)
    (by decide) _ _ _ (maximallyMixed_density (by decide))
    (basis_projector_density 0) (basis_projector_density 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbudget
  change eventMass _ (fun ω => (-1 + 1 < (Matrix.trace (A * maximallyMixed 2)).re ∧ _) ∨
      ((Matrix.trace (A * maximallyMixed 2)).re ≤ -1 ∧ _)) ≤ _ at h
  have hpos : (-1 : ℝ) + 1 < 1 / 4 := by norm_num
  have hneg : ¬ (1 / 4 : ℝ) ≤ -1 := by norm_num
  have hcut : (-1 : ℝ) + 1 / 2 = -1 / 2 := by norm_num
  simpa only [htrue, hpos, hneg, hcut, true_and, false_and, or_false] using h

#print axioms correct_outcome_of_valid_replies
#print axioms master_success_probability
#print axioms swap_probability_eq_born
#print axioms swap_probability_mem_Icc
#print axioms trace_estimate_tail
#print axioms trace_test_error
