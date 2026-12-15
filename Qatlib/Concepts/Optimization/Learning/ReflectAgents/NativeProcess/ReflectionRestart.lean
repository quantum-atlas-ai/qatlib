/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.Instruments.InstrumentCore.ProjectiveMeasurementLaws
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Tactic.Module

/-!
# Nonuniform reflection trials with measurement and restart

Each trial starts from the square roots of a finite distribution and applies
its marking and source reflections before observing the good projector.
Failure discards the trial state. A fresh trial has the same Born mass and
charges preparation, marking, reflection, and measurement again.
-/

@[expose] public section

namespace Qatlib.Concepts.ReflectAgents.NativeProcess

open Matrix
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Encode a finite starting distribution as nonnegative amplitudes. -/
noncomputable def distributionState (weight : I → ℝ) : QState I :=
  fun i => (Real.sqrt (weight i) : ℂ)

omit [Fintype I] [DecidableEq I] in
/-- Its Born probability at each coordinate is exactly the supplied weight. -/
theorem distribution_state_born (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) (i : I) :
    BornProb (distributionState weight) i = weight i := by
  simp [BornProb, distributionState, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw i)]

omit [DecidableEq I] in
/-- A unit-mass finite distribution gives a normalized preparation. -/
theorem distribution_state_normalized (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (htotal : ∑ i, weight i = 1) : Normalized (distributionState weight) := by
  change ∑ i, BornProb (distributionState weight) i = 1
  simp_rw [distribution_state_born weight hw]
  exact htotal

/-- Apply a marked-set phase flip followed by reflection about the prepared vector. -/
noncomputable def trialWord (S : Finset I) (ψ : QState I) : Matrix I I ℂ :=
  ReflectionAbout (outerProduct ψ) * (-ReflectionAbout (Projector S))

/-- A trial's two selective reflections give a unitary word. -/
theorem trial_word_unitary (S : Finset I) {ψ : QState I} (hs : Normalized ψ) :
    trialWord S ψ ∈ Matrix.unitaryGroup I ℂ := by
  have hmark := reflectionAbout_unitary (projector_isOrthogonalProjector S)
  have hsign : -ReflectionAbout (Projector S) ∈ Matrix.unitaryGroup I ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    have h := Matrix.mem_unitaryGroup_iff.mp hmark
    simpa using h
  exact mul_mem (reflectionAbout_unitary (isOrthogonalProjector_outerProduct hs)) hsign

/-- On the good branch one ideal trial multiplies amplitudes by `3 - 4p`. -/
theorem trial_good_amplitude (S : Finset I) {ψ : QState I} (hs : Normalized ψ) :
    let P := Projector S
    let p := MeasureProb ψ S
    P *ᵥ (trialWord S ψ *ᵥ ψ) = (3 - 4 * (p : ℂ)) • (P *ᵥ ψ) := by
  let P := Projector S
  let g := P *ᵥ ψ
  let p := MeasureProb ψ S
  let y := ψ - (2 : ℂ) • g
  have hP := projector_isOrthogonalProjector S
  have hid : P * P = P := hP.1
  have hstar : Pᴴ = P := hP.2
  have hg : P *ᵥ g = g := by simp [g, Matrix.mulVec_mulVec, hid]
  have hmark : (-ReflectionAbout P) *ᵥ ψ = y := by
    rw [Matrix.neg_mulVec]
    change -ApplyGate (ReflectionAbout P) ψ = _
    rw [applyGate_reflectionAbout]
    change -((2 : ℂ) • g - ψ) = ψ - (2 : ℂ) • g
    abel
  have hinner : Inner ψ g = (p : ℂ) := by
    calc
      _ = Inner g g := by rw [inner_mulVec_left_rect, hstar, hg]
      _ = _ := by
        rw [inner_self, ← Complex.ofReal_sum]
        congr 1
        change MeasureProb (Collapse ψ S) Finset.univ = MeasureProb ψ S
        simpa using measureProb_collapse ψ S (Finset.univ : Finset I)
  have hy : Inner ψ y = 1 - 2 * (p : ℂ) := by
    have he : Inner ψ y = Inner ψ ψ - 2 * Inner ψ g := by
      simp [y, Qatlib.Foundations.PureStateMath.Inner, dotProduct_sub, dotProduct_smul]
    rw [he, inner_self_eq_one hs, hinner]
  have hsource : ReflectionAbout (outerProduct ψ) *ᵥ y = (2 * Inner ψ y) • ψ - y := by
    simp [ReflectionAbout, Matrix.sub_mulVec, Matrix.smul_mulVec, outerProduct_mulVec, smul_smul]
  change P *ᵥ (trialWord S ψ *ᵥ ψ) = (3 - 4 * (p : ℂ)) • g
  rw [trialWord, ← Matrix.mulVec_mulVec, hmark, hsource, hy]
  simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hg]
  change (2 * (1 - 2 * (p : ℂ))) • g - (g - (2 : ℂ) • g) = _
  module

/-- Measuring the good projector after the trial gives the cubic Grover probability. -/
theorem trial_success_probability (S : Finset I) {ψ : QState I} (hs : Normalized ψ) :
    let p := MeasureProb ψ S
    ProjectiveBranchMass (Projector S) true (trialWord S ψ *ᵥ ψ) = p * (3 - 4 * p) ^ 2 := by
  let p := MeasureProb ψ S
  change MeasureProb (Projector S *ᵥ (trialWord S ψ *ᵥ ψ)) Finset.univ = p * (3 - 4 * p) ^ 2
  rw [trial_good_amplitude S hs, measureProb_smul]
  have hm : MeasureProb (Projector S *ᵥ ψ) Finset.univ = p := by
    change MeasureProb (Collapse ψ S) Finset.univ = MeasureProb ψ S
    simpa using measureProb_collapse ψ S (Finset.univ : Finset I)
  rw [hm]
  have hn : ‖3 - 4 * (p : ℂ)‖ ^ 2 = (3 - 4 * p) ^ 2 := by
    rw [show (3 - 4 * (p : ℂ)) = ((3 - 4 * p : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hn, mul_comm]

/-- The measured success mass of the unitary trial is a probability. -/
theorem trial_success_bounds (S : Finset I) {ψ : QState I} (hs : Normalized ψ) :
    let p := ProjectiveBranchMass (Projector S) true (trialWord S ψ *ᵥ ψ)
    0 ≤ p ∧ p ≤ 1 := by
  let output := trialWord S ψ *ᵥ ψ
  have hnorm : Normalized output := normalized_applyGate (trial_word_unitary S hs) hs
  have hmass := (projectiveBranchMass_add (projector_isOrthogonalProjector S) output).trans
    (measureProb_univ hnorm)
  change 0 ≤ ProjectiveBranchMass (Projector S) true output ∧
    ProjectiveBranchMass (Projector S) true output ≤ 1
  exact ⟨projectiveBranchMass_nonneg _ _ _, by
    linarith [projectiveBranchMass_nonneg (Projector S) false output]⟩

/-- With fresh preparation, the mass still retrying after `t` attempts. -/
def retrySurvival (p : ℝ) (t : ℕ) : ℝ := (1 - p) ^ t

/-- Cumulative probability of seeing a successful measurement by the cap. -/
def retrySuccess (p : ℝ) (t : ℕ) : ℝ := 1 - retrySurvival p t

/-- Preparation, phase marking, reflection, and measurement are each charged per trial. -/
structure TrialPrice where
  preparation : ℝ
  marking : ℝ
  reflection : ℝ
  measurement : ℝ

/-- The charged total cost of one full reflection trial. -/
def TrialPrice.total (price : TrialPrice) : ℝ :=
  price.preparation + price.marking + price.reflection + price.measurement

/-- The expected cumulative price counts each scheduled attempt on the mass still retrying. -/
def retryExpectedPrice (price : TrialPrice) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, retrySurvival p k * price.total

/-- Extending the cap adds success and work only on the mass still retrying. -/
theorem retry_step (price : TrialPrice) (p : ℝ) (t : ℕ) :
    retrySuccess p (t + 1) = retrySuccess p t + retrySurvival p t * p ∧
    retryExpectedPrice price p (t + 1) =
      retryExpectedPrice price p t + retrySurvival p t * price.total := by
  constructor
  · simp only [retrySuccess, retrySurvival, pow_succ]
    ring
  · exact Finset.sum_range_succ _ _

/-- Capped expected work times the trial success probability equals the one-attempt
price times the cumulative success probability, including the zero-success endpoint. -/
theorem retry_expected_price_identity (price : TrialPrice) (p : ℝ) (t : ℕ) :
    p * retryExpectedPrice price p t = price.total * retrySuccess p t := by
  induction t with
  | zero => simp [retryExpectedPrice, retrySuccess, retrySurvival]
  | succ t ih =>
    rw [(retry_step price p t).1, (retry_step price p t).2, mul_add, mul_add, ih]
    ring

/-- A normalized nonuniform preparation supplies the actual Born probability to the retry
ledger for every finite cap. -/
theorem distribution_retry_certificate (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (htotal : ∑ i, weight i = 1) (S : Finset I) (price : TrialPrice) (t : ℕ) :
    let ψ := distributionState weight
    let p := ProjectiveBranchMass (Projector S) true (trialWord S ψ *ᵥ ψ)
    let initialMass := ∑ i ∈ S, weight i
    p = initialMass * (3 - 4 * initialMass) ^ 2 ∧
      p * retryExpectedPrice price p t = price.total * retrySuccess p t := by
  dsimp only
  refine ⟨?_, retry_expected_price_identity _ _ _⟩
  rw [trial_success_probability S (distribution_state_normalized weight hw htotal)]
  simp only [MeasureProb, distribution_state_born weight hw]

end Qatlib.Concepts.ReflectAgents.NativeProcess
