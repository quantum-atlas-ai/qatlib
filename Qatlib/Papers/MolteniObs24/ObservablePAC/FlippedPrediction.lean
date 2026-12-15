/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
import Mathlib.Tactic

/-!
# Predicting a linear combination of observables from fixed-state labels

[MolteniObs24], Section IV.C, takes a fixed state and varies the real
coefficients of known observables. A noiseless training set identifies every
query in its linear span. On a deficient design different physical qubit
states can agree on the training labels and disagree on a new query.
-/

@[expose] public section

namespace Qatlib.Papers.MolteniObs24

open Matrix Qatlib.Concepts.ChannelTheory.Stinespring
open scoped Matrix

/-- The linear map of coefficient vectors given by the fixed state's trace
against each feature observable. -/
noncomputable def fixedStateResponse {ι : Type*} [Fintype ι] {k : ℕ}
    (ρ : Matrix ι ι ℂ) (features : Fin k → Matrix ι ι ℂ) : (Fin k → ℝ) →ₗ[ℝ] ℂ where
  toFun a := ∑ i, (a i : ℂ) * (ρ * features i).trace
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Complex.real_smul, Finset.mul_sum, mul_assoc]

/-- The predictor value is the trace of the fixed state times the requested
linear-combination observable, including for nonorthogonal features. -/
theorem response_eq_trace {ι : Type*} [Fintype ι] {k : ℕ}
    (ρ : Matrix ι ι ℂ) (features : Fin k → Matrix ι ι ℂ) (a : Fin k → ℝ) :
    fixedStateResponse ρ features a = (ρ * ∑ i, (a i : ℂ) • features i).trace := by
  simp [fixedStateResponse, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]

/-- Any two models agreeing on the measured labels agree at every linear
combination of the training settings. -/
theorem prediction_on_span {ι : Type*} [Fintype ι] {k : ℕ}
    (ρ σ : Matrix ι ι ℂ) (features : Fin k → Matrix ι ι ℂ) (train : Set (Fin k → ℝ))
    (he : ∀ a ∈ train, (ρ * ∑ i, (a i : ℂ) • features i).trace =
      (σ * ∑ i, (a i : ℂ) • features i).trace) (b : Fin k → ℝ)
    (hb : b ∈ Submodule.span ℝ train) :
    (ρ * ∑ i, (b i : ℂ) • features i).trace = (σ * ∑ i, (b i : ℂ) • features i).trace := by
  have same : Set.EqOn (fixedStateResponse ρ features) (fixedStateResponse σ features) train := by
    intro a ha
    simpa only [response_eq_trace] using he a ha
  simpa only [response_eq_trace] using LinearMap.eqOn_span same hb

/-- The two computational-basis pure states have the same training label for
X and opposite new labels for Z. One measured coefficient direction cannot
in general identify the expectation in an independent direction. -/
theorem x_labels_do_not_identify_z :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
    let σ : Matrix (Fin 2) (Fin 2) ℂ := !![0,0;0,1]
    (ρ * pauliX).trace = (σ * pauliX).trace ∧
      (ρ * pauliZ).trace = 1 ∧ (σ * pauliZ).trace = -1 := by
  norm_num [pauliX, pauliZ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

end Qatlib.Papers.MolteniObs24
