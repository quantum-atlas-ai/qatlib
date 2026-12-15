/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# One-query padding of the distribution-testing estimate

An independent register can receive one paid distribution-oracle invocation while leaving
the distribution of the estimator readout unchanged. The construction fills any query deficit for the exact-call convention in Theorem 5 of [the fixed source](https://arxiv.org/pdf/0907.3920v1).
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.DistTesting09.AmpEstimation

/-- Executing one real oracle query on an independent normalized register contributes one
to the paid count and preserves every event in the original readout register. -/
theorem scratch_query_preserves_readout {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (U : Matrix J J ℂ)
    (hU : U ∈ Matrix.unitaryGroup J ℂ)
    (ψ : QState I) (φ : QState J) (hφ : Normalized φ) (event : Finset I) :
    let word : Circuit (I × J) := [.query]
    QueryCount word = 1 ∧
      MeasureProb (Run (TensorGate (1 : Matrix I I ℂ) U) word (TensorState ψ φ))
        (event ×ˢ Finset.univ) =
      MeasureProb ψ event := by
  refine ⟨rfl, ?_⟩
  simpa only [run_query, run_nil, applyGate_tensorGate, applyGate_one] using
    (measureProb_tensorState_left (normalized_applyGate hU hφ) ψ event)

/-- A prescribed deficit can be filled by paid scratch queries while preserving all events
in the previously computed output register. -/
theorem scratch_deficit_preserves_readout {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (U : Matrix J J ℂ)
    (hU : U ∈ Matrix.unitaryGroup J ℂ) (ψ : QState I) (φ : QState J)
    (hφ : Normalized φ) (event : Finset I) (deficit : ℕ) :
    let word : Circuit (I × J) := List.replicate deficit .query
    QueryCount word = deficit ∧
      MeasureProb (Run (TensorGate (1 : Matrix I I ℂ) U) word (TensorState ψ φ))
        (event ×ˢ Finset.univ) = MeasureProb ψ event := by
  induction deficit generalizing φ with
  | zero =>
    exact ⟨rfl, measureProb_tensorState_left hφ ψ event⟩
  | succ n ih =>
    have run := ih (ApplyGate U φ) (normalized_applyGate hU hφ)
    constructor
    · rw [List.replicate_succ, queryCount_query, run.1]
    · rw [List.replicate_succ, run_query, applyGate_tensorGate, applyGate_one]
      exact run.2

end Qatlib.Papers.DistTesting09.AmpEstimation
