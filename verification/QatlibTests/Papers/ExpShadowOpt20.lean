/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ExpShadowOpt20.CountInversion
public import Qatlib.Papers.ExpShadowOpt20.MedianBoundary
import Mathlib.Tactic

/-!
# Independent consumers of counted inversion and the median boundary
-/

@[expose] public noncomputable section
namespace QatlibTests.ExpShadowOpt20

open Qatlib.Papers.ExpShadowOpt20.CountInversion
open Qatlib.Papers.ExpShadowOpt20.MedianBoundary
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false

/-- Three hits in the first of two settings give frequency three quarters. -/
theorem repeated_setting :
    frequency (![3, 1] : Fin 2 → ℕ) 0 = (3 / 4 : ℂ) := by
  norm_num [frequency, Fin.sum_univ_two]

/-- Consuming the exact linear inverse preserves trace in the positive-total case. -/
theorem normalized_trace (count : Fin 2 → ℕ) (ψ : Fin 2 → Fin 2 → ℂ)
    (total : 0 < ∑ j, count j) (unit : ∀ i, ∑ j, ψ i j * star (ψ i j) = 1) :
    (estimate count ψ).trace = 1 :=
  estimate_trace count ψ total unit

/-- The Appendix B bound falls strictly below the probability under the product tape. -/
theorem finite_violation :
    Real.exp (-(3 : ℝ) * (4 / 5 : ℝ) ^ 2 / (4 * bernoulli.variance score)) <
      ∑ t : Bool × Bool × Bool,
        if (4 / 5 : ℝ) ≤ |median t - bernoulli.expect score| then tapeLaw.prob t else 0 :=
  printed_failure.2

/-- Consume the full finite prediction interface through its public module. -/
theorem use_counted : CountedPredictions := counted_predictions

end QatlibTests.ExpShadowOpt20
