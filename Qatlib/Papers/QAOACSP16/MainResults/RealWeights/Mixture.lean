/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Scale
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Averaging a finite measurement law over general random inputs

Only the output alphabet needs to be finite. The parent measure
may be any probability measure. Input probabilities are used for
analysis, never by the rounding circuit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Mixture

open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {Ω X : Type} [MeasurableSpace Ω] [Fintype X]

/-- Every output mass of a finite law is bounded by one. -/
theorem prob_le (L : FinDist X) (j : X) : L.prob j ≤ 1 :=
  (Finset.single_le_sum (f := L.prob) (fun t _ => L.nonneg t)
    (Finset.mem_univ j)).trans_eq L.sum_one

/-- The coordinate masses are measurable functions of the input. -/
def regular (p : Ω → FinDist X) := ∀ j, Measurable (fun w => (p w).prob j)

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Ω → FinDist X) (hp : regular p)
include hp

/-- Integrability follows from the probability bounds. -/
theorem integrable (j : X) : Integrable (fun w => (p w).prob j) μ := by
  apply Integrable.of_bound (hp j).aestronglyMeasurable 1
  exact ae_of_all μ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg ((p w).nonneg _)]
    exact prob_le _ _

/-- The unconditional finite law of the rounded coefficient. -/
def mixed : FinDist X where
  prob j := ∫ w, (p w).prob j ∂μ
  nonneg j := integral_nonneg (fun w => (p w).nonneg j)
  sum_one := by
    rw [← integral_finsetSum Finset.univ (f := fun j w => (p w).prob j)
      (fun j _ => integrable μ p hp j)]
    simp only [FinDist.sum_one]
    simp

/-- Every finite-output score is integrable with respect to the original law. -/
theorem expectation_integrable (f : X → ℝ) :
    Integrable (fun w => (p w).expect f) μ := by
  unfold FinDist.expect
  exact integrable_finsetSum _ fun i _ => (integrable μ p hp i).mul_const _

/-- Integrating the conditional score recovers its unconditional value. -/
theorem expectation (f : X → ℝ) :
    (mixed μ p hp).expect f = ∫ w, (p w).expect f ∂μ := by
  simp only [FinDist.expect,mixed]
  rw [integral_finsetSum Finset.univ (f := fun i w => (p w).prob i * f i)
    (fun i _ => (integrable μ p hp i).mul_const _)]
  simp only [integral_mul_const]

omit hp in
/-- All finite output masses for rounding an interval weight are continuous. -/
theorem continuous_grid {B : ℝ} {N : ℕ} (hB : 0 < B) (hN : 0 < N) (j : Fin (N+1)) :
    Continuous (fun w => (Grid.law hB hN w).prob j) := by
  simp only [Grid.law,Grid.kernel,Grid.tent,Grid.index]
  fun_prop

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Mixture
