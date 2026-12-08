/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ShadowTomoAar18.ClassicalMean

/-!
# A common sample for Boolean shadow-tomography queries

A measurable set represents a Boolean query, and its indicator is evaluated
on each draw. The consumer checks the explicit logarithmic sample condition.
-/

@[expose] public section

namespace QatlibTests.ShadowTomoAar18Consumer

open MeasureTheory ProbabilityTheory
open Qatlib.Papers.ShadowTomoAar18.ClassicalMean

/-- The empirical estimates of all Boolean queries miss their claimed
precision with probability at most delta under the logarithmic budget. -/
theorem use_boolean_queries {Ω A I : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Fintype I] [Nonempty I] {n : ℕ} (hn : 0 < n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (draw : Fin n → Ω → A) (hdraw : iIndepFun draw μ)
    (law : Measure A) (hlaw : ∀ j, Measure.map (draw j) μ = law)
    (hm : ∀ j, AEMeasurable (draw j) μ) (query : I → Set A)
    (hquery : ∀ i, MeasurableSet (query i)) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hbudget : Real.log (2 * (Fintype.card I : ℝ) / δ) ≤ 2 * n * ε ^ 2) :
    let score (i : I) := (query i).indicator (fun _ => (1 : ℝ))
    μ.real {ω | ∃ i, ε ≤ |sampleMean draw (score i) ω - ∫ a, score i a ∂law|} ≤ δ := by
  dsimp only
  have hb (i : I) (a : A) : (query i).indicator (fun _ => (1 : ℝ)) a ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : a ∈ query i
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  exact (shared_draw_failure hn μ draw hdraw law hlaw hm
    (fun i => (query i).indicator (fun _ => (1 : ℝ)))
    (fun i => measurable_const.indicator (hquery i)) hb ε hε).trans
    (log_budget_bounds_tail (I := I) n ε δ hδ hbudget)

end QatlibTests.ShadowTomoAar18Consumer
