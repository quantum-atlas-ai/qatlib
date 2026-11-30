/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MonteCarloInt20.MainResults.ContinuousTarget

set_option warningAsError true

namespace QatlibTests

open MeasureTheory Qatlib.Papers.MonteCarloInt20

example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (row : Ω → Fin 2) (f : Fin 2 → ℝ)
    (hcell : ∀ j, MeasurableSet {x | row x = j})
    (hmass : ∀ j, μ.real {x | row x = j} = 1 / 2) :
    (∫ x, f (row x) ∂μ) = (1 / 2 : ℝ) * ∑ j, f j := by
  have hmass' : ∀ j, μ.real {x | row x = j} = 1 / (Fintype.card (Fin 2) : ℝ) := by
    simpa using hmass
  simpa using (integral_eq_uniform_row_average μ row f hcell hmass').2

end QatlibTests
