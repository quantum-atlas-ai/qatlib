/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QFinanceMC18.GbmModel.DiscountedMartingale

set_option warningAsError true

namespace QatlibTests

open MeasureTheory ProbabilityTheory Qatlib.Papers.QFinanceMC18
open scoped NNReal

example {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (S₀ : ℝ) (t : ℝ≥0) (ω : Ω) :
    discountedStockPath B S₀ 0 t ω = S₀ := by
  simp [discountedStockPath]

example {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hMeas : ∀ t, StronglyMeasurable (B t)) :
    Martingale (discountedStockPath B 1 1) (Filtration.natural B hMeas) μ :=
  discounted_stock_path_martingale hB hMeas 1 1

end QatlibTests
