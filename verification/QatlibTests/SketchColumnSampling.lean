/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LowRankMatrix19.SketchAnalysis.ColumnSampling

set_option warningAsError true

namespace QatlibTests

open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.LowRankMatrix19
open scoped ENNReal

example (q : Unit → FinDist Bool) (rows : Fin 3 → Unit) (fuel : ℕ) :
    CostedLaw.event (sampleSketchColumn q rows fuel) (fun z => z.1.1 = none) ≤
      (1 / 2 : ℝ≥0∞) ^ fuel :=
  (sample_sketch_column_budget q rows fuel (by decide)).1

example (q : Unit → FinDist Bool) (rows : Fin 3 → Unit) :
    CostedLaw.event (sampleSketchColumn q rows 0) (fun z => z.1.1 = none) = 1 := by
  rw [sample_sketch_column_exhaustion q rows 0 (by decide), pow_zero]

example (q : Unit → FinDist Bool) (rows : Fin 3 → Unit) (fuel : ℕ)
    (z : (Option Bool × ℕ) × ℕ) (hz : z ∈ (sampleSketchColumn q rows fuel).support)
    (h : z.1.1 = some true) : z.1.2 = 1 := by
  simpa [h] using (sample_sketch_column_resources q rows fuel (by decide) z hz).1

end QatlibTests
