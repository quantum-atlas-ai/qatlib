/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.QGeomMethods10.HullOutput.Pruning
import Qatlib.Papers.QGeomMethods10.SearchCost.Enumeration

open Qatlib.Papers.QGeomMethods10

example : Nat.card {f : Fin 2 → Fin 2 // Function.Surjective f} = 2 := by
  rw [complete_sampling_histories]
  decide

example (points : Set (ℝ × ℝ)) (v : ℝ × ℝ) (hv : v ∈ points) :
    convexHull ℝ ({v} ∪ (points \ convexHull ℝ {v})) = convexHull ℝ points :=
  pruning_preserves_hull points {v} (Set.singleton_subset_iff.mpr hv)
