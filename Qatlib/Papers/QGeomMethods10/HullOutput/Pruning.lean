/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Basic.Real.Basic

/-!
# Keeping the hull after Akl–Toussaint pruning

[QGeomMethods10], Section 4.1, uses a small set of extreme points to discard points
before computing a planar hull. The geometric identity holds for any choice of seeds
among the input points. The distribution of the survivors controls the running time.
-/

public section

namespace Qatlib.Papers.QGeomMethods10

/-- Retaining the seeds and every input outside their convex hull
preserves the convex hull, including when the seeds are collinear. -/
theorem pruning_preserves_hull (points seeds : Set (ℝ × ℝ)) (h : seeds ⊆ points) :
    convexHull ℝ (seeds ∪ (points \ convexHull ℝ seeds)) = convexHull ℝ points := by
  apply Set.Subset.antisymm
  · exact convexHull_mono (Set.union_subset h Set.sdiff_subset)
  · apply convexHull_min _ (convex_convexHull _ _)
    intro p hp
    by_cases inside : p ∈ convexHull ℝ seeds
    · exact convexHull_mono Set.subset_union_left inside
    · exact subset_convexHull _ _ (Or.inr ⟨hp, inside⟩)

end Qatlib.Papers.QGeomMethods10
