/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Interval
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Exponential
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Cases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Global first-layer value at arity three

The exact coefficient is characterized by a stationary root in the
displayed interval. Its rational enclosure determines the reported
four-place value in reference 19.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

instance : NeZero three.k := ⟨by decide⟩

/-- Bracket for the squared slope. Both endpoint signs are checked by
finite rational arithmetic with an analytic exponential remainder. -/
theorem three_bracket : three.Bracket 0.14148448 0.14148449 := by
  constructor
  · norm_num
  · norm_num
  · norm_num [three]
  · norm_num [three,q,A,T,u,elasticity,sensitivity]
  · norm_num [three,q,A,T,u,elasticity,sensitivity]
  · apply sign_left <;>
      norm_num [three,q,A,T,u,elasticity,sensitivity,series,slack,Finset.sum_range_succ,Nat.factorial]
  · apply sign_right <;>
      norm_num [three,q,A,T,u,elasticity,sensitivity,series,slack,Finset.sum_range_succ,Nat.factorial]

/-- The physical angular objective attains the certified global
maximum in the stated enclosure. -/
theorem three_global : three.Verified 0.14148448 0.14148449 0.27063818 0.27063820 := by
  refine verify three_valid three_bracket ?_ ?_ ?_ ?_ <;>
    norm_num [floorPeak,ceilPeak,Y,X,three,q,A,T,u,elasticity,sensitivity]

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
