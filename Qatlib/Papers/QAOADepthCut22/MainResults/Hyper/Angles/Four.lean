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
# Global first-layer value at arity four

The exact coefficient is characterized by a stationary root in the
displayed interval. Its rational enclosure determines the reported
four-place value in reference 19.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

instance : NeZero four.k := ⟨by decide⟩

/-- Bracket for the squared slope. Both endpoint signs are checked by
finite rational arithmetic with an analytic exponential remainder. -/
theorem four_bracket : four.Bracket 0.07843230 0.07843231 := by
  constructor
  · norm_num
  · norm_num
  · norm_num [four]
  · norm_num [four,q,A,T,u,elasticity,sensitivity]
  · norm_num [four,q,A,T,u,elasticity,sensitivity]
  · apply sign_left <;>
      norm_num [four,q,A,T,u,elasticity,sensitivity,series,slack,Finset.sum_range_succ,Nat.factorial]
  · apply sign_right <;>
      norm_num [four,q,A,T,u,elasticity,sensitivity,series,slack,Finset.sum_range_succ,Nat.factorial]

/-- The physical angular objective attains the certified global
maximum in the stated enclosure. -/
theorem four_global : four.Verified 0.07843230 0.07843231 0.25168906 0.25168910 := by
  refine verify four_valid four_bracket ?_ ?_ ?_ ?_ <;>
    norm_num [floorPeak,ceilPeak,Y,X,four,q,A,T,u,elasticity,sensitivity]

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
