/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.DualThree.Middle1

@[expose] public section

/-!
# Total dual measure for the middle intermediate polynomial on 57 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

/-- Combined packet for the middle stage. -/
def threeMiddle : ℕ := threeMiddle1

/-- A positive measure with the certified total mass gives all the
stated shifted moments, with each block checked independently. -/
theorem three_middle_checked :
    Encoded 1361129467683753853853498429727072845824 1000000000000000000000 57 5875806790319532 threeMiddle :=
  three_middle_1_checked

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
