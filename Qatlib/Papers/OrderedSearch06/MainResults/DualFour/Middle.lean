/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Middle1
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Middle2
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Middle3
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Middle4
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Middle5

@[expose] public section

/-!
# Total dual measure for the middle intermediate polynomial on 606 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

/-- Combined packet for the middle stage. -/
def fourMiddle : ℕ := fourMiddle1 + fourMiddle2 + fourMiddle3 + fourMiddle4 + fourMiddle5

/-- A positive measure with the certified total mass gives all the
stated shifted moments, with each block checked independently. -/
theorem four_middle_checked :
    Encoded 1361129467683753853853498429727072845824 1000000000000000000000 606 2648943902302654 fourMiddle :=
  ((((four_middle_1_checked).add four_middle_2_checked).add four_middle_3_checked).add four_middle_4_checked).add four_middle_5_checked

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
