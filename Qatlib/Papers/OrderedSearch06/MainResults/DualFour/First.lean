/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.First1
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.First2
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.First3
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.First4

@[expose] public section

/-!
# Total dual measure for the first intermediate polynomial on 606 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

/-- Combined packet for the first stage. -/
def fourFirst : ℕ := fourFirst1 + fourFirst2 + fourFirst3 + fourFirst4

/-- A positive measure with the certified total mass gives all the
stated shifted moments, with each block checked independently. -/
theorem four_first_checked :
    Encoded 1361129467683753853853498429727072845824 1000000000000000000000 606 3128476271485291 fourFirst :=
  (((four_first_1_checked).add four_first_2_checked).add four_first_3_checked).add four_first_4_checked

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
