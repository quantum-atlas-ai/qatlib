/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Last1
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Last2
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Last3
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Last4
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Last5

@[expose] public section

/-!
# Total dual measure for the last intermediate polynomial on 606 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

/-- Combined packet for the last stage. -/
def fourLast : ℕ := fourLast1 + fourLast2 + fourLast3 + fourLast4 + fourLast5

/-- A positive measure with the certified total mass gives all the
stated shifted moments, with each block checked independently. -/
theorem four_last_checked :
    Encoded 1361129467683753853853498429727072845824 1000000000000000000000 606 4222579826212051 fourLast :=
  ((((four_last_1_checked).add four_last_2_checked).add four_last_3_checked).add four_last_4_checked).add four_last_5_checked

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
