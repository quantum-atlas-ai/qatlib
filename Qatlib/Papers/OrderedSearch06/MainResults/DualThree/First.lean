/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.DualThree.First1

@[expose] public section

/-!
# Total dual measure for the first intermediate polynomial on 57 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

/-- Combined packet for the first stage. -/
def threeFirst : ℕ := threeFirst1

/-- A positive measure with the certified total mass gives all the
stated shifted moments, with each block checked independently. -/
theorem three_first_checked :
    Encoded 1361129467683753853853498429727072845824 1000000000000000000000 57 4124193209680469 threeFirst :=
  three_first_1_checked

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
