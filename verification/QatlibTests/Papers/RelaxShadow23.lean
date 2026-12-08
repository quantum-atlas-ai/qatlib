module

public import Qatlib.Papers.RelaxShadow23.TwoSiteCounts

/-!
# A fixed consumer of the nonidentity support weights
-/

public section

set_option autoImplicit false

namespace QatlibTests.Papers.RelaxShadow23

open Qatlib.Papers.RelaxShadow23.TwoSiteCounts

/-- The three occupied rows consume the exact two-qubit weights of Eq. (S14). -/
theorem occupied_rows :
    supportWeight 1 = 1 / 5 ∧ supportWeight 2 = 1 / 5 ∧ supportWeight 3 = 3 / 5 :=
  support_weights

end QatlibTests.Papers.RelaxShadow23
