module

public import Qatlib.Papers.ShadowFront25.PrefixCost

/-! # Consumption of the finite prefix-arithmetic counterexample -/

public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ShadowFront25.PrefixCost

namespace QatlibTests.Papers.ShadowFront25

/-- The totals for the printed routine and its resource formula differ. -/
theorem two_site_resource_count :
    (twoSiteSettings.map printedArithmetic).sum = 5 ∧
      (twoSiteSettings.map completeMatchArithmetic).sum = 3 :=
  twoSite_prefix_cost.2

end QatlibTests.Papers.ShadowFront25
