module

public import Qatlib.Papers.ShadowFront25.PauliCostMoments

/-! # Consumption of the distinct-Pauli counterexample -/

public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ShadowFront25.PauliCostMoments

namespace QatlibTests.Papers.ShadowFront25

/-- The physical raw moment strictly exceeds the diagonal prediction for the two-term observable. -/
theorem two_term_product_state_counterexample :
    2 * (1 / 2 : ℝ)^2 * 3 < jointLaw.expect (fun record => (halfSum record)^2) :=
  diagonal_second_moment_underestimates

end QatlibTests.Papers.ShadowFront25
