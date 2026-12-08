/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.AlternatingQueries

@[expose] public section

/-!
# Physical simulation counts in the two printed product formulas

These consumers instantiate the actual fused expansion with the first-order
word in Eq. (17) and the five-factor higher-order word in Eq. (25).
-/

namespace QatlibTests.GroundDBrakFusion

open Qatlib.Papers.GroundDBrak24.MainResults.AlternatingQueries

/-- Eq. (17) gives three to the power of the number of steps in the fused physical schedule. -/
theorem minimal_simulations (r : ℝ) (k : ℕ) :
    simulations (fusedWord r [(r, -r)] (k + 1)) = 3 ^ (k + 1) := by
  simpa using fused_simulations r [(r, -r)] (k + 1)

/-- Eq. (25) gives five to the power of the number of steps in the fused physical schedule. -/
theorem higher_simulations (r phi : ℝ) (k : ℕ) :
    simulations (fusedWord (r * phi) [(r, -(r * (phi + 1))), (-(r * (1 - phi)), r)] (k + 1)) =
      5 ^ (k + 1) := by
  simpa using fused_simulations (r * phi) [(r, -(r * (phi + 1))), (-(r * (1 - phi)), r)] (k + 1)

end QatlibTests.GroundDBrakFusion
