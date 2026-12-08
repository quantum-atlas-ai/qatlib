/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CutShadows24.MainResults.QuarticShotBudget

/-!
# A physical consumer of the one-fragment shot-budget witness

[ChenSaleemPerlin2024], Theorem 4.1, gives independent median-of-means groups.
The singleton fragment instantiates the physical success event at the
integer counts prescribed by the theorem.
-/

set_option autoImplicit false

namespace QatlibTests.CutShadowShotBudget

open Qatlib.Papers.CutShadows24.MainResults

/-- The prescribed and rounded schedule is one shot in each of five groups, and the
actual inverse-shadow estimate has a success probability below the claimed confidence. -/
theorem rounded_schedule_misses_confidence :
    Nat.ceil (printedBlockSize 1 1 0 shotTolerance (normalizedPauliNorm 1 scaledZObservable)) = 1 ∧
    Nat.ceil (printedGroupCount 1 0 shotFailureTolerance) = 5 ∧
    ¬ 1 - shotFailureTolerance ≤ oneShotSuccessMass :=
  ⟨printed_budget_ceil.1, printed_budget_ceil.2, not_le.mpr quartic_budget_counterexample.2⟩

end QatlibTests.CutShadowShotBudget
