/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Rejection
public import Qatlib.Papers.OrderedSearch06.MainResults.DualThree.First
public import Qatlib.Papers.OrderedSearch06.MainResults.DualThree.Middle

@[expose] public section

/-!
# The three-query invariant SDP has no solution at 57 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation


open Qatlib.Papers.OrderedSearch06.SdpForm

/-- The row-wise inequalities have a negative weighted sum even after
allowing for all digit, recurrence and annihilation errors. -/
private theorem negative_three :
    rejects (2^130) (10^21) 57 3 (10^24)
      4124193209680469 threeFirst 5875806790319532 threeMiddle 0 0 := by
  decide +kernel

/-- Exact infeasibility of the next SDP after the three-query row of
Table I, using only integer checks and nonnegativity on the unit circle. -/
theorem three_infeasible : ¬ PaperSDP 57 3 :=
  impossible (by decide) (by decide) three_first_checked three_middle_checked
    (empty _ _ _) (by decide) (by decide) (by decide) negative_three

/-- No exact translation-invariant word with three queries handles all
57 addresses. The assertion is restricted to this model and size. -/
theorem no_three : ¬ PaperInvariantAlgorithm 57 3 :=
  fun h => three_infeasible ((invariant_algorithm_iff_paper_sdp 57 3).mp h)

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
