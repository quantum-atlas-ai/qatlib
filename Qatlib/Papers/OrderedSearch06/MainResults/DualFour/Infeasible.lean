/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Rejection
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.First
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Middle
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Last

@[expose] public section

/-!
# The four-query invariant SDP has no solution at 606 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation


open Qatlib.Papers.OrderedSearch06.SdpForm

/-- This comparison includes the error budgets of all three measures,
the cosine recurrences and both dual moment tests. -/
private theorem negative_four :
    rejects (2^130) (10^21) 606 4 (10^24)
      3128476271485291 fourFirst 2648943902302654 fourMiddle 4222579826212051 fourLast := by
  decide +kernel

/-- The SDP immediately after the four-query entry of Table I is
infeasible. Only exact nonnegative integer weights enter the test. -/
theorem four_infeasible : ¬ PaperSDP 606 4 :=
  impossible (by decide) (by decide) four_first_checked four_middle_checked
    four_last_checked (by decide) (by decide) (by decide) negative_four

/-- No exact translation-invariant four-query word handles all
606 addresses. Larger sizes require a separate argument. -/
theorem no_four : ¬ PaperInvariantAlgorithm 606 4 :=
  fun h => four_infeasible ((invariant_algorithm_iff_paper_sdp 606 4).mp h)

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
