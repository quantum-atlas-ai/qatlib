/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.GridData

@[expose] public section

/-!
# The two rational comparisons and the three chain origins
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric

namespace NumericTriple

/-- The initial node of the left interval. -/
theorem left_seed : (⟨0,-3,6667163632926719997,50⟩ : Node).check = true := by
  decide +kernel

/-- The initial node of the center interval. -/
theorem center_seed : (⟨298070730342400,145986606539934346442,146009716024619377924,53⟩ : Node).check = true := by
  decide +kernel

/-- The initial node of the right interval. -/
theorem right_seed : (⟨298139449819136,146003096791659718503,146013851195544309637,18⟩ : Node).check = true := by
  decide +kernel

/-- The zero-negative-pivot test at the printed time and shift 146000229483522817731. -/
theorem printed_low : (zeroTest 298105090080768 146000229483522817731).Accepted := by
  decide +kernel

/-- The one-negative-pivot test at the printed time and shift 146000229483522817737. -/
theorem printed_high : (oneTest 298105090080768 146000229483522817737 100).Accepted := by
  decide +kernel

/-- The one-negative-pivot test at the printed time and shift 146006408753026822493. -/
theorem printed_second : (oneTest 298105090080768 146006408753026822493 51).Accepted := by
  decide +kernel

/-- The two-negative-pivot test at the printed time and shift 146006408753026822499. -/
theorem printed_upper : (twoTest 298105090080768 146006408753026822499 51 92).Accepted := by
  decide +kernel

/-- The zero-negative-pivot test at the nearby time and shift 146005200638447136370. -/
theorem nearby_low : (zeroTest 298117629111295 146005200638447136370).Accepted := by
  decide +kernel

/-- The one-negative-pivot test at the nearby time and shift 146005200638447136376. -/
theorem nearby_high : (oneTest 298117629111295 146005200638447136376 100).Accepted := by
  decide +kernel

/-- The one-negative-pivot test at the nearby time and shift 146005200660793472758. -/
theorem nearby_second : (oneTest 298117629111295 146005200660793472758 34).Accepted := by
  decide +kernel

/-- The two-negative-pivot test at the nearby time and shift 146005200660793472764. -/
theorem nearby_upper : (twoTest 298117629111295 146005200660793472764 34 100).Accepted := by
  decide +kernel

end NumericTriple

end Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric
