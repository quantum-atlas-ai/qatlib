/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.RdmFewMeas23.MainResults.ExcitedShadowLaws

@[expose] public section

namespace QatlibTests.AvdicExcShadowLaws

open Qatlib.Papers.RdmFewMeas23.MainResults

/-- Consume the physical shared occupation readout for arbitrary supported settings. -/
theorem consumes_rotated_pair : RotatedPairRecordLaw := rotated_pair_record_law

/-- Consume the nested feasible-window variational bound. -/
theorem consumes_variational_bound : VariationalWindowLaw := variational_window_law

end QatlibTests.AvdicExcShadowLaws
