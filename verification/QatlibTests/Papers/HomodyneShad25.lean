/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HomodyneShad25.VacuumBins

@[expose] public section

/-!
# Bounded homodyne bin normalization consumer

Use the strict deficit for the vacuum in the complete finite outcome sum.
-/

set_option autoImplicit false

namespace QatlibTests.Papers.HomodyneShad25

open Qatlib.Papers.HomodyneShad25.VacuumBins

/-- Consume the strict vacuum deficit for all finite phase choices and bounded half-open bins. -/
theorem consumes_tail : VacuumTailLaw := vacuum_tail_law

end QatlibTests.Papers.HomodyneShad25
