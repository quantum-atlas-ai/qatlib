/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.FourierLimits.ReadoutTarget

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GenSingleReadout

open Qatlib.Papers.GenHidShift05.FourierLimits.ReadoutTarget

/-- Consume all rectangular zero-padding and Born-event conclusions. -/
theorem consumes_source_rect : SourceRectReadout := source_rect_readout

/-- Consume the unit-frequency formula, exact decoder, and asymptotic lower bound. -/
theorem consumes_source_unit : SourceUnitReadout := source_unit_readout

/-- Consume the alternate cyclic readout, including finite decoder randomization. -/
theorem consumes_source_cyclic : SourceCyclicReadout := source_cyclic_readout

end QatlibTests.GenSingleReadout
