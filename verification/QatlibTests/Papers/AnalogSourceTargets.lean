/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AnalogShadows23.SourceTargets

@[expose] public section

namespace QatlibTests.Papers.AnalogSourceTargets

open Qatlib.Papers.AnalogShadows23

/-- The ordinary import exposes the full compressed readout law. -/
theorem consumes_readout : AncillaReadoutLaw :=
  ancilla_readout_law

/-- The ordinary import exposes the first moment for all finite readout registers. -/
theorem consumes_first_moment : AnalogFirstMomentLaw :=
  analog_first_moment_law

end QatlibTests.Papers.AnalogSourceTargets
