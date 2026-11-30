/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpectralMeas17.CoherentPhase.NativePhaseReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.SpectralMeas17.CoherentPhase.NativePhaseReadout

example (E : ℝ) : phase E true = -phase E false := by
  simp [phase, neg_div]
