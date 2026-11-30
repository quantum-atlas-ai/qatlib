/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TurbReactive19.PhaseReadout

set_option warningAsError true

open Qatlib.Papers.TurbReactive19

example {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Real.cos (conversionPhase z / 2) = z :=
  (conversion_phase_spec hz).2

example {z estimate : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (m : ℕ)
    (hestimate : |estimate - conversionPhase z| ≤ 2 * Real.pi / (2 : ℝ) ^ m) :
    |Real.cos (estimate / 2) - z| ≤ Real.pi / (2 : ℝ) ^ m :=
  conversion_error_of_phase_grid hz m hestimate

example : preparationCalls 3 5 = 40 := rfl
