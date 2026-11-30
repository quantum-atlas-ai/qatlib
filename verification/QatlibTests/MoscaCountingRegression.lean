/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MoscaCount98.PhaseReadout

set_option warningAsError true

open Qatlib.Papers.MoscaCount98

example (n j θ δ m : ℝ) (hn : 0 < n) (hm : 0 < m)
    (hθ : Real.cos θ = 1 - 2 * j / n) (hδ : |δ| ≤ 1 / m) :
    |countFromAngle n (θ + δ) - j| ≤
      |n - 2 * j| / (4 * m ^ 2) + Real.sqrt (j * (n - j)) / m :=
  count_error_at_resolution n j θ δ m hn hm hθ hδ

example : countingControlledCalls 5 + 1 = 32 :=
  counting_controlled_calls 5
