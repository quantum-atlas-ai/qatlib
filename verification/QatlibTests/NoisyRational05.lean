/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NoisyRational05.PhaseNoise.NormalizedOverlap

open Qatlib.Papers.NoisyRational05

example {ε : ℝ} (hε : 0 < ε) :
    2 * Real.sin ((2 : ℝ) ^ (-ε) * Real.pi / 6) < 1 :=
  phase_noise_contraction hε

example :
    1 - (1 / 4 : ℝ) < 2 * Real.sin ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi / 6) :=
  printed_sine_bound_fails
