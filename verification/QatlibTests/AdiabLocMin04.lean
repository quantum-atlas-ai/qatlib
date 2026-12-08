/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdiabLocMin04.WeightDriver.OneSpin

open Qatlib.Papers.AdiabLocMin04

example : (shiftedSpin 0 1).det = 0 := by
  apply (shifted_spin_singular_iff 0 1).mpr
  right
  norm_num [spinGap]

example : spinGap (1 / 2) ≤ spinGap 1 :=
  midpoint_minimizes_spin_gap 1

example : (1 - (0 : ℝ)) ^ 2 + (spinGap 0 + 0) ^ 2 = 2 :=
  raw_spin_weights_at_start

example : (1 - (1 / 2 : ℝ)) / ((1 / 2) * 2) < 1 :=
  (strong_sector_ratio_lt_one (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num)).2
