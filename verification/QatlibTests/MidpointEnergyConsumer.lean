/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.EllipticPDELi26.MainResults.MidpointEnergy
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.EllipticPDELi26

example : twoCellEnergy (1 / 4) 3 0 (Real.sqrt (1 / 4)) 0 2 4 6 = 0 := by
  convert midpoint_coarse_energy_eq_zero (1 / 4) 3 2 6 using 1
  norm_num

example : (1 / 4 : ℝ) ^ 2 /
    twoCellEnergy (1 / 4) 3 0 (Real.sqrt (1 / 4)) 0 0 (Real.sqrt (1 / 4)) 0 = 1 / 96 := by
  rw [midpoint_detail_multiplier _ _ (by norm_num)]
  norm_num
