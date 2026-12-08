/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CyclicQFT00.FrequencyBins.RoundedCenters

import Mathlib.Tactic.NormNum

open Qatlib.Papers.CyclicQFT00

example {i : ℤ} (hi : 4 * i + 1 = 4 * 2 + 1) : i = 2 := by
  obtain ⟨h, _⟩ := integer_grid_unique (spacing := 4)
    (by norm_num) (by norm_num) (by norm_num) hi
  exact h

example : (3 : ℤ) + 1 = 5 - 1 := by
  simpa only [sub_eq_add_neg] using rounded_windows_overlap.1
