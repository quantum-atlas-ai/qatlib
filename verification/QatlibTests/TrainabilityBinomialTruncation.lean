/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Trainability23.VarianceScaling.BinomialTruncation
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.Trainability23
open Qatlib.Papers.Trainability23.VarianceScaling.Bodyness

example : truncErr 3 (1 / 2) 1 ≤ 3 := by
  have h := truncErr_le_choose_moment 3 1 (1 / 2) (by norm_num) (by norm_num)
  norm_num [Nat.choose] at h
  exact h
