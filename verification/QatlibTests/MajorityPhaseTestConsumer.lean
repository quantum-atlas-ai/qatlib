/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SparseNetwork13.MainResults.Spectral.MajorityPhaseTest
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.SparseNetwork13

example : phaseMajorityFailure 1 (1 / 3) = 7 / 27 := by
  norm_num [phaseMajorityFailure, Finset.sum_range_succ, Nat.choose]

example : phaseMajorityFailure 2 (1 / 3) ≤ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ 2 := by
  exact phase_majority_failure_le 2 (1 / 3) (by norm_num) le_rfl
