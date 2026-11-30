/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CarlemanError17.MainResults.PureQuadraticTail
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.CarlemanError17

example : pureQuadraticExact 2 1 (1 / 4) - pureQuadraticTaylor 2 1 2 (1 / 4) = 1 / 2 := by
  rw [pure_quadratic_taylor_error]
  · norm_num
  · norm_num

example : HasDerivAt (pureQuadraticExact 2 1) 8 (1 / 4) := by
  have h := pure_quadratic_hasDerivAt 2 1 (1 / 4) (by norm_num)
  have hn : 2 * (pureQuadraticExact 2 1 (1 / 4)) ^ 2 = 8 := by
    norm_num [pureQuadraticExact]
  rwa [hn] at h
