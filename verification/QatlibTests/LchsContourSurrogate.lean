/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CommutLCHS26.MainResults.ContourSurrogate
import Mathlib.Tactic.NormNum

/-! # The admissible contour at a concrete stationary point -/

set_option autoImplicit false
set_option warningAsError true

open Set
open Qatlib.Papers.CommutLCHS26.MainResults

/-- The exponent-two kernel with `b = c = 1` and `d = 3/4` is minimized at height three. -/
example : IsMinOn (contourSurrogate 1 1 1 (3 / 4)) (Ioi 1) 3 := by
  apply (contour_surrogate_isMinOn_iff 1 (by norm_num) (by norm_num) (by norm_num)).mpr
  norm_num [contourSlope]

/-- The surrogate at its minimizer is strictly positive. -/
example : 0 < contourSurrogate 1 1 1 (3 / 4) 3 :=
  contour_surrogate_pos 1 (by norm_num) (by norm_num)
