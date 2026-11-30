/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LatticeFilter21.MainResults.ShiftRank
import Mathlib.Tactic.NormNum

open Matrix
open Qatlib.Papers.LatticeFilter21.MainResults

set_option autoImplicit false
set_option warningAsError true

/-- A centered three-point amplitude spans a three-dimensional space of shifts
inside the five-dimensional Fourier space, with a nonzero offset. -/
theorem rank_three_fourier_shifts_mod_five :
    (fourierShiftMatrix (centeredAmplitude 1) (2 : ZMod 5))ᵀ.rank = 3 := by
  exact rank_centered_fourier_shifts 1 (by norm_num) (2 : ZMod 5)
