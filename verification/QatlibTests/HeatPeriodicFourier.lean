/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HeatEquation20.MainResults.PeriodicFourier
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.HeatEquation20

example : periodicEigenvalue (1 : ZMod 2) = -4 := by
  unfold periodicEigenvalue
  rw [show (1 : ZMod 2).val = 1 by rfl]
  norm_num [Real.sin_pi_div_two]

example (f : ZMod 3 → ℂ) : ZMod.dft (periodicLaplacian f) 0 = 0 := by
  rw [dft_periodicLaplacian]
  simp [periodicEigenvalue]
