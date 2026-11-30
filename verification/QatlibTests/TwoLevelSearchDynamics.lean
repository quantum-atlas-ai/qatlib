/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.WalkReduction.SearchDynamics
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Foundations.WalkReduction.SearchDynamics

example (t : ℝ) (h : frequency 1 1 ≠ 0) :
    ‖initialAmplitude 1 1 t‖ ^ 2 + ‖searchAmplitude 1 1 t‖ ^ 2 = 1 :=
  probabilities_add 1 1 t h

example (t : ℝ) (h : frequency 1 1 ≠ 0) :
    HasDerivAt (searchAmplitude 1 1)
      (-Complex.I * ((1 : ℝ) * initialAmplitude 1 1 t - (1 : ℝ) * searchAmplitude 1 1 t)) t :=
  (schrodinger 1 1 t h).2

example : 1 / 2 ≤ ‖searchAmplitude 1 1 (Real.pi / (2 * frequency 1 1))‖ ^ 2 := by
  have h := peak_success_lower 1 1 1 (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h
