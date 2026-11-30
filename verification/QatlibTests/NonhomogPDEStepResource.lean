/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonhomogPDE18.StepResource.FlatWindow
import Mathlib.Tactic.NormNum

set_option warningAsError true

open MeasureTheory Set Qatlib.Papers.NonhomogPDE18.StepResource

example : ‖stepState 4‖ = 1 := norm_step_state (by norm_num)

example : (∫ x in Ioc 0 1, ‖stepState 4 x‖ ^ 2) = 1 / 4 :=
  step_state_prefix_mass (by norm_num) (by norm_num) (by norm_num)
