/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumFEM15.OutputModel.LinearFunctional
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option warningAsError true

open MeasureTheory Set Qatlib.Papers.QuantumFEM15.OutputModel

example (w : Lp ℝ 2 (volume : Measure ℝ)) (hw : w ≠ 0) :
    0 < output w w - output w 0 := by
  rw [output_eq_inner, output_eq_inner, inner_zero_right, sub_zero, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr hw) 2

example (r u v w : Lp ℝ 2 (volume : Measure ℝ)) :
    |output r u - output r w| ≤ ‖r‖ * (‖u - v‖ + ‖v - w‖) :=
  output_error_of_two_stages r u v w le_rfl le_rfl
