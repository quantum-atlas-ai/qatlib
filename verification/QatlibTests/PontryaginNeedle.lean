/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PontryaginVQA16.MainResults.NeedleVariation
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.PontryaginNeedle

open Qatlib.Papers.PontryaginVQA16.MainResults.NeedleVariation

private noncomputable def pulse (rate duration : ℝ) : ℝ →L[ℝ] ℝ :=
  (1 + duration * rate) • ContinuousLinearMap.id ℝ ℝ

private theorem pulse_derivative (rate : ℝ) :
    HasDerivAt (pulse rate) (rate • ContinuousLinearMap.id ℝ ℝ) 0 := by
  have h := (hasDerivAt_const (x := (0 : ℝ)) (1 : ℝ)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const rate)
  change HasDerivAt (fun duration : ℝ =>
    (1 + duration * rate) • ContinuousLinearMap.id ℝ ℝ)
      (rate • ContinuousLinearMap.id ℝ ℝ) 0
  simpa using h.smul_const (ContinuousLinearMap.id ℝ ℝ)

example : HasDerivAt
    (needleEndpoint (ContinuousLinearMap.id ℝ ℝ) (pulse 2) (pulse 5) 3) 9 0 := by
  have h := needle_endpoint_has_deriv_at (ContinuousLinearMap.id ℝ ℝ) (pulse 2) (pulse 5)
    (2 • ContinuousLinearMap.id ℝ ℝ) (5 • ContinuousLinearMap.id ℝ ℝ) 3
    (by simp [pulse]) (by simp [pulse]) (pulse_derivative 2) (pulse_derivative 5)
  norm_num at h
  exact h

example : costate (2 • ContinuousLinearMap.id ℝ ℝ)
    ((fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ) 1) =
      2 • ContinuousLinearMap.id ℝ ℝ :=
  costate_at_terminal (2 • ContinuousLinearMap.id ℝ ℝ)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) 1 rfl

end QatlibTests.PontryaginNeedle
