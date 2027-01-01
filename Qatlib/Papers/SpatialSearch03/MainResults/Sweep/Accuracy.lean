/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Resources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Choosing a target accuracy and a physical speed limit

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- Sweeping time per unit coordinate, divided by the factor 1+Y.
The two summands control tracking error and physical speed separately. -/
def pace (d : ℕ) (ε σ : ℝ) := 6*pathBound d/ε + 2/σ

/-- The slowdown factor is positive. -/
theorem pace_pos (d : ℕ) {ε σ : ℝ} (he : 0 < ε) (hs : 0 < σ) :
    0 < pace d ε σ := by
  have hp := pathBound_pos d
  unfold pace
  positivity

/-- The prescribed slowdown satisfies the physical speed bound. -/
theorem pace_speed (d : ℕ) {ε σ Y : ℝ} (he : 0 < ε) (hs : 0 < σ) (hy : 0 ≤ Y) :
    2*Y/(pace d ε σ*(1+Y)) ≤ σ := by
  have hk := pace_pos d he hs
  have hp := pathBound_pos d
  have h : 2/σ ≤ pace d ε σ := le_add_of_nonneg_left (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mp h)
    (by positivity : 0 ≤ 1+Y)]

/-- Half the tolerance covers the residual and the two endpoint
corrections together. -/
theorem pace_tracking (d : ℕ) {ε σ Y : ℝ} (he : 0 < ε) (hs : 0 < σ) (hy : 0 ≤ Y) :
    3*(pathBound d*(1+Y)/(pace d ε σ*(1+Y))) ≤ ε/2 := by
  have hk := pace_pos d he hs
  have h : 6*pathBound d/ε ≤ pace d ε σ := le_add_of_nonneg_right (by positivity)
  rw [mul_div_mul_right _ _ (by positivity : (1+Y) ≠ 0),← mul_div_assoc,
    div_le_iff₀ hk]
  linarith [(div_le_iff₀ he).mp h]

/-- Charging a quarter of the tolerance to each of the ramp and initial
ground-vector tail gives the desired uniform error. -/
theorem calibrated_error (n d : ℕ) [NeZero n] {ε σ Y : ℝ}
    (he : 0 < ε) (hs : 0 < σ) (hy : 0 ≤ Y) :
    errorBound n d (8/ε) Y (pace d ε σ*(1+Y))
      (ε/4*Real.sqrt ((n:ℝ)^d)) ≤ ε := by
  rw [errorBound,mul_div_cancel_right₀ _ (scale_pos n d).ne',
    show (2:ℝ)/(8/ε) = ε/4 by field_simp; ring]
  linarith [pace_tracking d he hs hy]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
