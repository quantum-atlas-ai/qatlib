/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Leakage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform timing bounds at the exact two-root phase flip

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ B L T x : ℝ}

variable {y : ℝ}

/-- This choice depends only on n, d and the coupling through the two roots. -/
def duration (γ x y : ℝ) := Real.pi / (γ * y + γ * x)

theorem duration_pos (hg : 0 < γ) (hx : 0 < x) (hy : 0 < y) :
    0 < duration γ x y := by unfold duration; positivity

theorem Tuned.phase_time (a : Tuned n d γ B)
    (u : InBand n d B x) (v : InBand n d B y) :
    Real.pi * width n d ≤ 4 * (B+1) * (γ * duration γ x y) ∧
    2 * (γ * duration γ x y) ≤ (5*B+4) * (Real.pi * width n d) := by
  have h := duration_pos a.positive u.pos v.pos
  have hk := (mul_pos a.positive h).le
  have he : (y * width n d + x * width n d) * (γ * duration γ x y) =
      Real.pi * width n d := by
    calc
      _ = ((γ*y + γ*x) * duration γ x y) * width n d := by ring
      _ = _ := by
        rw [duration,mul_div_cancel₀ _ (add_pos (mul_pos a.positive v.pos)
          (mul_pos a.positive u.pos)).ne']
  rw [← he]
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith [u.upper,v.upper]) hk
  · rw [← mul_assoc (5*B+4)]
    exact mul_le_mul_of_nonneg_right (by linarith [u.lower,v.lower]) hk

/-- Resistance to detuning in the lower amplitude estimate. -/
def loss (B : ℝ) := (5*B+4) * penalty B

theorem loss_pos (hb : 0 ≤ B) : 0 < loss B := mul_pos (by positivity) (penalty_pos B)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
