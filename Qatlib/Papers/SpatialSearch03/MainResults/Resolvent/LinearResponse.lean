/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.OffCritical
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowDimension
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Linear inverse-detuning bound at the continuum center in every dimension above two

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


variable {γ : ℝ}

def finiteVolumeLoss := 22 * boxFactor 3 ^ 2 + 1

theorem finiteVolumeLoss_ge : 1 ≤ finiteVolumeLoss := by
  unfold finiteVolumeLoss
  nlinarith [sq_nonneg (boxFactor 3)]

theorem response_volume (hd : 3 ≤ d) (hg : 0 < γ) (w : V n d) (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n:ℝ)^d) ≤ finiteVolumeLoss * (n:ℝ)^(d-2) := by
  rcases eq_or_lt_of_le hd with h|h
  · subst d
    have hn := Nat.cast_nonneg (α:=ℝ) n
    norm_num [finiteVolumeLoss]
    linarith [three_signal hg w t]
  · have ha := success_le_one γ w t
    rw [success] at ha
    have he : ‖signal γ w t‖ ≤ 1 := by nlinarith
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
    have h1 : Real.sqrt ((n:ℝ)^d) ≤ (n:ℝ)^(d-2) := by
      apply Real.sqrt_le_iff.mpr
      rw [← pow_mul]
      exact ⟨by positivity,pow_le_pow_right₀ hn (by omega)⟩
    exact mul_le_mul (he.trans finiteVolumeLoss_ge) h1 (by positivity)
      (zero_le_one.trans finiteVolumeLoss_ge)

def detuningFactor (d : ℕ) : ℝ := 2 * infraredFactor d + 4 + finiteVolumeLoss * (3 * budget d)

/-- The linear dependence mentioned after (89) is uniform across the
finite-size crossover and both signs of the detuning. -/
theorem continuum_response (hd : 3 ≤ d) (hn : d+1 < n) (hg : 0 < γ)
    (w : V n d) (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n:ℝ)^d) * |γ - continuum d| ≤
      detuningFactor d * (γ + 1) := by
  have h := mul_le_mul (response_volume hd hg w t)
    (show |latSum1 n d - continuum d| ≤ |latSum1 n d - continuum d| from le_rfl)
    (abs_nonneg _) (mul_nonneg (zero_le_one.trans finiteVolumeLoss_ge) (by positivity))
  rw [mul_assoc finiteVolumeLoss] at h
  have hu := h.trans (mul_le_mul_of_nonneg_left (first_moment_error hd hn)
    (zero_le_one.trans finiteVolumeLoss_ge))
  have hb := zero_le_one.trans (budget_ge d)
  have hp := mul_nonneg (zero_le_one.trans finiteVolumeLoss_ge)
    (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) hb)
  refine (mul_le_mul_of_nonneg_left (abs_sub_le γ (latSum1 n d) (continuum d))
    (show 0 ≤ ‖signal γ w t‖ * Real.sqrt ((n:ℝ)^d) by positivity)).trans ?_
  unfold detuningFactor
  linarith [response hd hg w t,mul_nonneg hp hg.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
