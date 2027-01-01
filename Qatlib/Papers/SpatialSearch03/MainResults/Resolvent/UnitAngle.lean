/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CriticalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Physical readout at the stated unit angle in (96) and (99)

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


variable {J η : ℝ}

/-- The dimensionless form of the amplitude estimate at a specified time. -/
theorem CriticalLaw.amplitude (a : CriticalLaw n d J η) (w : V n d) (τ : ℝ) :
    |‖signal (continuum d) w (τ * (Real.sqrt ((n:ℝ)^d * J) / continuum d))‖ /
      (continuum d / Real.sqrt J) - (|Real.sin τ|)| ≤ η * (1+|τ|) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ := a
  exact h w τ

/-- The normalized signal is within η of sin 1 at the time printed in
the paper. The coupling and the observation time are independent of w. -/
theorem Leading.unit_angle {L : ℕ → ℝ} (h : Leading d L) (hd : 4 ≤ d)
    (he : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ (w : V n d),
      |‖signal (continuum d) w (Real.sqrt ((n:ℝ)^d * L n) / continuum d)‖ /
        (continuum d / Real.sqrt (L n)) - Real.sin 1| ≤ η := by
  obtain ⟨m,hm⟩ := h.law hd (show 0 < η/2 by positivity)
  refine ⟨m,?_⟩
  intro n hn inst w
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  have ha := (hm n hn).amplitude w 1
  rw [one_mul,abs_of_pos hs,abs_one] at ha
  exact ha.trans_eq (by ring)

/-- The squared transition probability at angle one is at least a
fixed fraction of γ²/J, with explicit normalization. -/
theorem CriticalLaw.probability (a : CriticalLaw n d J η) (h : 4*η ≤ Real.sin 1) (w : V n d) :
    (Real.sin 1)^2 * (continuum d)^2 / 4 ≤
    J * success (continuum d) w (Real.sqrt ((n:ℝ)^d * J) / continuum d) := by
  have ha := a.amplitude w 1
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  rw [one_mul,abs_of_pos hs,abs_one] at ha
  obtain ⟨hj,hg,_⟩ := a
  have hu : Real.sin 1 / 2 ≤ ‖signal (continuum d) w (Real.sqrt ((n:ℝ)^d * J) / continuum d)‖ /
        (continuum d / Real.sqrt J) := by linarith [(abs_le.mp ha).1]
  rw [le_div_iff₀ (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)] at hu
  have hv := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hj.le,div_pow] at hv
  unfold success
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
