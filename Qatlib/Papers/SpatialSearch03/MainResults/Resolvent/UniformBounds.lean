/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.RunTime
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common schedule for all marked sites and an upper envelope for every time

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

theorem Tuned.amplitude_at (a : Tuned n d γ B)
    (u : InBand n d B x) (v : InBand n d B y)
    (hp : secular γ n d (γ*x) = 1) (hm : secular γ n d (-(γ*y)) = 1) (w : V n d) :
    2 * γ * Real.sqrt ((n : ℝ)^d) ≤
      loss B * (‖signal γ w (duration γ x y)‖ * width n d) := by
  obtain ⟨i,hi⟩ := root_level γ w (a.avoids u) hp
  have h := resonant_lower γ w a.positive (mul_pos a.positive v.pos) hm i
    (hi.symm ▸ mul_pos a.positive u.pos)
  rw [hi] at h
  have h1 := (le_add_of_nonneg_left (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans h
  have h2 := one_le_mul_of_one_le_of_one_le u.lower (a.positive_mass u hi)
  have hk := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 2 * γ * Real.sqrt ((n : ℝ)^d) from mul_nonneg
      (mul_nonneg zero_le_two a.positive.le) (Real.sqrt_nonneg _))
  rw [mul_one] at hk
  refine hk.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 a.scale.le) (loss_pos a.window).le)
  unfold loss
  exact le_of_eq (by ring)

theorem Tuned.amplitude_ceiling (a : Tuned n d γ B)
    (v : InBand n d B y) (hm : secular γ n d (-(γ*y)) = 1) (w : V n d) (t : ℝ) :
    ‖signal γ w t‖ * width n d ≤ 4 * (B+1) * γ * Real.sqrt ((n : ℝ)^d) := by
  have h := signal_upper γ w a.positive (mul_pos a.positive v.pos) hm t
  have h1 := h.trans (sub_le_self _ (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have h2 := h1.trans (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (mul_pos a.positive v.pos).le) (lowMass_le γ w))
  refine (mul_le_mul_of_nonneg_right h2 a.scale.le).trans ?_
  linarith [mul_le_mul_of_nonneg_left v.upper
    (mul_nonneg a.positive.le (Real.sqrt_nonneg ((n : ℝ)^d)))]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
