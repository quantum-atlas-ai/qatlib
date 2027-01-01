/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit uniform time constants for physical search

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix Claims
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ B D g : ℝ}

variable {t : ℝ}

theorem clock_lower (p : Profile n d γ g D) (hb : 0 ≤ B) (ht : 0 ≤ t)
    (h : Real.pi * width n d ≤ 4 * (B+1) * (γ*t)) :
    clock n d g ≤ 4 * (B+1) * D^2 * t := by
  have hn : 0 ≤ width n d := Real.sqrt_nonneg _
  have hl : width n d ≤ Real.pi * width n d :=
    le_mul_of_one_le_left hn (by linarith [Real.two_le_pi])
  have hr := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right p.rate_hi ht) (show 0 ≤ 4 * (B+1) by positivity)
  have hh := mul_le_mul_of_nonneg_left ((hl.trans h).trans hr) p.Dpos.le
  exact p.low_clock.trans (hh.trans_eq (by ring))

theorem clock_upper (p : Profile n d γ g D) (hb : 0 ≤ B) (ht : 0 ≤ t)
    (h : 2 * (γ*t) ≤ (5*B+4) * (Real.pi * width n d)) :
    t ≤ (5*B+4) * Real.pi * D^2 * clock n d g := by
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left p.high_clock Real.pi_pos.le)
    (show 0 ≤ 5*B+4 by positivity)
  have hh := mul_le_mul_of_nonneg_left (h.trans hl) p.Dpos.le
  have hx := mul_le_mul_of_nonneg_right p.rate_lo ht
  linarith

theorem success_lower (p : Profile n d γ g D) (w : V n d)
    (h : (2*γ)^2 ≤ loss B ^ 2 * (success γ w t * latSum2 n d)) :
    1 ≤ loss B ^ 2 * D^3 * g * success γ w t := by
  have h0 := pow_le_pow_left₀ zero_le_one p.rate_lo 2
  have hr := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    p.moment_hi (show 0 ≤ success γ w t from sq_nonneg _)) (sq_nonneg (loss B))
  have hh := mul_le_mul_of_nonneg_left (h.trans hr) (sq_nonneg D)
  linarith

theorem success_upper (p : Profile n d γ g D) (hb : 0 ≤ B) (hg : 0 < γ) (w : V n d)
    (h : success γ w t * latSum2 n d ≤ (4*(B+1)*γ)^2) :
    success γ w t * g ≤ (4*(B+1))^2 * D^3 := by
  have hx := mul_le_mul_of_nonneg_left p.moment_lo (show 0 ≤ success γ w t from sq_nonneg _)
  have hr := mul_le_mul_of_nonneg_left p.rate_hi (show 0 ≤ 4*(B+1) by positivity)
  have hl := pow_le_pow_left₀ (by positivity) hr 2
  linarith [mul_le_mul_of_nonneg_left (h.trans hl) p.Dpos.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
