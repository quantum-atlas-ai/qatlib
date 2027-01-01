/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FineSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Explicit error for the two eigenvalues on the walk time scale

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


variable {γ x ε : ℝ}

/-- Multiplying an outer-sum error by the squared root displacement
cancels the full large factor from the width. -/
theorem apply_width_error {u c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w)
    (hx : |x| * w ≤ 4) (he : |u - w^2| ≤ c*w^2) :
    |x^2*u - (|x| * w)^2| ≤ 16*c := by
  rw [mul_pow,sq_abs,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg x) hw.le) hx 2
  rw [mul_pow,sq_abs] at h
  linarith only [mul_le_mul_of_nonneg_left h hc]

/-- Both the ground root and the first positive root have absolute
energy γ/width to relative error at most 36ε. -/
theorem Fine.root_square (a : Fine n d γ ε) (hx : |x| * width n d ≤ 4)
    (hn : x ≠ 0) (hf : secular γ n d (γ*x) = 1) :
    |(|x| * width n d)^2 - 1| ≤ 36 * ε := by
  have he := secular_crossing a.rate hn hf
  have he' := a.tuned.inside (x := x) (by norm_num;exact hx)
  rw [crossing_expand γ he'] at he
  have ht : |x * ((n:ℝ)^d * (γ - latSum1 n d))| ≤ 4 * ε := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left a.aligned (abs_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hx a.small]
  have hr := apply_width_error (by linarith [a.small] : 0 ≤ 2*ε) a.scale hx
    (a.remainder_error hx)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1,(abs_le.mp hr).2],
    by linarith [(abs_le.mp ht).2,(abs_le.mp hr).1]⟩

/-- Unsquared version of the estimate, suitable for controlling the phase. -/
theorem Fine.root_error (a : Fine n d γ ε) (hx : |x| * width n d ≤ 4)
    (hn : x ≠ 0) (hf : secular γ n d (γ*x) = 1) :
    |(|x| * width n d) - 1| ≤ 36 * ε := by
  have h := a.root_square hx hn hf
  rw [show (1 : ℝ) = 1^2 by norm_num,sq_sub_sq,abs_mul] at h
  refine le_trans ?_ h
  exact le_mul_of_one_le_left (abs_nonneg _) ((le_add_of_nonneg_left
    (mul_nonneg (abs_nonneg x) a.scale.le)).trans (le_abs_self _))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
