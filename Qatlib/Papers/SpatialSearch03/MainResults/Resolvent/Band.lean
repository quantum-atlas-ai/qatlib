/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The same finite error bounds on both sides of the critical coupling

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

theorem Tuned.half_gap (a : Tuned n d γ B)
    (hx : |x| * width n d ≤ 2 * (B+1)) (m : V n d) (hm : m ∈ rest n d) :
    2 * |x| ≤ energy m := by
  apply le_of_mul_le_mul_right _ a.scale
  linarith [a.separated m hm]

theorem Tuned.inside (a : Tuned n d γ B)
    (hx : |x| * width n d ≤ 2 * (B+1)) (m : V n d) (hm : m ∈ rest n d) :
    x < energy m := by
  linarith [a.half_gap hx m hm,rest_pos hm,le_abs_self x]

theorem Tuned.sandwich (a : Tuned n d γ B) (hx : |x| * width n d ≤ 2 * (B+1)) :
    (|x| * width n d)^2 / 2 - B * (|x| * width n d) ≤ crossing n d γ x ∧
    crossing n d γ x ≤ 2 * (|x| * width n d)^2 + B * (|x| * width n d) := by
  have ht : |x * ((n : ℝ)^d * (γ - latSum1 n d))| ≤ B * (|x| * width n d) := by
    rw [abs_mul,mul_left_comm B]
    exact mul_le_mul_of_nonneg_left a.detuning (abs_nonneg _)
  obtain ⟨hl,hr⟩ := remainder_sandwich (a.half_gap hx)
  rw [crossing_expand γ (a.inside hx),mul_pow,sq_abs]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg x), (abs_le.mp ht).2]
  · linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg x), (abs_le.mp ht).1]

theorem Tuned.endpoint (a : Tuned n d γ B) (hx : |x| * width n d = 2 * (B+1)) :
    1 ≤ crossing n d γ x := by
  refine le_trans ?_ (a.sandwich hx.le).1
  rw [hx]
  linarith [a.window]

theorem Tuned.root_size (a : Tuned n d γ B)
    (hx : |x| * width n d ≤ 2 * (B+1)) (hf : crossing n d γ x = 1) :
    1 ≤ (5*B+4) * (|x| * width n d) := by
  have hn := mul_nonneg (abs_nonneg x) a.scale.le
  linarith [(a.sandwich hx).2,mul_le_mul_of_nonneg_left hx hn]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
