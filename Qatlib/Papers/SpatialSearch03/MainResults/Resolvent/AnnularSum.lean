/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First-moment estimates with moving infrared or ultraviolet cutoffs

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


variable {r R : ℕ} {S : Finset (V n d)}

theorem restricted_sum [NeZero d] (hr : 1 ≤ r)
    (h : ∀ m ∈ S, r ≤ maxNorm n m ∧ maxNorm n m ≤ R) :
    (∑ m ∈ S, (energy m)⁻¹) ≤ (n : ℝ)^2 / 16 *
      ((∑ s ∈ Icc r R, 3 * 3^d * ((s:ℝ)^d / (s:ℝ)^3)) +
        S.card * gfun (R+1)) := by
  have hu : ∀ m ∈ S, (energy m)⁻¹ ≤ (n : ℝ)^2/16 * gfun (maxNorm n m) := by
    intro m hm
    have h0 : m ≠ 0 := by
      intro hz
      have he := (maxNorm_eq_zero_iff m).mpr hz
      exact (lt_irrefl 0) ((hr.trans (h m hm).1).trans_eq he)
    have hx := inv_dispersion_le (NeZero.pos n) h0
    apply hx.trans_eq
    rw [gfun_eq]
    ring
  have hx := sum_le_sum hu
  rw [← mul_sum,layer_partition h] at hx
  refine hx.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity))
  apply sum_le_sum
  intro s hs
  have hp := hr.trans (mem_Icc.mp hs).1
  have hh := mul_le_mul (dfun_le s hp) (count_box S hp) (by positivity) (by positivity)
  exact hh.trans_eq (by ring)

theorem boundary_layer (hd : 2 ≤ d) (hR : 1 ≤ R)
    (h : ∀ m ∈ S, maxNorm n m ≤ R) :
    S.card * gfun (R+1) ≤ 3^d * (R : ℝ)^(d-2) := by
  have h0 := count_box S hR
  rw [filter_true_of_mem h] at h0
  have hp : 0 < (R:ℝ) := by exact_mod_cast hR
  have hl : gfun (R+1) ≤ 1/(R:ℝ)^2 := by
    rw [gfun_eq,Nat.cast_succ]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr;linarith)
  refine (mul_le_mul h0 hl (gfun_nonneg _) (by positivity)).trans_eq ?_
  rw [← mul_div_assoc,mul_one,div_eq_iff (by positivity),mul_assoc (3^d),← pow_add,
    Nat.sub_add_cancel hd]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
