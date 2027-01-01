/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FourierCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Low frequencies of two-dimensional search

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]


variable {γ t : ℝ} {r : ℕ} {w : V n 2}

/-- Nonzero modes outside the chosen integer box. -/
abbrev outside (n r : ℕ) [NeZero n] := farModes n 2 r

theorem core_card (n r : ℕ) [NeZero n] :
    ((core n 2 r).card : ℝ) ≤ 9 * (r:ℝ)^2 := by
  by_cases h : 0 < r
  · simpa only [core,show (3:ℝ)^2 = 9 by norm_num] using count_box (rest n 2) h
  · have hz : core n 2 r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro m hm
      have hh := maxNorm_pos_of_ne_zero (mem_erase.mp (mem_filter.mp hm).1).1
      exact h (hh.trans (mem_filter.mp hm).2)
    rw [hz,card_empty,Nat.cast_zero]
    positivity

theorem core_amplitude (hg : 0 < γ) (ht : 0 ≤ t) (w : V n 2) (hr : (r:ℝ) * γ ≤ n) :
    γ * (∑ m ∈ core n 2 r, coeff γ w t m) ≤ 3 * t := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hx := sum_mul_sq_le_sq_mul_sq (core n 2 r) (fun _ => (1:ℝ)) (coeff γ w t)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have h1 := hx.trans (mul_le_mul (core_card n r) (core_displacement γ t w r)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 2) (sq_nonneg t)]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
