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
# The one-dimensional high-frequency tail for the same periodic walk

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

variable {γ t : ℝ} {r : ℕ} {w : V n 1}

omit [NeZero n] in
theorem square_tail (hs : r < n) :
    ∑ i ∈ Icc (r+1) n, 1/(i:ℝ)^2 ≤ 2 / ((r:ℝ)+1) := by
  let f := fun i : ℕ => -2 / (i:ℝ)
  have h : ∀ i ∈ Icc (r+1) n, 1/(i:ℝ)^2 ≤ f (i+1) - f i := by
    intro i hi
    have hx : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by have := (mem_Icc.mp hi).1;omega)
    have hp := zero_lt_one.trans_le hx
    unfold f
    rw [Nat.cast_succ]
    field_simp
    linarith
  have h1 := sum_le_sum h
  rw [sum_Icc_sub (f := f) hs] at h1
  have h2 : f (n+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have h3 : f (r+1) = -(2/((r:ℝ)+1)) := by simp [f,neg_div]
  linarith

theorem line_reciprocal (hs : r < n) :
    ∑ m ∈ farModes n 1 r, (energy m)⁻¹ ≤ 2 * (n:ℝ)^2 / ((r:ℝ)+1) := by
  let S := farModes n 1 r
  have hh : ∀ m ∈ S, r+1 ≤ maxNorm n m ∧ maxNorm n m ≤ n := fun m hm =>
    ⟨lt_of_not_ge (mem_filter.mp hm).2,maxNorm_le_n m⟩
  have ha := restricted_sum (by omega : 1 ≤ r+1) hh
  have hb : (S.card : ℝ) ≤ n := by
    have he := card_le_univ S
    rw [volume,pow_one] at he
    exact_mod_cast he
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hu : S.card * gfun (n+1) ≤ 1 / ((r:ℝ)+1) := by
    rw [gfun_eq,Nat.cast_succ,← mul_div_assoc,mul_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hl : (r:ℝ) + 1 ≤ n := by exact_mod_cast hs
    nlinarith [mul_le_mul hb hl (by positivity) hn.le]
  have hx : (∑ s ∈ Icc (r+1) n, 3 * (3:ℝ)^1 * ((s:ℝ)^1 / (s:ℝ)^3)) ≤
      9 * (2 / ((r:ℝ)+1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (square_tail hs) (by norm_num : 0 ≤ (9:ℝ)))
    rw [mul_sum]
    refine sum_le_sum fun s hs' => ?_
    have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hs').1;omega)
    exact le_of_eq (by field_simp;ring)
  refine ha.trans ((mul_le_mul_of_nonneg_left (add_le_add hx hu) (by positivity)).trans ?_)
  field_simp
  nlinarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
