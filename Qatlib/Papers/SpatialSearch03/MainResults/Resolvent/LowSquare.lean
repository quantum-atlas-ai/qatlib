/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecondError
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LineTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A summable inverse-fourth-power tail below dimension four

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


variable {r : ℕ}

/-- Layer decomposition for the squared reciprocal bound on a
prescribed tail of the nonzero momenta. -/
theorem four_layers [NeZero d] (r : ℕ) :
    ∑ m ∈ farModes n d r, gfour (maxNorm n m) =
      ∑ s ∈ Icc (r+1) n, dfour s * (((farModes n d r).filter
        fun m => maxNorm n m ≤ s).card : ℝ) +
      ((farModes n d r).card : ℝ) * gfour (n+1) := by
  let S := farModes n d r
  have hh (m : V n d) (hm : m ∈ S) : gfour (maxNorm n m) =
      (∑ s ∈ Icc (r+1) n, if maxNorm n m ≤ s then dfour s else 0) + gfour (n+1) := by
    have hl := (mem_filter.mp hm).2
    have hu := maxNorm_le_n m
    have he := telescope4 hu
    have hi : Icc (maxNorm n m) n = (Icc (r+1) n).filter (fun s => maxNorm n m ≤ s) := by
      ext s
      simp only [mem_Icc,mem_filter]
      omega
    rw [hi,sum_filter] at he
    linarith
  rw [sum_congr rfl hh,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

/-- A dimension-independent envelope for each reciprocal tail layer
when d is at most three. -/
theorem low_layer (hd : d ≤ 3) (S : Finset (V n d)) {s : ℕ} (hs : 1 ≤ s) :
    dfour s * ((S.filter fun m => maxNorm n m ≤ s).card : ℝ) ≤
      108 * (1 / (s:ℝ)^2) := by
  have hh : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hp := zero_lt_one.trans_le hh
  refine (mul_le_mul (dfour_le _ hs) (count_box S hs) (by positivity) (by positivity)).trans ?_
  have h3 := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hd)
    (pow_le_pow_right₀ hh hd) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4/(s:ℝ)^5)).trans_eq ?_
  field_simp
  ring

/-- The total tail is O(1/(r+1)), uniformly in the side length. -/
theorem low_layers [NeZero d] (hd : d ≤ 3) (hr : r < n) :
    ∑ m ∈ farModes n d r, gfour (maxNorm n m) ≤ 217 / ((r:ℝ)+1) := by
  let S := farModes n d r
  have he := sum_le_sum (s:=Icc (r+1) n) (fun s hs =>
    low_layer hd S (show 1 ≤ s by have := (mem_Icc.mp hs).1;omega))
  rw [← mul_sum] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left (square_tail hr) (by norm_num : 0 ≤ (108:ℝ)))
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hc : (S.card : ℝ) ≤ (n:ℝ)^3 := by
    have h := card_le_univ S
    rw [volume] at h
    exact le_trans (by exact_mod_cast h : (S.card:ℝ) ≤ (n:ℝ)^d) (pow_le_pow_right₀ hn hd)
  have hb : S.card * gfour (n+1) ≤ 1 / ((r:ℝ)+1) := by
    rw [gfour,inv_pow,Nat.cast_succ,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    have hr' : (r:ℝ)+1 ≤ n := by exact_mod_cast hr
    refine (mul_le_mul hc hr' (by positivity) (by positivity)).trans ?_
    rw [one_mul,← pow_succ]
    gcongr
    linarith
  rw [four_layers]
  change (∑ s ∈ Icc (r+1) n, dfour s *
    ((S.filter fun m => maxNorm n m ≤ s).card : ℝ)) + (S.card:ℝ)*gfour (n+1) ≤ _
  exact (add_le_add hh hb).trans_eq (by ring)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
