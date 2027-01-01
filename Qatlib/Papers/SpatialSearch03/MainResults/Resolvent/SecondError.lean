/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SquareTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Sharp finite-volume error for the second continuum moment

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


/-- Select a grid range for the square while preserving a strict
anti-aliasing inequality at the lower endpoint. -/
theorem choose_square (hn : 2*d < n) :
    ∃ j : ℕ, 2^j*d*2 < n ∧ n ≤ cutoff d j := by
  have hp : ∃ j : ℕ, n ≤ cutoff d j :=
    ⟨n,(Nat.lt_two_pow_self (n := n)).le.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩
  let j := Nat.find hp
  refine ⟨j,?_,Nat.find_spec hp⟩
  by_cases h : j = 0
  · simpa [h,mul_comm] using hn
  have hs := lt_of_not_ge (Nat.find_min hp (show j-1 < j by omega))
  exact (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using
    (square_cutoff d (j-1)).trans hs)

/-- For d > 4, S₂,d = I₂,d + O(n^(4-d)), with n the side length.
This supplies the missing continuum replacement in (91)–(96). -/
theorem second_moment_error [NeZero n] (hd : 5 ≤ d) (hn : 2*d < n) :
    (n:ℝ)^(d-4) * |latSum2 n d - continuumSecond d| ≤ 6 * budget d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨i,h,hu⟩ := choose_square hn
  have hh : (n:ℝ)^(d-4) ≤ (cutoff d i : ℝ)^(d-4) := by gcongr
  have hp : 0 ≤ (n : ℝ)^(d-4) := by positivity
  have ha := (mul_le_mul_of_nonneg_right hh
    (sub_nonneg.mpr (square_le hd i))).trans (square_tail_error hd i)
  have hb := square_grid_upper (show 4 ≤ d by omega) h
  have hc := square_grid_lower (show 4 ≤ d by omega) h hu
  have hf := mul_le_mul_of_nonneg_left (square_le hd i) hp
  rw [← abs_of_nonneg hp,← abs_mul,abs_le]
  constructor
  · linarith [budget_ge d]
  · have hd' : shellBudget d ≤ budget d := by unfold budget;linarith
    linarith [budget_ge d]

/-- The continuum second moment is strictly positive above dimension four. -/
theorem continuum_second_pos (hd : 5 ≤ d) : 0 < continuumSecond d := by
  have hd' : 0 < d := by omega
  have hr : 0 < (d:ℝ) := by exact_mod_cast hd'
  let z := (4 * (d:ℝ))⁻¹ * (8 * (d:ℝ))⁻¹
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (6 * budget d / z)
  let n := max (2*d+1) m
  have hn : 2*d < n := by unfold n; omega
  have : NeZero n := ⟨by omega⟩
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hx := (div_lt_iff₀ hz).mp (hm.trans_le
    (Nat.cast_le.mpr (show m ≤ n from le_max_right _ _)))
  have hl : (n:ℝ) ≤ (n:ℝ)^(d-4) := by
    simpa only [pow_one] using pow_le_pow_right₀ hh (show 1 ≤ d-4 by omega)
  by_contra! he
  have hw : z ≤ |latSum2 n d - continuumSecond d| := by
    have h := second_floor (n:=n) (by omega) hd'
    exact le_trans (by unfold z;linarith only [he,h]) (le_abs_self _)
  exact (not_lt_of_ge ((mul_le_mul hl hw hz.le (by positivity)).trans
    (second_moment_error hd hn))) hx

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
