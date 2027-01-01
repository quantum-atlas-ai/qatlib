/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnCorrection
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A two-sided bound for the first and second continuum series

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- For a summable nonnegative sequence the tail cannot be bounded
below by a fixed positive multiple of the harmonic series. This suffices
to drop the endpoint correction from any eventual lower comparison. -/
theorem return_tail_limit {w m : ℕ} (hw : w = 0 ∨ w = 2) (hd : w+2 < d)
    {s a : ℝ} (hs : HasSum (weightedReturn d w) s) (ha : ∀ k ≥ m, a ≤ returnUpper d w k) :
    a ≤ dimensionGap d w * s := by
  by_contra! h
  have hg := sub_pos.mpr h
  have hb : 0 < dimensionGap d w := by
    rw [dimensionGap,sub_pos,add_comm]
    exact_mod_cast hd
  apply Real.not_summable_natCast_inv
  apply Summable.of_norm_bounded_eventually
    (hs.summable.mul_left (5/(a-dimensionGap d w*s)))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with k hkm hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hu := hs.summable.sum_le_tsum (range (k+1)) (fun i _ => weightedReturn_nonneg d w i)
  rw [hs.tsum_eq] at hu
  have hw' : 2*(k:ℝ) + w + 1 ≤ 5*k := by
    have hl : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    rcases hw with rfl|rfl <;> push_cast <;> linarith
  have ht := (ha k hkm).trans (add_le_add (mul_le_mul_of_nonneg_left hu hb.le)
    (mul_le_mul_of_nonneg_right hw' (weightedReturn_nonneg _ _ _)))
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← one_div,div_le_iff₀ hk',
    div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hg]
  linarith

/-- Enclosure for a positive return series using a partial sum and just
two consecutive coefficients at the truncation point. -/
theorem return_bounds {w k : ℕ} {s : ℝ} (hw : w = 0 ∨ w = 2) (hd : w+2 < d)
    (hs : HasSum (weightedReturn d w) s) (hk : 0 < k) :
    returnLower d w k ≤ dimensionGap d w * s ∧
      dimensionGap d w * s ≤ returnUpper d w k := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨return_tail_limit (m:=k) hw hd hs ?_,returnUpper_bound hw hs k⟩
  intro j hj
  have hl : returnLower d w k ≤ returnLower d w j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (returnLower_step (by omega) hw (by omega))
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.pos d
  apply hl.trans
  exact sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hd') (by norm_num))
    (returnCorrection_nonneg (by omega) w j))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
