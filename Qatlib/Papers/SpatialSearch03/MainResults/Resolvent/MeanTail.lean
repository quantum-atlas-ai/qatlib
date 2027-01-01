/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.GridError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summing the regularization tail by exact dyadic quadrature

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

theorem increment_bound (hd : 3 ≤ d) (j : ℕ) :
    (cutoff d j : ℝ)^(d-2) * (approxMean d (j+1) - approxMean d j) ≤ budget d := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero (cutoff d j) := ⟨(cutoff_pos d j).ne'⟩
  have hl := next_le d j
  have hh : 2^j * (d+1) < cutoff d j :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))) hl
  have h1 := grid_error_upper (show 2 ≤ d by omega) hl
  have h2 := grid_error_lower (show 2 ≤ d by omega) hh le_rfl
  unfold budget
  linarith

theorem doubling (hd : 3 ≤ d) (j : ℕ) :
    2 * (cutoff d j : ℝ)^(d-2) ≤ (cutoff d (j+1) : ℝ)^(d-2) := by
  rw [cutoff_succ,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : d-2 ≠ 0)) (by positivity)

theorem sum_increments (hd : 3 ≤ d) (r j : ℕ) :
    (cutoff d j : ℝ)^(d-2) * (approxMean d (j+r) - approxMean d j) ≤ 2 * budget d := by
  have : NeZero d := ⟨by omega⟩
  induction r generalizing j with
  | zero =>
    simp only [Nat.add_zero,sub_self,mul_zero]
    linarith [budget_ge d]
  | succ r ih =>
    have hm : approxMean d (j+1) ≤ approxMean d (j+1+r) :=
      approxMean_monotone d (by omega)
    have h := (mul_le_mul_of_nonneg_right (doubling hd j) (sub_nonneg.mpr hm)).trans (ih (j+1))
    rw [show j + (r+1) = j + 1 + r by omega]
    linarith [increment_bound hd j]

theorem mean_tail (hd : 3 ≤ d) (j : ℕ) :
    (cutoff d j : ℝ)^(d-2) * (continuum d - approxMean d j) ≤ 2 * budget d := by
  have h := ((mean_limit hd).sub_const (approxMean d j)).const_mul ((cutoff d j : ℝ)^(d-2))
  refine le_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact sum_increments hd r j

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
