/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SquareIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Summing the errors of nested inverse-square quadratures

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


/-- Two successive square regularizers can be compared on a common grid. -/
theorem square_cutoff (d j : ℕ) :
    2^(j+1)*d*2 < cutoff d j := by
  unfold cutoff
  rw [pow_succ]
  linarith [show 0 < (2:ℕ)^j by positivity]

/-- The difference between successive angular averages decays at least
as fast as the dimension gap above four dictates. -/
theorem square_increment (hd : 5 ≤ d) (j : ℕ) :
    (cutoff d j : ℝ)^(d-4) * (squareMean d (j+1) - squareMean d j) ≤ 2*budget d := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero (cutoff d j) := ⟨(cutoff_pos d j).ne'⟩
  have hl := square_cutoff d j
  have hh : 2^j*d*2 < cutoff d j :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))) hl
  have h1 := square_grid_upper (show 4 ≤ d by omega) hl
  have h2 := square_grid_lower (show 4 ≤ d by omega) hh le_rfl
  unfold budget
  linarith

/-- A bound independent of the number of remaining dyadic steps. -/
theorem square_increments (hd : 5 ≤ d) (r j : ℕ) :
    (cutoff d j : ℝ)^(d-4) * (squareMean d (j+r) - squareMean d j) ≤ 4*budget d := by
  have : NeZero d := ⟨by omega⟩
  induction r generalizing j with
  | zero =>
    simp only [Nat.add_zero,sub_self,mul_zero]
    linarith [budget_ge d]
  | succ r ih =>
    have hm : squareMean d (j+1) ≤ squareMean d (j+1+r) :=
      square_monotone d (by omega)
    have hh : 2 * (cutoff d j : ℝ)^(d-4) ≤ (cutoff d (j+1) : ℝ)^(d-4) := by
      rw [cutoff_succ,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : d-4 ≠ 0)) (by positivity)
    have h := (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hm)).trans (ih (j+1))
    rw [show j + (r+1) = j + 1 + r by omega]
    linarith [square_increment hd j]

/-- Angular tail estimate with no unproved continuum approximation. -/
theorem square_tail_error (hd : 5 ≤ d) (j : ℕ) :
    (cutoff d j : ℝ)^(d-4) * (continuumSecond d - squareMean d j) ≤ 4*budget d := by
  have h := ((square_limit hd).sub_const (squareMean d j)).const_mul ((cutoff d j : ℝ)^(d-4))
  refine le_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact square_increments hd r j

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
