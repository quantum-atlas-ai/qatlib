/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform control of the dyadic angular means

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Consecutive regularized power means differ by at most the total
comparison error at the common mesh. -/
theorem power_increment (hp : 0 < p) (hd : 2*p < d) (j : ℕ) :
    (cutoff (d*p) j : ℝ)^(d-2*p) * (powerMean d p (j+1) - powerMean d p j) ≤ powerBudget d p := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero (cutoff (d*p) j) := ⟨(cutoff_pos _ _).ne'⟩
  have hl : 2^(j+1)*(d*p) < cutoff (d*p) j :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ _)) (next_le (d*p) j)
  have hh : 2^j*(d*p) < cutoff (d*p) j :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))) hl
  linarith [power_grid_upper hp hd.le hl,power_grid_lower hp hd.le hh le_rfl]

/-- Summing the increments uses d − 2p ≥ 1 to obtain a geometric series. -/
theorem power_increments (hp : 0 < p) (hd : 2*p < d) (r j : ℕ) :
    (cutoff (d*p) j : ℝ)^(d-2*p) * (powerMean d p (j+r) - powerMean d p j) ≤
      2*powerBudget d p := by
  have : NeZero d := ⟨by omega⟩
  induction r generalizing j with
  | zero =>
    simp only [Nat.add_zero,sub_self,mul_zero]
    linarith [powerBudget_ge d p]
  | succ r ih =>
    have hm : powerMean d p (j+1) ≤ powerMean d p (j+1+r) :=
      powerMean_mono d p (by omega)
    have hh : 2 * (cutoff (d*p) j : ℝ)^(d-2*p) ≤ (cutoff (d*p) (j+1) : ℝ)^(d-2*p) := by
      rw [cutoff_succ,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : d-2*p ≠ 0)) (by positivity)
    have h := (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hm)).trans (ih (j+1))
    rw [show j + (r+1) = j + 1 + r by omega]
    linarith [power_increment hp hd j]

/-- A finite cap on the regularizations, independent of the resolution. -/
theorem powerMean_bound (hp : 0 < p) (hd : 2*p < d) (j : ℕ) :
    powerMean d p j ≤ powerMean d p 0 + 2*powerBudget d p := by
  have : NeZero d := ⟨by omega⟩
  have h := power_increments hp hd j 0
  rw [zero_add] at h
  have ht := sub_nonneg.mpr (powerMean_mono d p (Nat.zero_le j))
  have hn : (1:ℝ) ≤ (cutoff (d*p) 0 : ℝ) := by exact_mod_cast cutoff_pos (d*p) 0
  linarith [(le_mul_of_one_le_left ht (one_le_pow₀ (n:=d-2*p) hn)).trans h]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
