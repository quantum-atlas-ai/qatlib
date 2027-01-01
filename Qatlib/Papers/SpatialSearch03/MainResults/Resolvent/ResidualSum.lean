/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.MassShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A uniform bound after summing all nonzero shells

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ} [NeZero n] [NeZero d]

theorem inv_sq_sum (n : ℕ) :
    (∑ r ∈ Ico 1 (n+1), 1/(r:ℝ)^2) ≤ 2 := by
  let F : ℕ → ℝ := fun r => -2 / (r:ℝ)
  have h : ∀ r ∈ Ico 1 (n+1), 1/(r:ℝ)^2 ≤ F (r+1) - F r := by
    intro r hr
    have hu : 1 ≤ (r:ℝ) := by exact_mod_cast (mem_Ico.mp hr).1
    have hp := zero_lt_one.trans_le hu
    unfold F
    rw [Nat.cast_succ]
    field_simp
    linarith
  have he := sum_le_sum h
  rw [sum_Ico_sub F (Nat.succ_le_succ (Nat.zero_le n))] at he
  refine he.trans ?_
  have hx : F (n+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have : F 1 = -2 := by simp [F]
  linarith

/-- Dimension-only rounding constant for a single grid. -/
def shellBudget (d : ℕ) := 2 * (3 * shellFactor d)^d

theorem residue_sum (h : n ≤ 4 * (d+1) * 2^j) :
    ∑ m ∈ rest n d, residue j m ≤ shellBudget d * (n:ℝ)^2 := by
  have hm : ∀ m ∈ rest n d, maxNorm n m ∈ Ico 1 (n+1) := fun m h0 =>
    mem_Ico.mpr ⟨maxNorm_pos_of_ne_zero (mem_erase.mp h0).1,Nat.lt_succ_of_le (maxNorm_le_n m)⟩
  rw [← sum_fiberwise_of_maps_to hm]
  have hu := sum_le_sum (s := Ico 1 (n+1)) (fun r hr =>
    skin_bound (d := d) h (mem_Ico.mp hr).1)
  rw [← mul_sum] at hu
  refine hu.trans ?_
  refine (mul_le_mul_of_nonneg_left (inv_sq_sum n) (by unfold shellFactor;positivity)).trans ?_
  exact le_of_eq (by unfold shellBudget;ring)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
