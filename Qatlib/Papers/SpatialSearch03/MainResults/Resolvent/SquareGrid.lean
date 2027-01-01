/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SquareMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The dyadic finite-size error for the inverse-square sum

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


variable [NeZero n] [NeZero d]

/-- The finite positive-frequency sum is the volume times S₂,d. -/
theorem second_sum (n d : ℕ) [NeZero n] :
    ∑ m ∈ rest n d, (energy m)⁻¹ ^ 2 = (n:ℝ)^d * latSum2 n d :=
  (width_sq n d).symm.trans (width_sq_volume n d)

/-- Separate the origin before comparing the regularized and singular averages. -/
theorem square_split (h : 2^j*d*2 < n) :
    (n:ℝ)^d * squareMean d j =
      smooth j (point (0 : V n d)) ^ 2 + ∑ m ∈ rest n d, smooth j (point m) ^ 2 := by
  rw [square_exact h,mul_inv_cancel_left₀ (volume_pos n d).ne',
    ← add_sum_erase _ _ (mem_univ 0),rest]

/-- The origin is the only possible excess in the regularized square sum. -/
theorem square_grid_upper (hd : 4 ≤ d) (h : 2^j*d*2 < n) :
    (n:ℝ)^(d-4) * (squareMean d j - latSum2 n d) ≤ 1 := by
  have hk : 2^j ≤ n := le_trans (Nat.le_mul_of_pos_right _ (NeZero.pos d))
    ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans h.le)
  have hp : ((2:ℝ)^j)^2 ≤ (n:ℝ)^2 := by gcongr;exact_mod_cast hk
  have hz := pow_le_pow_left₀ (smooth_nonneg j (point (0 : V n d)))
    ((smooth_cap _ _).trans hp) 2
  rw [← pow_mul,show (2:ℕ)*2=4 by decide] at hz
  have hh := sum_le_sum (s:=rest n d) fun m hm =>
    pow_le_pow_left₀ (smooth_nonneg _ _) (smooth_le_inv hm j) 2
  rw [second_sum] at hh
  apply le_of_mul_le_mul_left _ (volume_pos n 4)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hd,mul_one,mul_sub,square_split h]
  linarith

/-- A per-mode estimate converts first-moment residuals to second-moment
residuals, losing at most one inverse gap. -/
theorem square_residue {m : V n d} (hm : m ∈ rest n d) (j : ℕ) :
    (energy m)⁻¹ ^ 2 - smooth j (point m)^2 ≤ 2*(n:ℝ)^2 * residue j m := by
  have hn := (mem_erase.mp hm).1
  have hh := inv_dispersion_le (NeZero.pos n) hn
  have hl : (1:ℝ) ≤ maxNorm n m := by exact_mod_cast maxNorm_pos_of_ne_zero hn
  have he : (energy m)⁻¹ ≤ (n:ℝ)^2 := by
    refine hh.trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
  have h := smooth_le_inv hm j
  rw [sq_sub_sq,residue]
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h)

/-- The square-sum error is bounded by twice the first-moment residual
budget on the same dyadic range. -/
theorem square_grid_lower (hd : 4 ≤ d) (h : 2^j*d*2 < n) (hu : n ≤ cutoff d j) :
    (n:ℝ)^(d-4) * (latSum2 n d - squareMean d j) ≤ 2 * shellBudget d := by
  have he := sum_le_sum (s:=rest n d) (fun _ hm => square_residue hm j)
  rw [sum_sub_distrib,second_sum,← mul_sum] at he
  have hs := he.trans (mul_le_mul_of_nonneg_left (residue_sum (d:=d) (j:=j) hu)
    (by positivity))
  apply le_of_mul_le_mul_left _ (volume_pos n 4)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hd,mul_sub,square_split h]
  linarith [sq_nonneg (smooth j (point (0 : V n d)))]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
