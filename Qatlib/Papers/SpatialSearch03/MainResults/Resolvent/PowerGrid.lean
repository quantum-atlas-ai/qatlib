/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerResidue
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Approximation of the inverse-power mean on a finite torus

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

variable {j : ℕ}

/-- The common comparison constant is at least one. -/
theorem powerBudget_ge (d p : ℕ) : 1 ≤ powerBudget d p := by
  unfold powerBudget powerFactor
  exact le_add_of_nonneg_right (by positivity)

/-- Multiplying the mean by the volume recovers the finite sum. -/
theorem power_sum (n d p : ℕ) [NeZero n] :
    ∑ v ∈ rest n d, (energy v)⁻¹ ^ p = (n:ℝ)^d * latticePower n d p := by
  rw [latticePower,mul_div_cancel₀ _ (volume_pos n d).ne']

variable [NeZero n] [NeZero d]

/-- For an alias-free power the error from the origin alone bounds the
possible excess of the regularized mean over the singular grid. -/
theorem power_grid_upper (hp : 0 < p) (hd : 2*p ≤ d) (h : 2^j*(d*p) < n) :
    (n:ℝ)^(d-2*p) * (powerMean d p j - latticePower n d p) ≤ 1 := by
  have hk : 2^j ≤ n := (Nat.le_mul_of_pos_right _ (Nat.mul_pos (NeZero.pos d) hp)).trans h.le
  have hw : ((2:ℝ)^j)^2 ≤ (n:ℝ)^2 := by gcongr;exact_mod_cast hk
  have hz := pow_le_pow_left₀ (smooth_nonneg j (point (0 : V n d)))
    ((smooth_cap _ _).trans hw) p
  rw [← pow_mul] at hz
  have hh := sum_le_sum (s:=rest n d) fun m hm =>
    pow_le_pow_left₀ (smooth_nonneg _ _) (smooth_le_inv hm j) p
  rw [power_sum] at hh
  apply le_of_mul_le_mul_left _ (volume_pos n (2*p))
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hd,mul_one,mul_sub,powerMean_split h]
  linarith

/-- The reverse error is the sum of the losses on the nonzero modes,
less the nonnegative value contributed by the regularized origin. -/
theorem power_grid_lower (hp : 0 < p) (hd : 2*p ≤ d) (h : 2^j*(d*p) < n)
    (hu : n ≤ cutoff (d*p) j) :
    (n:ℝ)^(d-2*p) * (latticePower n d p - powerMean d p j) ≤ powerBudget d p - 1 := by
  have he := power_residue hp hu
  rw [sum_sub_distrib,power_sum] at he
  apply le_of_mul_le_mul_left _ (volume_pos n (2*p))
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hd,mul_sub,powerMean_split h]
  linarith [pow_nonneg (smooth_nonneg j (point (0 : V n d))) p]

/-- Two-sided finite error, valid also at the critical dimension. -/
theorem power_grid_error (hp : 0 < p) (hd : 2*p ≤ d) (h : 2^j*(d*p) < n)
    (hu : n ≤ cutoff (d*p) j) :
    (n:ℝ)^(d-2*p) * |latticePower n d p - powerMean d p j| ≤ powerBudget d p := by
  have h0 : 0 ≤ (n:ℝ)^(d-2*p) := by positivity
  rw [← abs_of_nonneg h0,← abs_mul,abs_le]
  constructor <;> linarith [powerBudget_ge d p,power_grid_upper hp hd h,power_grid_lower hp hd h hu]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
