/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.FourierPath
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Ground
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Locating the instantaneous profile at the bottom of the full spectrum

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix Qatlib.Foundations.PureStateMath.BornBridge

/-- The eigenstate has unit Euclidean norm on the vertex register. -/
theorem ground_norm (w : V n d) (y : ℝ) : ‖toEuclidean_fromVec (ground w y)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [ground,synthesis_norm_sq,profile_sum_sq,one_pow]

/-- The negative energy of the profile solves the exact secular equation,
including the localized endpoint with zero hopping. -/
theorem depth_secular (n d : ℕ) [NeZero n] (y : ℝ) :
    ThetaSums.secular (coupling n d y) n d (-depth n d y) = 1 := by
  have hd := depth_pos n d y
  have he (m : V n d) : (coupling n d y*energy m - -depth n d y)⁻¹ =
      kernel m y / depth n d y := by
    rw [coupling,sub_neg_eq_add,show y^2*depth n d y*energy m+depth n d y =
      (1+y^2*energy m)*depth n d y by ring,kernel,mul_inv,div_eq_mul_inv]
  change ((n:ℝ)^d)⁻¹ * ∑ m : V n d, (coupling n d y*energy m - -depth n d y)⁻¹ = _
  simp_rw [he]
  rw [← sum_div,← mul_div_assoc,← div_eq_inv_mul,← depth,div_self hd.ne']

/-- No spectral level of the actual marked matrix lies below the profile
energy. The comparison applies also at the final time. -/
theorem depth_bottom (w : V n d) (y : ℝ) (i : V n d) :
    -depth n d y ≤ level (coupling n d y) w i := by
  let γ := coupling n d y
  have hg : 0 ≤ γ := mul_nonneg (sq_nonneg _) (depth_pos n d y).le
  by_contra! he
  have hx : level γ w i < -depth n d y := he
  have hm (m : V n d) : 0 ≤ γ*energy m := mul_nonneg hg (energy_nonneg m)
  have hi : level γ w i < 0 := hx.trans (neg_neg_of_pos (depth_pos n d y))
  have hr := level_root γ w i fun m => ne_of_gt (hi.trans_le (hm m))
  have hl : ThetaSums.secular γ n d (level γ w i) <
      ThetaSums.secular γ n d (-depth n d y) := by
    apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (volume_pos n d))
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro m _
    exact inv_lt_inv₀ (by change 0 < γ*energy m - level γ w i;linarith [hm m])
      (by change 0 < γ*energy m - -depth n d y;linarith [hm m,depth_pos n d y]) |>.mpr
        (by linarith)
  rw [hr,show ThetaSums.secular γ n d (-depth n d y) = 1 from depth_secular n d y] at hl
  exact lt_irrefl _ hl

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
