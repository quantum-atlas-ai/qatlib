/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A two-energy test for the first-order expansion (113)

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

/-- The first correction in (113), with the normalization used by the
article and with side length k+1. The constant b represents A + a. -/
def planarProfile (b x : ℝ) (k : ℕ) :=
  planarRate * planarLog (k+1) *
    (secular (planarCoupling b (k+1)) (k+1) 2 (printedEnergy x (k+1)) - 1)

/-- Taking a difference cancels the entire unknown additive part of S₁,₂. -/
theorem planar_difference (b : ℝ) {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    Tendsto (fun k => planarProfile b x k - planarProfile b y k) atTop
      (𝓝 (limitResponse 2 (2*x) - limitResponse 2 (2*y))) := by
  have hr := (planarRatio_limit b).comp (tendsto_add_atTop_nat 1)
  have ht := hr.mul ((printed_correction b hx).sub (printed_correction b hy))
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [((planarCoupling_limit b).comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_gt_atTop 0)] with k hk
  have hp : 0 < planarCoupling b (k+1) := hk
  simp only [Function.comp_apply,planarProfile,planarRatio]
  field_simp
  ring

theorem planar_shift_bounds {x : ℝ} (hx : x < 0) :
    9*x ≤ ∑' m : Frequency 2, shiftTerm x (frequencySq m)⁻¹ ∧
    (∑' m : Frequency 2, shiftTerm x (frequencySq m)⁻¹) ≤ 0 := by
  have hd : 2 ≤ (3:ℕ) := by decide
  have hu := inverseFourth_total hd
  norm_num [fourthTail] at hu
  have hl := ((inverseFourth_summable hd).mul_left x).tsum_le_tsum
    (fun m => (shiftTerm_bounds hx.le (inv_nonneg.mpr (frequencySq_nonneg m))).1)
    (shiftTerm_summable hd hx.le)
  rw [tsum_mul_left] at hl
  refine ⟨le_trans ?_ hl,tsum_nonpos (fun m =>
    (shiftTerm_bounds hx.le (inv_nonneg.mpr (frequencySq_nonneg m))).2)⟩
  rw [mul_comm (9:ℝ)]
  exact mul_le_mul_of_nonpos_left hu hx.le

/-- The two predicted differences are genuinely distinct. The zero mode
alone provides enough separation even after bounding the entire tail. -/
theorem planar_difference_strict :
    limitResponse 2 (2*(-1/16)) - limitResponse 2 (2*(-1/8)) <
      limitResponse 2 (-1/16) - limitResponse 2 (-1/8) := by
  have ha := shift_sum_mono (by decide : 2 ≤ (3:ℕ))
    (by norm_num : (-1:ℝ)/8 ≤ -1/16) (by norm_num)
  have hb := (planar_shift_bounds (by norm_num : (-1:ℝ)/8 < 0)).2
  have hc := (planar_shift_bounds (by norm_num : (-1:ℝ)/4 < 0)).1
  rw [show (2:ℝ)*(-1/16) = -1/8 by norm_num,show (2:ℝ)*(-1/8) = -1/4 by norm_num]
  unfold limitResponse modeResponse
  dsimp only
  rw [div_sub_div_same,div_sub_div_same]
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith

/-- No choice of A or a makes the first correction in (113) valid at
both of these negative arguments with the energy convention (112). -/
theorem printed_planar_pair_false (A a : ℝ) :
    ¬ (Tendsto (planarProfile (A+a) (-1/16)) atTop (𝓝 (limitResponse 2 (-1/16) - a)) ∧
       Tendsto (planarProfile (A+a) (-1/8)) atTop (𝓝 (limitResponse 2 (-1/8) - a))) := by
  rintro ⟨h1,h2⟩
  have he := tendsto_nhds_unique (planar_difference (A+a)
    (by norm_num : (-1:ℝ)/16 < 0) (by norm_num : (-1:ℝ)/8 < 0)) (h1.sub h2)
  linarith [planar_difference_strict]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
