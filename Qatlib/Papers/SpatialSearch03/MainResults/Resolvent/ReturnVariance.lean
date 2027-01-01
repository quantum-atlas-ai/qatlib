/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Controlling the angular variance close to the extremal level sets

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Variance among the d cosines at a fixed point of the torus. -/
def walkVariance (z : Torus d) : ℝ :=
  (∑ i, cosinePair i z ^ 2) / (4*d) - walkSquare z

/-- The variance is a continuous function of the angles. -/
theorem walkVariance_continuous (d : ℕ) : Continuous (walkVariance (d:=d)) :=
  ((continuous_finsetSum _ (fun i _ => (cosinePair_continuous i).pow 2)).div_const _).sub
    (walkSquare_continuous d)

variable [NeZero d]

/-- Express the unnormalized sum using the mean symbol. -/
theorem pair_sum (z : Torus d) : ∑ i, cosinePair i z = 2*d*walkSymbol z := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [walkSymbol,axisSum,mul_div_cancel₀ _ (by positivity)]

/-- The mean-square error at a centre splits into variance and squared bias. -/
theorem variance_center (z : Torus d) (b : ℝ) :
    ∑ i, (2*b - cosinePair i z)^2 =
      4*d*(walkVariance z + (b - walkSymbol z)^2) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,pair_sum,walkVariance,walkSquare]
  field_simp
  ring

/-- The variance is always nonnegative. -/
theorem walkVariance_nonneg (z : Torus d) : 0 ≤ walkVariance z := by
  have h := variance_center z (walkSymbol z)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  exact nonneg_of_mul_nonneg_right (h ▸ sum_nonneg (fun i _ => sq_nonneg _) :
    0 ≤ 4*d*walkVariance z) (by positivity)

/-- Choosing a common endpoint as centre bounds the variance in terms
of the distance to that endpoint. -/
theorem variance_side (z : Torus d) {b : ℝ} (hb : |b| = 1) :
    walkVariance z ≤ ((d:ℝ)-1)*(b-walkSymbol z)^2 := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have h : (∑ i, (2*b-cosinePair i z)^2) ≤ (∑ i, (2*b-cosinePair i z))^2 := by
    rcases eq_or_eq_neg_of_abs_eq hb with rfl|rfl
    · apply sum_sq_le_sq_sum_of_nonneg
      intro i _
      unfold cosinePair
      linarith [(abs_le.mp (point_range (z i))).2]
    · have hx := sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=fun i => -(2*(-1)-cosinePair i z))
        (by intro i _;unfold cosinePair;linarith [(abs_le.mp (point_range (z i))).1])
      simpa only [neg_sq,sum_neg_distrib] using hx
  rw [variance_center,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pair_sum] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(d:ℝ))
  linarith

/-- In the second-difference estimate, one squared power absorbs the
distance to the nearer endpoint. This yields the factor one quarter. -/
theorem variance_weight (z : Torus d) :
    walkSquare z * walkVariance z ≤ ((d:ℝ)-1)/4 * (1-walkSquare z)^2 := by
  have h : walkVariance z ≤ ((d:ℝ)-1)*(1-|walkSymbol z|)^2 := by
    rcases le_total 0 (walkSymbol z) with hl|hl
    · rw [abs_of_nonneg hl]
      exact variance_side z (by norm_num : |(1:ℝ)| = 1)
    · rw [abs_of_nonpos hl,show 1 - -walkSymbol z = -((-1)-walkSymbol z) by ring,neg_sq]
      exact variance_side z (by norm_num : |(-1:ℝ)| = 1)
  have hx := walkSymbol_range z
  have hh : 2 * |walkSymbol z| * (1 - |walkSymbol z|) ≤ 1 - walkSquare z := by
    rw [walkSquare,← sq_abs]
    nlinarith [sq_nonneg (1 - |walkSymbol z|)]
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hu := pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hx)) hh 2
  refine (mul_le_mul_of_nonneg_left h (walkSquare_range z).1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ ((d:ℝ)-1)/4))
  rw [walkSquare,← sq_abs]
  exact le_of_eq (by ring)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
