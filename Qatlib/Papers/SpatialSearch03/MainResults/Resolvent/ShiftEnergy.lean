/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FineCoercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Coordinate estimates for fine-grid energy increments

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

/-- One spatial direction at the scale of the coarse grid.
The input is in half units of the coarse frequency. -/
def componentEnergy (n : ℕ) (u : ℝ) :=
  2 * (n:ℝ)^2 * (1 - cos (π*u / n))

theorem component_coarse (n : ℕ) (m : Frequency d) :
    scaledEnergy n m = ∑ i, componentEnergy n (2*(m i : ℝ)) := by
  rw [scaledEnergy_angle,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [componentEnergy,show π*(2*(m i:ℝ)) = 2*π*(m i:ℝ) by ring]
  ring

theorem component_fine (n : ℕ) (m : Frequency d) (p : HalfPair d) :
    fineEnergy n m p = ∑ i, componentEnergy n (2*(m i:ℝ) + halfStep p i) := by
  rw [fineEnergy,scaledEnergy_angle,mul_sum,mul_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [componentEnergy,fineIndex]
  push_cast
  rw [show 2*π*(2*(m i:ℝ) + halfStep p i)/(2*(n:ℝ)) =
    π*(2*(m i:ℝ) + halfStep p i)/n by ring]
  ring

theorem cosine_increment (a b : ℝ) :
    |cos a - cos (a+b)| ≤ b^2/2 + |a| * |b| := by
  have hh : |1-cos b| ≤ b^2/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one b))]
    linarith [one_sub_sq_div_two_le_cos (x:=b)]
  rw [cos_add,show cos a - (cos a * cos b - sin a * sin b) =
    cos a * (1-cos b) + sin a * sin b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_mul (abs_cos_le_one _) hh (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)) (mul_le_mul abs_sin_le_abs abs_sin_le_abs (abs_nonneg _) (abs_nonneg _))

theorem cosine_pair (a b : ℝ) :
    |2*cos a - cos (a+b) - cos (a-b)| ≤ b^2 := by
  rw [cos_add,cos_sub,show 2*cos a - (cos a * cos b - sin a * sin b) -
    (cos a * cos b + sin a * sin b) = cos a * (2*(1-cos b)) by ring,abs_mul,
    abs_of_nonneg (show 0 ≤ 2*(1-cos b) by linarith [cos_le_one b])]
  exact (mul_le_mul_of_nonneg_right (abs_cos_le_one a)
    (show 0 ≤ 2*(1-cos b) by linarith [cos_le_one b])).trans
    (by linarith [one_sub_sq_div_two_le_cos (x:=b)])

theorem component_change (hn : 0 < n) (u : ℝ) {v : ℝ} (hv : |v| ≤ 1) :
    |componentEnergy n (u+v) - componentEnergy n u| ≤ π^2 * (1 + 2*|u|) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : |π*v/n| ≤ π/n := by
    rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (by nlinarith [pi_pos]) hp.le
  have he := (cosine_increment (π*u/n) (π*v/n)).trans
    (add_le_add (div_le_div_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_of_pos
      (show 0 < π/(n:ℝ) by positivity)])) (by norm_num))
      (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos hp] at he
  unfold componentEnergy
  rw [mul_add,add_div,← mul_sub,show 1 - cos (π*u/n + π*v/n) - (1-cos (π*u/n)) =
    cos (π*u/n) - cos (π*u/n + π*v/n) by ring,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ 2*(n:ℝ)^2)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  field_simp

theorem component_pair (hn : 0 < n) (u : ℝ) {v : ℝ} (hv : |v| ≤ 1) :
    |componentEnergy n (u+v) + componentEnergy n (u-v) - 2*componentEnergy n u| ≤
      2 * π^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : componentEnergy n (u+v) + componentEnergy n (u-v) - 2*componentEnergy n u =
      2*(n:ℝ)^2 * (2*cos (π*u/n) - cos (π*u/n+π*v/n) - cos (π*u/n-π*v/n)) := by
    simp only [componentEnergy,mul_add,mul_sub,add_div,sub_div]
    ring
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ 2*(n:ℝ)^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left (cosine_pair _ _) (by positivity)).trans ?_
  have hv' : v^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hv' (sq_nonneg π)]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
