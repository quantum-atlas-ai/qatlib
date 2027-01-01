/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.GridDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A summable bound for the paired reciprocal increments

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

theorem reciprocal_pair_bound {e u v q B C : ℝ}
    (hq : 0 < q) (he : q ≤ e) (hu : q ≤ u) (hv : q ≤ v)
    (h1 : (u-e)^2 ≤ B^2*q) (h2 : (v-e)^2 ≤ B^2*q)
    (h3 : |u + v - 2*e| ≤ 2*C) :
    |(u⁻¹ + v⁻¹)/2 - e⁻¹| ≤ (C + B^2) * (q⁻¹)^2 := by
  have hp := hq.trans_le he
  have hp' := hq.trans_le hu
  have hp'' := hq.trans_le hv
  have a : (u-e)^2 / u ≤ B^2 :=
    (div_le_iff₀ hp').mpr (h1.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg B)))
  have b : (v-e)^2 / v ≤ B^2 :=
    (div_le_iff₀ hp'').mpr (h2.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg B)))
  have ha : 0 ≤ (u-e)^2 / u := by positivity
  have hb : 0 ≤ (v-e)^2 / v := by positivity
  have hh : 2 * e^2 * ((u⁻¹ + v⁻¹)/2 - e⁻¹) =
      -(u + v - 2*e) + (u-e)^2 / u + (v-e)^2 / v := by
    field_simp
    ring
  have ht : 2 * e^2 * |(u⁻¹ + v⁻¹)/2 - e⁻¹| ≤ 2*(C+B^2) := by
    rw [← abs_of_pos (show 0 < 2*e^2 by positivity),← abs_mul,hh,abs_le]
    obtain ⟨hl,hr⟩ := abs_le.mp h3
    constructor <;> linarith [sq_nonneg B]
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hh' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le he 2)
    (abs_nonneg ((u⁻¹ + v⁻¹)/2 - e⁻¹))
  linarith

/-- Uniform domination away from the origin. -/
theorem pairedGap_bound (hn : 2 ≤ n) {m : Frequency d} (hm : inZone n m)
    (hz : m ≠ 0) (p : HalfPair d) :
    |pairedGap n m p| ≤ (d*π^2 + (5*d*π^2)^2) * inverseFourth m := by
  have hp : 0 < n := by omega
  have hq := zero_lt_one.trans_le (frequencySq_one hz)
  refine reciprocal_pair_bound hq ?_ ?_ ?_ (fine_difference_sq hp hz p)
    (fine_difference_sq hp hz p.swap) ?_
  · linarith [(scaledEnergy_bounds hp hm).1]
  · linarith [fineEnergy_lower hn hm p]
  · linarith [fineEnergy_lower hn hm p.swap]
  · linarith [fine_second_difference hp m p]

/-- A refined origin is either the zero displacement or a nonzero grid
point in the interior of the doubled zone. -/
theorem fineEnergy_origin (hn : 2 ≤ n) (p : HalfPair d) :
    0 ≤ (fineEnergy n 0 p)⁻¹ ∧ (fineEnergy n 0 p)⁻¹ ≤ 1 := by
  unfold fineEnergy
  by_cases h : fineIndex 0 p = 0
  · simp [h,scaledEnergy_zero]
  have hm : inZone (2*n) (fineIndex 0 p) := by
    intro i
    have := abs_le.mp (halfStep_le p i)
    simp only [fineIndex,Pi.zero_apply,mul_zero,zero_add,Set.mem_Ioc]
    constructor <;> omega
  have hu := (scaledEnergy_bounds (show 0 < 2*n by omega) hm).1
  have hl : 1 ≤ scaledEnergy (2*n) (fineIndex 0 p) / 4 := by linarith [frequencySq_one h]
  exact ⟨inv_nonneg.mpr (zero_le_one.trans hl),inv_le_one_of_one_le₀ hl⟩

theorem pairedGap_origin (hn : 2 ≤ n) (p : HalfPair d) : |pairedGap n 0 p| ≤ 1 := by
  rw [pairedGap,scaledEnergy_zero,_root_.inv_zero,sub_zero,abs_le]
  obtain ⟨h1,h2⟩ := fineEnergy_origin hn p
  obtain ⟨h3,h4⟩ := fineEnergy_origin hn p.swap
  constructor <;> linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
