/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FourthTail
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The convergent constants in (39) and numerical discrepancies in (40)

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


/-- Equation (39) with j = 2. The omitted origin contributes zero. -/
def secondConstant (d : ℕ) : ℝ :=
  (∑' m : Frequency d, inverseFourth m) / (2 * Real.pi)^4

/-- A certified interval from any finite cube. The second endpoint includes
all remaining frequencies, with no numerical integration. -/
theorem secondConstant_interval (hd : d ≤ 3) (hr : 0 < r) :
    secondConstant d ∈ Set.Icc
      ((∑ m ∈ integerCube d r, inverseFourth m) / (2 * Real.pi)^4)
      (((∑ m ∈ integerCube d r, inverseFourth m) + fourthTail d r) / (2 * Real.pi)^4) := by
  have hl := (inverseFourth_summable hd).sum_le_tsum (integerCube d r)
    (fun m _ => inverseFourth_nonneg m)
  have hu := (inverseFourth_summable hd).tsum_le_of_sum_le (fourth_finite_bound hd hr)
  exact ⟨div_le_div_of_nonneg_right hl (by positivity),div_le_div_of_nonneg_right hu
    (by positivity)⟩

theorem secondConstant_pos (hd : d ≤ 3) (hp : 0 < d) : 0 < secondConstant d := by
  let m : Frequency d := fun _ => 1
  have hm : m ≠ 0 := by
    intro h
    have hh := congrFun h ⟨0,hp⟩
    simp [m] at hh
  have hl := (inverseFourth_summable hd).sum_le_tsum {m} (fun i _ => inverseFourth_nonneg i)
  rw [sum_singleton] at hl
  have h : 0 < frequencySq m := zero_lt_one.trans_le (frequencySq_one hm)
  exact div_pos (lt_of_lt_of_le (by unfold inverseFourth; positivity) hl) (by positivity)

/-- The bound in dimension two is already below the lower rounding endpoint
of the value 0.00664 printed in (40). -/
theorem planar_constant_bound : secondConstant 2 < 0.0058 := by
  have h := inverseFourth_total (d:=2) (by decide)
  norm_num [fourthTail] at h
  have hp := pow_lt_pow_left₀ (mul_lt_mul_of_pos_left Real.pi_gt_d2
    (by norm_num : (0:ℝ)<2)) (by norm_num) (by decide : (4:ℕ)≠0)
  rw [secondConstant,div_lt_iff₀ (by positivity)]
  linarith

/-- Likewise the dimension-three value is strictly below the rounding
interval of the printed 0.0265. -/
theorem cubic_constant_bound : secondConstant 3 < 0.0239 := by
  have h := inverseFourth_total (d:=3) (by decide)
  norm_num [fourthTail] at h
  have hp := pow_lt_pow_left₀ (mul_lt_mul_of_pos_left Real.pi_gt_d2
    (by norm_num : (0:ℝ)<2)) (by norm_num) (by decide : (4:ℕ)≠0)
  rw [secondConstant,div_lt_iff₀ (by positivity)]
  linarith

/-- Neither reported decimal in (40) is within half a unit of its last place. -/
theorem second_constants_rounding :
    0.000005 < |secondConstant 2 - 0.00664| ∧
    0.00005 < |secondConstant 3 - 0.0265| := by
  constructor
  · exact lt_of_lt_of_le (by linarith [planar_constant_bound])
      (neg_le_abs (secondConstant 2 - 0.00664))
  · exact lt_of_lt_of_le (by linarith [cubic_constant_bound])
      (neg_le_abs (secondConstant 3 - 0.0265))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
