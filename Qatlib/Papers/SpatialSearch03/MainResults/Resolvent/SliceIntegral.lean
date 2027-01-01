/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SlicePrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An exact logarithmic and exponentially convergent formula for the planar constant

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

open Real MeasureTheory

theorem slicePrimitive_zero :
    slicePrimitive 0 = planarRate * (log π - log 2) := by
  simp [slicePrimitive,show (1:ℝ)+1=2 by norm_num]

theorem slicePrimitive_half :
    slicePrimitive (1/2) = -(planarRate * (log 2 / 2)) := by
  have hp : π/2 ≠ 0 := by positivity
  rw [slicePrimitive,mul_one_div,sinc_of_ne_zero hp,sin_pi_div_two,cos_pi_div_two,
    show π * (1/(π/2)) = 2 by field_simp,show (1:ℝ)-1/2 = 1/2 by norm_num,
    log_div (by norm_num) (by norm_num),log_one,one_pow,add_zero,
    show (1:ℝ)+1=2 by norm_num,log_sqrt (by norm_num)]
  ring

theorem slice_integrable {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable sliceRegular MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact sliceRegular_smooth.continuousOn.mono (Set.Icc_subset_Icc ha hb)

theorem sliceIntegral_exact : sliceIntegral = (log 2/2 - log π)/(2*π) := by
  have h1 : (0:ℝ) ≤ 1/2 := by norm_num
  have h2 : (1:ℝ)/2 ≤ 1 := by norm_num
  have hl := slice_integrable le_rfl h2 h1
  have hr := slice_integrable h1 le_rfl h2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1
    slicePrimitive_continuous (fun _ hx => slicePrimitive_derivative hx) hl
  have hs := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1/2) sliceRegular 1
  simp only [sliceRegular_symmetric,sub_zero,show (1:ℝ)-1/2 = 1/2 by norm_num] at hs
  rw [sliceIntegral,← intervalIntegral.integral_add_adjacent_intervals hl hr,← hs,he,
    slicePrimitive_half,slicePrimitive_zero,planarRate]
  ring

/-- A rapidly convergent formula for the coefficient A in (42). In Lean the
k = 0 term of the series is zero, so the first contributing index is k = 1. -/
theorem planarAdditive_explicit :
    planarAdditive =
      1/12 + (eulerMascheroniConstant + log 2/2 - log π)/(2*π) +
        ∑' k : ℕ, (π*k)⁻¹ * (exp (2*(π*k))-1)⁻¹ := by
  rw [planarAdditive_formula,sliceIntegral_exact]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
