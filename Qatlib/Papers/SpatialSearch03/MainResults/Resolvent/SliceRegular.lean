/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.EndpointFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Twice differentiable regular part of the planar row sum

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

/-- Remove both endpoint poles, with the limiting value inserted at
each endpoint. -/
def sliceRegular (x : ℝ) :=
  if x = 0 ∨ x = 1 then -planarRate
  else sliceWeight x - planarRate * (x⁻¹ + (1-x)⁻¹)

theorem sliceRegular_zero : sliceRegular 0 = -planarRate := by simp [sliceRegular]

theorem sliceRegular_one : sliceRegular 1 = -planarRate := by simp [sliceRegular]

theorem slice_symmetric (x : ℝ) : sin (π*(1-x)) = sin (π*x) := by
  rw [mul_sub,mul_one,sin_pi_sub]

theorem sliceRegular_symmetric (x : ℝ) : sliceRegular (1-x) = sliceRegular x := by
  simp only [sliceRegular,sliceWeight,slice_symmetric,sub_sub_cancel]
  have h : 1-x = 0 ∨ 1-x = 1 ↔ x = 0 ∨ x = 1 := by
    constructor <;> rintro (he|he)
    · right;linarith
    · left;linarith
    · right;linarith
    · left;linarith
  simp only [h,add_comm ((1-x)⁻¹)]

theorem sliceRegular_local {x : ℝ} (hx : x ≠ 1) :
    sliceRegular x = planarRate * (dslope endpointFactor 0 x - (1-x)⁻¹) := by
  by_cases hz : x = 0
  · rw [hz,sliceRegular_zero,dslope_same,endpointFactor_deriv]
    ring
  rw [sliceRegular,ite_eq_right (not_or.mpr ⟨hz,hx⟩),dslope_of_ne _ hz,slope_def_field,
    endpointFactor_weight hz,endpointFactor_zero,sub_zero,planarRate]
  field_simp
  ring

theorem sliceRegular_smooth_zero : ContDiffAt ℝ 2 sliceRegular 0 := by
  have h : ContDiffAt ℝ 2 (fun x : ℝ => planarRate *
      (dslope endpointFactor 0 x - (1-x)⁻¹)) 0 := by
    have hd := (analytic_dslope_zero endpointFactor_analytic).contDiffAt (n:=2)
    fun_prop (disch:=norm_num)
  apply h.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)] with x hx
  exact sliceRegular_local hx.ne

theorem sliceRegular_smooth_one : ContDiffAt ℝ 2 sliceRegular 1 := by
  have h : ContDiffAt ℝ 2 (fun x : ℝ => 1-x) 1 := by fun_prop
  have he := (show ContDiffAt ℝ 2 sliceRegular (1-1) by
    rw [sub_self];exact sliceRegular_smooth_zero).comp 1 h
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun x => (sliceRegular_symmetric x).symm)

theorem sliceRegular_smooth : ContDiffOn ℝ 2 sliceRegular (Set.Icc 0 1) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  rcases eq_or_lt_of_le hx.1 with h0|h0
  · subst x;exact sliceRegular_smooth_zero
  rcases eq_or_lt_of_le hx.2 with h1|h1
  · subst x;exact sliceRegular_smooth_one
  have hp := sine_inside h0 h1
  have hu : 0 < 1 - x := by linarith
  have h : ContDiffAt ℝ 2 (fun u : ℝ => sliceWeight u -
      planarRate * (u⁻¹ + (1-u)⁻¹)) x := by
    unfold sliceWeight rowWeight
    fun_prop (disch:=positivity)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h0 h1] with y hy
  exact ite_eq_right (not_or.mpr ⟨hy.1.ne',hy.2.ne⟩)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
