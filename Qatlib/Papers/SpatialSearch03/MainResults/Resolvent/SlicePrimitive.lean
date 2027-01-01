/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarConstant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# An elementary antiderivative for the regularized row kernel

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

/-- The regularized antiderivative extends continuously to x = 0. -/
def slicePrimitive (x : ℝ) :=
  planarRate * (log (π*sinc (π*x)) + log (1-x) -
    log (Real.sqrt (1 + sin (π*x)^2) + cos (π*x)))

theorem half_cosine {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    0 ≤ cos (π*x) := by
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [hx.1,hx.2,pi_pos]

theorem slicePrimitive_continuous : ContinuousOn slicePrimitive (Set.Icc 0 (1/2)) := by
  intro x hx
  have hp : 0 < sinc (π*x) := by
    apply Real.sinc_pos
    rw [abs_of_nonneg (mul_nonneg pi_pos.le hx.1)]
    nlinarith [hx.2,pi_pos]
  have hu : 0 < 1 - x := by linarith [hx.2]
  have hc := half_cosine hx
  have hs : ContinuousAt (fun y => sinc (π*y)) x := continuous_sinc.continuousAt.comp
    (by fun_prop : ContinuousAt (fun y : ℝ => π*y) x)
  apply ContinuousAt.continuousWithinAt
  unfold slicePrimitive
  fun_prop (disch:=positivity)

theorem slicePrimitive_inside {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) (1/2)) :
    slicePrimitive x = planarRate * (log (sin (π*x)) - log x + log (1-x) -
      log (Real.sqrt (1 + sin (π*x)^2) + cos (π*x))) := by
  have hp := sine_inside hx.1 (by linarith [hx.2])
  rw [slicePrimitive,sinc_of_ne_zero (mul_pos pi_pos hx.1).ne',
    show π * (sin (π*x)/(π*x)) = sin (π*x) / x by field_simp,
    log_div hp.ne' hx.1.ne']

theorem kernel_ratio {s c r : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hr : 0 < r)
    (h1 : r^2 = 1 + s^2) (h2 : s^2 + c^2 = 1) :
    c*π/s - (2*s*(c*π)/(2*r) + -s*π)/(r+c) = π/(s*r) := by
  have h : 0 < r+c := by positivity
  field_simp
  linear_combination c * h1 + r * h2

theorem slicePrimitive_derivative {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) (1/2)) :
    HasDerivAt slicePrimitive (sliceRegular x) x := by
  have h0 := hx.1
  have h1 : x < 1 := by linarith [hx.2]
  have hs := sine_inside h0 h1
  have hc := half_cosine (Set.Ioo_subset_Icc_self hx)
  have hv : 0 < 1-x := by linarith
  have hπ : HasDerivAt (fun y : ℝ => π*y) π x := by
    simpa using (hasDerivAt_id' x).const_mul π
  have hr := (((hπ.sin.pow 2).const_add 1).sqrt (by simp only [Pi.pow_apply]; positivity)).add hπ.cos
  have hl := ((((hπ.sin.log hs.ne').sub (Real.hasDerivAt_log h0.ne')).add
    (((hasDerivAt_id' x).const_sub 1).log hv.ne')).sub (hr.log (by simp only [Pi.add_apply,Pi.pow_apply]; positivity))).const_mul planarRate
  have hk := kernel_ratio hs hc (by positivity : 0 < Real.sqrt (1+sin (π*x)^2))
    (Real.sq_sqrt (by positivity)) (Real.sin_sq_add_cos_sq _)
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun y => planarRate *
    (log (sin (π*y)) - log y + log (1-y) - log (Real.sqrt (1+sin (π*y)^2) + cos (π*y)))) ?_
    (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y h;exact slicePrimitive_inside h)
  convert hl using 1
  rw [sliceRegular,ite_eq_right (not_or.mpr ⟨h0.ne',h1.ne⟩),sliceWeight,rowWeight,planarRate]
  norm_num
  linear_combination - (4*π)⁻¹ * hk - (4*sin (π*x)*Real.sqrt (1+sin (π*x)^2))⁻¹ *
    (mul_inv_cancel₀ pi_pos.ne')

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
