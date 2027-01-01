/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarRows
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Removing the endpoint singularities of the planar row kernel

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

/-- An analytic function divided by its centered factor, with the derivative
value inserted at the origin. -/
theorem analytic_dslope_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

theorem sinc_analytic_zero : AnalyticAt ℝ Real.sinc 0 := by
  rw [Real.sinc_eq_dslope]
  exact analytic_dslope_zero Real.analyticAt_sin

theorem sqrt_analytic_positive {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (hx : 0 < f x) :
    AnalyticAt ℝ (fun y => Real.sqrt (f y)) x := by
  have hl : AnalyticAt ℝ (fun y => Real.log (f y)) x :=
    (analyticAt_log hx).comp hf
  have he : AnalyticAt ℝ (fun y => Real.exp (Real.log (f y)/2)) x := by
    exact (hl.div (analyticAt_const) (by norm_num : (2:ℝ) ≠ 0)).rexp'
  refine he.congr ?_
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hx)] with y hy
  symm
  apply (Real.sqrt_eq_iff_mul_self_eq hy.le (exp_pos _).le).mpr
  rw [← exp_add,show Real.log (f y)/2 + Real.log (f y)/2 = Real.log (f y) by ring,
    Real.exp_log hy]

/-- The even analytic factor remaining after multiplying the row kernel
by its linear singularity at zero. -/
def endpointFactor (x : ℝ) :=
  (sinc (π*x) * Real.sqrt (1 + sin (π*x)^2))⁻¹

theorem endpointFactor_zero : endpointFactor 0 = 1 := by simp [endpointFactor]

theorem endpointFactor_even (x : ℝ) : endpointFactor (-x) = endpointFactor x := by
  simp [endpointFactor,sinc_neg]

theorem endpointFactor_deriv : deriv endpointFactor 0 = 0 := by
  have h := deriv_comp_neg endpointFactor 0
  simp_rw [endpointFactor_even,neg_zero] at h
  linarith

theorem endpointFactor_analytic : AnalyticAt ℝ endpointFactor 0 := by
  have h1 : AnalyticAt ℝ (fun x : ℝ => π*x) 0 := by fun_prop
  have h2 : AnalyticAt ℝ (fun x : ℝ => sinc (π*x)) 0 := by
    apply AnalyticAt.comp (g:=sinc) _ h1
    simpa using sinc_analytic_zero
  have h3 : AnalyticAt ℝ (fun x : ℝ => Real.sqrt (1 + sin (π*x)^2)) 0 := by
    apply sqrt_analytic_positive
    · fun_prop
    · norm_num
  exact (h2.mul h3).fun_inv (by simp)

theorem endpointFactor_weight {x : ℝ} (hx : x ≠ 0) :
    endpointFactor x = 4*π*x * sliceWeight x := by
  rw [endpointFactor,sinc_of_ne_zero (mul_ne_zero pi_pos.ne' hx),sliceWeight,rowWeight,
    mul_inv,inv_div,div_eq_mul_inv,mul_inv,mul_inv]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
