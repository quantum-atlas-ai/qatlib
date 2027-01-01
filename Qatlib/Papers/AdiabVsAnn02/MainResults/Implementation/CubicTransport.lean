/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicPitch
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicStencil
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Regular transport through the zero of the signed momentum

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

/-- First-order residual of the phase alone, before any amplitude correction. -/
def source (q : ℕ) (t a b κ x : ℝ) :=
  midShift q t κ x-fwdShift t κ x*exp (-pitch q t a b x)-
    bwdShift t κ x*exp (pitch q t a b x)+bond t x*
      (exp (-pitch q t a b x)+exp (pitch q t a b x))*deriv (pitch q t a b) x/2

/-- First-order energy selected by regularity of transport across the well. -/
def orderOne (q : ℕ) (t a b κ : ℝ) := source q t a b κ a

/-- The singularity is removable by a divided difference. -/
def transport (q : ℕ) (t a b κ x : ℝ) :=
  -dslope (source q t a b κ) a x/speed q t a b x

/-- The selected energy is affine in the rescaled displacement. -/
theorem order_affine (q : ℕ) (t a b κ : ℝ) :
    orderOne q t a b κ = orderOne q t a b 0+κ*Prefactor.drift q a := by
  simp only [orderOne,source,pitch_zero,neg_zero,exp_zero,mul_one]
  rw [shift_slope q t κ]
  ring

/-- All other coefficients in the equation are affine as well. -/
theorem source_affine (q : ℕ) (t a b κ x : ℝ) :
    source q t a b κ x =
      (1-κ)*source q t a b 0 x+κ*source q t a b 1 x := by
  unfold source midShift fwdShift bwdShift fieldShift
  ring

/-- The equation holds pointwise even at the zero of the momentum. -/
theorem Wing.transport_eq (hw : Wing q t a b) (hx : x ∈ lane a b) (κ : ℝ) :
    source q t a b κ x+(x-a)*speed q t a b x*transport q t a b κ x =
      orderOne q t a b κ := by
  rw [transport,mul_assoc,mul_div_cancel₀ _ (hw.speed_pos hx).ne',mul_neg]
  have hd := sub_smul_dslope (source q t a b κ) a x
  rw [smul_eq_mul] at hd
  rw [hd,orderOne]
  ring

/-- The analytic extension of a real divided difference at the base point
and its ordinary quotient away from the base point. -/
theorem analytic_secant {F : ℝ → ℝ} (hf : AnalyticAt ℝ F x) (a : ℝ) :
    AnalyticAt ℝ (dslope F a) x := by
  by_cases he : x = a
  · subst x
    obtain ⟨p,hp⟩ := hf
    exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
  have h : AnalyticAt ℝ (fun y => (F y-F a)/(y-a)) x :=
    (hf.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr he)
  apply h.congr
  filter_upwards [eventually_ne_nhds he] with y hy
  rw [dslope_of_ne _ hy,slope_def_field]

/-- In particular, all derivatives of the transport coefficient are regular
on the same side of the other well. -/
theorem Wing.transport_analytic (hw : Wing q t a b) (hx : x ∈ lane a b) (κ : ℝ) :
    AnalyticAt ℝ (transport q t a b κ) x := by
  have hr : 0 < x*(1-x) := mul_pos hx.1.1 (sub_pos.mpr hx.1.2)
  have hs := (sqrt_pos.mpr hr).ne'
  have hp : ContDiffAt ℝ ω (pitch q t a b) x := (hw.pitch_analytic hx).contDiffAt
  have hd : ContDiffAt ℝ ω (deriv (pitch q t a b)) x := (hw.pitch_analytic hx).deriv.contDiffAt
  have hi : ContDiffAt ℝ ω (incline q t a b) x := (hw.incline_analytic hx).contDiffAt
  have hc : AnalyticAt ℝ (source q t a b κ) x := by
    apply ContDiffAt.analyticAt
    unfold source midShift fwdShift bwdShift bond costShift gSym
    fun_prop (disch := first | exact hr.ne' | exact mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hs)
  have hb : AnalyticAt ℝ (speed q t a b) x := by
    apply ContDiffAt.analyticAt
    unfold speed bond
    fun_prop (disch := exact hr.ne')
  exact (analytic_secant hc a).neg.div hb (hw.speed_pos hx).ne'

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
