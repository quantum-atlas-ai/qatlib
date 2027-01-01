/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicWing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Analytic turning phase and nonzero curvature at a well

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

open ActionValues

/-- The linear factor remains strictly positive throughout the open side. -/
theorem Wing.incline_pos (hw : Wing q t a b) (hx : x ∈ lane a b) :
    0 < incline q t a b x :=
  div_pos (mul_pos hx.2 (Cubic.radius_pos hw.lead hw.chord x))
    (sqrt_pos.mpr (mul_pos hx.1.1 (sub_pos.mpr hx.1.2)))

/-- The factor divided out of the signed characteristic is analytic. -/
theorem Wing.incline_analytic (hw : Wing q t a b) (hx : x ∈ lane a b) :
    AnalyticAt ℝ (incline q t a b) x := by
  have hc : 0 < arc x := mul_pos hx.1.1 (sub_pos.mpr hx.1.2)
  apply ContDiffAt.analyticAt
  unfold incline
  refine ContDiffAt.div (ContDiffAt.mul ?_ ?_) ?_ (sqrt_pos.mpr hc).ne'
  · unfold turn
    by_cases h : a < b <;> simp only [h,ite_true,ite_false] <;> fun_prop
  · apply ContDiffAt.sqrt _ (Cubic.residual_pos hw.lead hw.chord x).ne'
    unfold Cubic.residual Cubic.axis
    fun_prop
  apply ContDiffAt.sqrt _ hc.ne'
  unfold arc
  fun_prop

/-- Analyticity through the starting well, including all derivatives. -/
theorem Wing.pitch_analytic (hw : Wing q t a b) (hx : x ∈ lane a b) :
    AnalyticAt ℝ (pitch q t a b) x :=
  analyticAt_arsinh.comp ((analyticAt_id.sub analyticAt_const).mul (hw.incline_analytic hx))

/-- The momentum vanishes at the well. -/
theorem pitch_zero (q : ℕ) (t a b : ℝ) : pitch q t a b a = 0 := by
  simp [pitch]

/-- Its oriented derivative has the strictly positive curvature required
for Gaussian normalization. -/
theorem Wing.curvature (hw : Wing q t a b) :
    0 < deriv (pitch q t a b) a := by
  have hc := (hw.incline_analytic hw.center).differentiableAt.hasDerivAt
  have hd := ((hasDerivAt_id' a).sub_const a).mul hc
  have he := (hasDerivAt_arsinh _).comp a hd
  have hf : HasDerivAt (pitch q t a b) (incline q t a b a) a := by
    simpa using! he
  rw [hf.deriv]
  exact hw.incline_pos hw.center

/-- Leading characteristic identity on either side. -/
theorem Wing.characteristic (hw : Wing q t a b) (hx : x ∈ lane a b) :
    ActionRate.onsite q t x-bottom q t =
      bond t x*(exp (-pitch q t a b x)+exp (pitch q t a b x)) := by
  rw [eikonal q hw.time.2 hx.1,hw.phase x hx.1,cosh_abs,cosh_eq]
  ring

/-- Coefficient of the transport derivative after division by x−a. -/
def speed (q : ℕ) (t a b x : ℝ) := 2*bond t x*incline q t a b x

/-- This coefficient never vanishes, even at the well. -/
theorem Wing.speed_pos (hw : Wing q t a b) (hx : x ∈ lane a b) :
    0 < speed q t a b x :=
  mul_pos (mul_pos (by norm_num) (bond_pos hw.time.2 hx.1)) (hw.incline_pos hx)

/-- The two directed exponentials differ by a simple zero. -/
theorem flux_factor (q : ℕ) (t a b x : ℝ) :
    bond t x*(exp (pitch q t a b x)-exp (-pitch q t a b x)) =
      (x-a)*speed q t a b x := by
  have he := sinh_arsinh ((x-a)*incline q t a b x)
  rw [sinh_eq] at he
  unfold pitch speed
  linear_combination 2*bond t x*he

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
