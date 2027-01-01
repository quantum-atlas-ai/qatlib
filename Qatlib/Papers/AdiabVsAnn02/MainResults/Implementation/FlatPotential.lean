/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatShape
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Locating stationary points of the limiting potential

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Filter Set
open scoped Topology ContDiff
variable {s t x y z r C θ φ : ℝ}

namespace Profiles



/-- The limiting polar potential at arbitrary positive normalization. -/
def V (C s θ : ℝ) := Profile.potential (fun u => C*shape u) s θ

/-- Dependence on both the interpolation and the angle. -/
theorem continuity (C : ℝ) : Continuous (fun p : ℝ × ℝ => V C p.1 p.2) := by
  have h := smooth.continuous
  unfold V Profile.potential
  fun_prop

/-- Comparison is always with all angles on the physical semicircle. -/
def best (C s θ : ℝ) : Prop :=
  θ ∈ Icc (0:ℝ) π ∧ ∀ y ∈ Icc (0:ℝ) π, V C s θ ≤ V C s y

/-- On the left of the right endpoint a minimum has nonnegative right derivative. -/
theorem right_slope (h : best C s θ) (hθ : θ < π)
    (hd : HasDerivAt (V C s) z θ) : 0 ≤ z := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  have hh : ∀ᶠ u : ℝ in 𝓝[>] 0, u < π-θ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hθ))
  filter_upwards [hh,self_mem_nhdsWithin] with u hu h₀
  change 0 < u at h₀
  have he := h.2 (θ+u) ⟨by linarith [h.1.1],by linarith⟩
  exact mul_nonneg (inv_nonneg.mpr h₀.le) (sub_nonneg.mpr he)

/-- At positive angles the left derivative of a minimum is nonpositive. -/
theorem left_slope (h : best C s θ) (hθ : 0 < θ)
    (hd : HasDerivAt (V C s) z θ) : z ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_left
  have hh : ∀ᶠ u : ℝ in 𝓝[<] 0, -θ < u :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (neg_neg_of_pos hθ))
  filter_upwards [hh,self_mem_nhdsWithin] with u hu h₀
  change u < 0 at h₀
  have he := h.2 (θ+u) ⟨by linarith,by linarith [h.1.2]⟩
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr h₀.le) (sub_nonneg.mpr he)

/-- Angular derivative with the weight change of variables included. -/
theorem angular (C s θ : ℝ) {d : ℝ} (hd : HasDerivAt shape d ((1-cos θ)/2)) :
    HasDerivAt (V C s) (2*(1-s)*(-cos θ)+s*(C*(d*(sin θ/2)))) θ := by
  have h := ((hasDerivAt_cos θ).const_sub 1).div_const 2
  have e := (((hasDerivAt_sin θ).const_sub 1).const_mul (2*(1-s))).add
    (((hd.comp θ h).const_mul C).const_mul s)
  simp only [neg_neg] at e
  exact e

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
