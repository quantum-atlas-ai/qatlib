/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatPolar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite positive instanton action for the smooth profile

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



/-- Hyperbolic argument used in (26b). -/
def argument (C s θ x : ℝ) := 1+(V C s x-V C s θ)/(2*(1-s)*sin x)

/-- The integral in (26a) on the two competing minima. -/
def action (C s θ φ : ℝ) :=
  (1/2:ℝ)*∫ x in θ..φ, arcosh (argument C s θ x)*sin x

/-- The denominator is positive even at the two contact points. -/
theorem denominator (h : wells C s θ φ) (hx : x ∈ Icc θ φ) :
    0 < 2*(1-s)*sin x :=
  mul_pos (mul_pos (by norm_num) (sub_pos.mpr h.1.2)) (sin_pos_of_pos_of_lt_pi
    (h.2.1.1.trans_le hx.1) (hx.2.trans_lt h.2.2.1.2))

/-- No complex branch of arcosh is needed. -/
theorem physical_argument (h : wells C s θ φ) (hx : x ∈ Icc θ φ) :
    1 ≤ argument C s θ x := by
  have hh := h.2.2.2.1
  have hx' : x ∈ Icc (0:ℝ) π :=
    ⟨h.2.1.1.le.trans hx.1,hx.2.trans h.2.2.1.2.le⟩
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hh.2 _ hx'))
    (denominator h hx).le)

/-- The integrand is continuous on the complete integration interval. -/
theorem regular_action (h : wells C s θ φ) :
    ContinuousOn (fun x => arcosh (argument C s θ x)*sin x) (Icc θ φ) := by
  apply ContinuousOn.mul _ continuous_sin.continuousOn
  unfold argument
  refine continuousOn_arcosh.comp (continuousOn_const.add (ContinuousOn.div ?_ ?_ ?_))
    (fun _ hx => physical_argument h hx)
  · have hc : Continuous (V C s) := (continuity C).comp (continuous_const.prodMk continuous_id)
    exact (hc.sub continuous_const).continuousOn
  · exact (continuous_const.mul continuous_sin).continuousOn
  · exact fun _ hx => (denominator h hx).ne'

/-- Nonnegativity throughout and strict positivity at the middle imply
a strictly positive action, regardless of other stationary points. -/
theorem strict_action (h : wells C s θ φ) : 0 < action C s θ φ := by
  have h₁ := h.2.1.2
  have h₂ := h.2.2.1.1
  have hc : π/2 ∈ Icc θ φ := ⟨h₁.le,h₂.le⟩
  refine mul_pos (by norm_num) (intervalIntegral.integral_pos (h₁.trans h₂)
    (regular_action h) ?_ ?_)
  · intro x hx
    have hh : x ∈ Icc θ φ := ⟨hx.1.le,hx.2⟩
    exact mul_nonneg (arcosh_nonneg (physical_argument h hh))
      (sin_pos_of_pos_of_lt_pi (h.2.1.1.trans hx.1) (hx.2.trans_lt h.2.2.1.2)).le
  have hu : 1 < argument C s θ (π/2) := lt_add_of_pos_right _
    (div_pos (sub_pos.mpr h.2.2.2.2.2) (denominator h hc))
  exact ⟨π/2,hc,mul_pos (arcosh_pos hu) (by rw [sin_pi_div_two];norm_num)⟩

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
