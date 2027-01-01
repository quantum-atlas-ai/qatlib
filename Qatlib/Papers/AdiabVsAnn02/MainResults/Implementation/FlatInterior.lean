/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interior minima and a strict central barrier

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



/-- Neither endpoint of the semicircle minimizes at a strictly interior time. -/
theorem inner (hs : s < 1) (h : best C s θ) : θ ∈ Ioo (0:ℝ) π := by
  have hd := (smooth.differentiable (by simp)) ((1-cos θ)/2)
  have he := angular C s θ hd.hasDerivAt
  constructor
  · refine h.1.1.lt_of_ne fun hh => ?_
    subst θ
    have hu := right_slope h pi_pos he
    rw [cos_zero,sin_zero] at hu
    linarith
  refine h.1.2.lt_of_ne fun hh => ?_
  subst θ
  have hu := left_slope h pi_pos he
  rw [cos_pi,sin_pi] at hu
  linarith

/-- Strict descent at the middle holds as soon as the interpolation starts. -/
theorem centre (hc : 0 < C) (hs : 0 < s) : ¬ best C s (π/2) := by
  intro h
  have he : HasDerivAt shape (-4*shape (1/2)) ((1-cos (π/2))/2) := by
    rw [cos_pi_div_two,sub_zero]
    exact slope
  have hu := right_slope h (by linarith [pi_pos]) (angular C s _ he)
  rw [cos_pi_div_two,sin_pi_div_two] at hu
  have hp := positive (show (1/2:ℝ) ≠ 0 by norm_num)
  linarith only [hu,mul_pos hs (mul_pos hc hp)]

/-- The middle angle is strictly above either competing global minimum. -/
theorem barrier (hc : 0 < C) (hs : 0 < s) (h : best C s θ) :
    V C s θ < V C s (π/2) := by
  have hh : π/2 ∈ Icc (0:ℝ) π := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  refine (h.2 _ hh).lt_of_ne ?_
  intro he
  exact centre hc hs ⟨hh,fun y hy => he.ge.trans (h.2 _ hy)⟩

/-- At the terminal time the unique minimizing angle is zero. -/
theorem terminal_angle (hc : 0 < C) (h : best C 1 θ) : θ = 0 := by
  by_contra hn
  have e := cos_lt_cos_of_nonneg_of_le_pi le_rfl h.1.2 (h.1.1.lt_of_ne (Ne.symm hn))
  rw [cos_zero] at e
  have hp := positive (show (1-cos θ)/2 ≠ 0 by linarith)
  have h₁ := h.2 0 ⟨le_rfl,pi_pos.le⟩
  simp [V,Profile.potential,root] at h₁
  exact (mul_pos hc hp).not_ge h₁

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
