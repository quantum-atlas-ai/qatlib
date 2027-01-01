/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Tangent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Global restart inequality, including all later oscillations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw


variable {x z : ℝ}

/-- Between π/4 and π/2 the supporting gap reaches its minimum at z/2. -/
theorem middle (hz : Root z) (hl : pi/4 ≤ x) (hu : x ≤ pi/2) :
    0 ≤ gap z x := by
  obtain ⟨ha,hb,_⟩ := location hz
  obtain ⟨he,hd⟩ := tangent hz
  have hp := (coarse hz).1
  have hc : Differentiable ℝ (gap z) := fun y => (derivative z y).differentiableAt
  rw [← he]
  rcases le_total x (z/2) with h|h
  · have hm : AntitoneOn (gap z) (Set.Icc (pi/4) (z/2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuous.continuousOn
        hc.differentiableOn ?_
      intro y hy
      obtain ⟨h₁,h₂⟩ := interior_subset hy
      rw [(derivative z y).deriv]
      have hs : Real.sin (2*(z/2)) ≤ Real.sin (2*y) :=
        decreases (by linarith) (by linarith) (by linarith)
      linarith only [hd,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*coefficient z)]
    exact hm ⟨hl,h⟩ ⟨ha.le,le_rfl⟩ h
  · have hm : MonotoneOn (gap z) (Set.Icc (z/2) (pi/2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuous.continuousOn
        hc.differentiableOn ?_
      intro y hy
      obtain ⟨h₁,h₂⟩ := interior_subset hy
      rw [(derivative z y).deriv]
      have hs : Real.sin (2*y) ≤ Real.sin (2*(z/2)) :=
        decreases (by linarith) (by linarith) (by linarith)
      linarith only [hd,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*coefficient z)]
    exact hm ⟨le_rfl,hb.le⟩ ⟨h,hu⟩ h

/-- On the initial quarter-period, the two bounds x² and 1/2 for the
success probability suffice together. -/
theorem early (hz : Root z) (hx : 0 ≤ x) (hu : x ≤ pi/4) :
    2*coefficient z*Real.sin x^2 ≤ x := by
  have h : 2*coefficient z*Real.sin x^2 ≤ (7/5)*Real.sin x^2 :=
    mul_le_mul_of_nonneg_right (by linarith [(coarse hz).2]) (sq_nonneg _)
  refine h.trans ?_
  rcases le_total x (7/10) with h₁|h₁
  · have hr : Real.sin x ^ 2 ≤ x ^ 2 := Real.sin_sq_le_sq
    nlinarith only [hr,mul_le_mul_of_nonneg_left h₁ hx,hx]
  · have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(pi/2) ≤ x by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hu
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
    have he := pow_le_pow_left₀ hn hs 2
    rw [Real.sin_pi_div_four,div_pow, Real.sq_sqrt (by norm_num)] at he
    linarith only [h₁,he]

/-- The global supporting line at the optimal positive angle. In
particular, higher lobes of Grover's rotation cannot improve the leading
restart coefficient. -/
theorem support (hz : Root z) (hx : 0 ≤ x) :
    2*coefficient z*Real.sin x^2 ≤ x := by
  rcases le_total x (pi/4) with ha|ha
  · exact early hz hx ha
  rcases le_total x (pi/2) with hb|hb
  · exact sub_nonneg.mp (middle hz ha hb)
  have he := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one x)
    (show 0 ≤ 2*coefficient z by linarith [(coarse hz).1])
  linarith only [he,hb,(coarse hz).2,Real.pi_gt_three]

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
