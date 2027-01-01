/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Support
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniqueness of the first positive root and of the supporting contact
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw

open Filter hiding pi
open Topology

/-- The stationary equation cleared of its cosine denominator. -/
def equation (x : ℝ) := Real.sin x - 2*x*Real.cos x

variable {x z : ℝ}

theorem equation_deriv (x : ℝ) :
    HasDerivAt equation (2*x*Real.sin x - Real.cos x) x := by
  have h := (Real.hasDerivAt_sin x).sub
    (((hasDerivAt_id' x).const_mul 2).mul (Real.hasDerivAt_cos x))
  convert h using 1
  · rfl
  · ring

/-- No positive root can occur on the first quarter-period. -/
theorem small_negative (hx : 0 < x) (hu : x ≤ pi/4) : equation x < 0 := by
  have ha : x < 1 := by linarith [Real.pi_lt_four]
  have hb : 1/2 < Real.cos x := by
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := x),ha,hx]
  unfold equation
  linarith only [Real.sin_le hx.le,mul_lt_mul_of_pos_left hb hx]

/-- Over the rest of the first lobe the cleared equation is increasing. -/
theorem increasing : StrictMonoOn equation (Set.Icc (pi/4) (pi/2)) := by
  have hd : Differentiable ℝ equation := fun x => (equation_deriv x).differentiableAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hd.continuous.continuousOn ?_
  intro y hy
  obtain ⟨hl,hu⟩ := interior_subset hy
  have hs : 0 < Real.sin y :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have he : Real.cos y ≤ Real.sin y := by
    rw [← Real.sin_pi_div_two_sub y]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu
      (by linarith)
  have hj : 1 < 2*y := by linarith [Real.pi_gt_three]
  rw [(equation_deriv y).deriv]
  linarith only [he,mul_lt_mul_of_pos_right hj hs]

theorem contact (hz : Root z) : equation (z/2) = 0 := by
  have he := hz.1
  rw [Real.tan_eq_sin_div_cos,div_eq_iff (location hz).2.2.2.2.ne'] at he
  unfold equation
  linarith only [he]

theorem unique (hz : Root z) (hx : 0 < x) (hu : x ≤ pi/2)
    (he : equation x = 0) : x = z/2 := by
  have hl : pi/4 ≤ x := le_of_not_ge fun h => (small_negative hx h).ne he
  exact increasing.injOn ⟨hl,hu⟩ ⟨(location hz).1.le,(location hz).2.1.le⟩
    (he.trans (contact hz).symm)

/-- The root in the certified interval is the smallest positive one. -/
theorem first_root (hz : Root z) (hx : 0 < x) (he : Real.tan (x/2) = x) : z ≤ x := by
  by_contra! h
  have hb : x/2 < pi/2 := by linarith [(location hz).2.1]
  have hc := Real.cos_pos_of_mem_Ioo (x := x/2) ⟨by linarith [Real.pi_pos],hb⟩
  rw [Real.tan_eq_sin_div_cos,div_eq_iff hc.ne'] at he
  have hu := unique hz (by positivity : 0 < x/2) hb.le (by unfold equation;linarith)
  linarith

/-- If a positive angle meets the global supporting line it is the unique
stationary contact, with no exceptional later-lobe case. -/
theorem gap_zero (hz : Root z) (hx : 0 < x) (he : gap z x = 0) : x = z/2 := by
  have hm : IsLocalMin (gap z) x := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [he]
    exact sub_nonneg.mpr (support hz hy.le)
  have hd := hm.hasDerivAt_eq_zero (derivative z x)
  have hq := (coarse hz).1
  have hu : x ≤ pi/2 := by
    have hh := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one x)
      (show 0 ≤ 2*coefficient z by positivity)
    unfold gap at he
    linarith only [hh,he,(coarse hz).2,Real.pi_gt_three]
  refine unique hz hx hu ?_
  rw [Real.sin_two_mul] at hd
  unfold gap at he
  unfold equation
  linarith only [congrArg (Real.sin x * ·) hd,congrArg (Real.cos x * ·) he]

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
