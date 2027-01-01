/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Bias
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lifting the failed-trial correction through upward rounding
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}

private def residual (b u : ℝ) :=
  sin u * (sin u - u * cos u) - 2*b*(u+sin u*cos u)

private theorem slope (b u : ℝ) :
    HasDerivAt (residual b) (cos u*(sin u-u*cos u)+u*sin u^2-4*b*cos u^2) u := by
  have f := hasDerivAt_id' u
  have s := Real.hasDerivAt_sin u
  have c := Real.hasDerivAt_cos u
  have h := (s.mul (s.sub (f.mul c))).sub ((f.add (s.mul c)).const_mul (2*b))
  convert h using 1
  · rfl
  · dsimp only [Pi.sub_apply,Pi.mul_apply]
    linarith only [congrArg (fun z : ℝ => b*z) (Real.sin_sq_add_cos_sq u)]

private theorem nonnegative (hx : 0 ≤ x) (hu : x ≤ 1)
    {u : ℝ} (he : x ≤ u) (hb : u < pi/2) :
    0 ≤ cos u*(sin u-u*cos u)+u*sin u^2-4*gain x*cos u^2 := by
  have hp := hx.trans he
  have hc := Real.cos_pos_of_mem_Ioo (x := u)
    ⟨by linarith [Real.pi_pos],hb⟩
  have hs : u*cos u ≤ sin u := by
    have ht := Real.le_tan hp hb
    rw [Real.tan_eq_sin_div_cos,le_div_iff₀ hc] at ht
    exact ht
  have hg : 4*gain x ≤ u^3 := by
    unfold gain
    linarith only [pow_le_pow_of_le_one hx hu (show 3 ≤ 5 by decide),
      pow_nonneg hx 3,pow_le_pow_left₀ hx he 3]
  have hq := pow_le_pow_left₀ (mul_nonneg hp hc.le) hs 2
  linarith only [mul_nonneg hc.le (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left hq hp,mul_le_mul_of_nonneg_right hg (sq_nonneg (cos u))]

/-- The comparison uses the unrounded x, while the phase u may be as
large as the end of the first quadrant, excluding the endpoint. -/
theorem lifted (hx : 0 ≤ x) (hu : x ≤ 1) {u : ℝ} (he : x ≤ u) (hb : u < pi/2) :
    gain x * (2*(u + sin u*cos u)) ≤ sin u*(sin u-u*cos u) := by
  have hc : Differentiable ℝ (residual (gain x)) :=
    fun z => (slope _ z).differentiableAt
  have hm : MonotoneOn (residual (gain x)) (Set.Icc x u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuous.continuousOn
      hc.differentiableOn ?_
    intro z hz
    obtain ⟨h₁,h₂⟩ := interior_subset hz
    rw [(slope _ _).deriv]
    exact nonnegative hx hu h₁ (h₂.trans_lt hb)
  have h := hm ⟨le_rfl,he⟩ ⟨he,le_rfl⟩ he
  unfold residual at h
  linarith only [h,bias hx hu]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
