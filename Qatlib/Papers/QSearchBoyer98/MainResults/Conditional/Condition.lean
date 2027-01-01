/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Lift
public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Moments
public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Window
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounding the charge on a failed precritical trial
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
variable {p : Parameters}

/-- Normalized cost of a round, given a negative verification at its end. -/
def sunk (p : Parameters) (x : ℝ) :=
  scale p * moment p (size p x) / mass p (size p x)

theorem size_pos (p : Parameters) (hx : 0 < x) : 0 < size p x :=
  Nat.ceil_pos.mpr (div_pos hx (scale_pos p))

private theorem error (hs : scale p ≤ 0.41) (hx : scale p ≤ x) (hu : x ≤ 1) :
    (1 - cos p.angle)*(sin (arc p x))^2 ≤
      0.6*x*scale p^2 * (2*(rounded p x + sin (arc p x)*cos (arc p x))) := by
  have hp := scale_pos p
  have hh := hp.trans_le hx
  obtain ⟨hy,hz⟩ := bounds p hh
  have he : 0 < rounded p x := hh.trans_le hy
  have ha : 0 < arc p x := hh.trans_le (arc_bounds p hh).1
  have hv := (arc_error hs x).2
  have hq : arc p x < pi/2 := by linarith [Real.pi_gt_three]
  have hcos := Real.cos_pos_of_mem_Ioo (x := arc p x) ⟨by linarith [Real.pi_pos],hq⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hsq := (Real.sin_sq_le_sq (x := arc p x)).trans (pow_le_pow_left₀ ha.le hv 2)
  refine le_trans (mul_le_mul (cosine_bound hs) hsq (sq_nonneg _) (by positivity)) ?_
  have hy' : rounded p x ≤ 2*x := by linarith
  have hw := mul_le_mul_of_nonneg_right hy' (mul_pos he (sq_pos_of_pos hp)).le
  have hc : 0 ≤ x*scale p^2*(sin (arc p x)*cos (arc p x)) := by positivity
  linarith only [hw,hc,mul_nonneg (sq_nonneg (rounded p x)) (sq_nonneg (scale p))]

private theorem transfer (hs : scale p ≤ 0.41) (hx : scale p ≤ x) (hu : x ≤ 1) :
    (gain x - 0.6*x*scale p^2) * (2*(rounded p x + sin (arc p x)*cos (arc p x))) ≤
      cos p.angle*sin (arc p x)^2 - rounded p x*sin (arc p x)*cos (arc p x) := by
  have hp := (scale_pos p).trans_le hx
  have ha := arc_bounds p hp
  have ht := (arc_error hs x).2
  have hv : arc p x < pi/2 := by linarith [Real.pi_gt_three,(bounds p hp).2]
  have hl : 0 < arc p x := hp.trans_le ha.1
  have hc := Real.cos_pos_of_mem_Ioo (x := arc p x) ⟨by linarith [Real.pi_pos],hv⟩
  have he := Real.sin_pos_of_pos_of_lt_pi hl (by linarith [Real.pi_pos])
  linarith only [lifted hp.le hu ha.1 hv,error hs hx hu,
    mul_nonneg (gain_nonneg hp.le) (sub_nonneg.mpr ha.2),
    mul_nonneg (sub_nonneg.mpr ha.2) (mul_pos he hc).le]

/-- The conditional charge obeys a window bound with an explicit
correction and a separate rounding allowance. -/
theorem early_cost (hs : scale p ≤ 0.41) (hx : scale p ≤ x) (hu : x ≤ 1) :
    sunk p x ≤ x/2 - gain x + 0.6*x*scale p^2 := by
  have hp := scale_pos p
  have hh := hp.trans_le hx
  have hm := mass_pos p (size_pos p hh)
  obtain ⟨he,hj⟩ := identities p (size p x)
  have ht := transfer hs hx hu
  unfold rounded arc at ht
  rw [← he,← hj] at ht
  have h₁ := charge p hh
  unfold fee rounded at h₁
  rw [sunk,div_le_iff₀ hm]
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht,mul_le_mul_of_nonneg_right h₁ (mul_pos hp hm).le]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
