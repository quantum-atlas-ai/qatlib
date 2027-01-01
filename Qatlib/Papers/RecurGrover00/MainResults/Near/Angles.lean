/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Near.Quarter

@[expose] public section

/-!
# A mismatch scaling to zero while the number of iterations grows
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Near

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}

variable {d : ℝ}

/-- A reference weight forcing the actual frequency to equal the mismatch d. -/
def weight (d : ℝ) : ℝ := (1-cos d/cos (d/2))/2

/-- The weight is legal and tends to zero as d tends to zero. -/
theorem bounds (hd : 0 < d) (hu : d < pi/2) :
    0 < weight d ∧ weight d < 1/2 ∧ weight d ≤ (1-cos d)/2 := by
  have ht := Real.cos_pos_of_mem_Ioo (x := d) ⟨by linarith [Real.pi_pos],hu⟩
  have hs := Real.cos_lt_cos_of_nonneg_of_le_pi (x := d/2) (by linarith)
    (y := d) (by linarith [Real.pi_pos]) (by linarith)
  have hp := ht.trans hs
  have hl : cos d ≤ cos d / cos (d/2) :=
    (le_div_iff₀ hp).mpr (mul_le_of_le_one_right ht.le (Real.cos_le_one _))
  have hv := (div_lt_one hp).mpr hs
  unfold weight
  exact ⟨by linarith,by linarith [div_pos ht hp],by linarith⟩

/-- The manufactured frequency comes from the two distinct angles π and π+d. -/
theorem frequency (hd : 0 < d) (hu : d < pi/2) :
    ω pi (pi+d) (weight d) = d := by
  have hp : 0 < cos (d/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have he : cosine pi (pi+d) (weight d) = cos d := by
    rw [cosine,show (pi+(pi+d))/2 = d/2 + pi by ring,Real.cos_add_pi,
      show (pi-(pi+d))/2 = -(d/2) by ring,Real.cos_neg,weight]
    field_simp
    ring
  rw [ω,he,Real.arccos_cos hd.le (by linarith [Real.pi_pos])]

/-- This family keeps the marked probability above three quarters at
the quarter turn. The two rotation angles are unequal at every weight. -/
theorem high (hd : 0 < d) (hu : d < pi/2) :
    3/4 * sin d ^ 2 ≤ 4 * weight d * (1-weight d) := by
  have hp : 0 < cos (d/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have ht : 0 < cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hu⟩
  have hc : cos (d/2)^2 = (1+cos d)/2 := by
    have hh := Real.cos_two_mul (d/2)
    rw [show 2*(d/2) = d by ring] at hh
    linarith
  have ha : sin d ^ 2 = 1-cos d^2 := by linarith [Real.sin_sq_add_cos_sq d]
  rw [ha,weight]
  field_simp
  rw [hc]
  linarith only [hc,mul_nonneg (sq_nonneg (1-cos d)) (by positivity : 0 ≤ 3*cos d+1)]

end Qatlib.Papers.RecurGrover00.MainResults.Near
