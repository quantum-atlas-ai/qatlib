/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterDeletion.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One step of the distance estimate for normalized filter ratios
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterDeletion

variable {b c t : ℝ} {x x' y y' z z' u u' : ℂ}

private theorem difference (he : x*(1+u) = y+z) (hf : x'*(1+u') = y'+z') :
    ‖x-x'‖ * ‖1+u‖ ≤ ‖y-y'‖ + ‖z-z'‖ + ‖x'‖*‖u-u'‖ := by
  have eq : (x-x')*(1+u) = ((y-y')+(z-z')) - x'*(u-u') := by
    rw [sub_mul,he,←add_sub_add_comm,←hf]
    ring
  rw [←norm_mul,eq,←norm_mul]
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

/-- The two branch responses retain one half of the weight for each
additional protected layer. The denominator is a genuine perturbation
of one and its variation is charged separately. -/
theorem transfer (hp : 0 ≤ b) (hs : b ≤ 1/32) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (he : x*(1+u) = y+z) (hf : x'*(1+u') = y'+z') (hu : ‖u‖ ≤ 2*b)
    (hx : ‖x'‖ ≤ c*(1+16*b)) (hy : t*2*‖y-y'‖ ≤ 2*c)
    (hz : t*‖z-z'‖ ≤ 2*(2*b*c)) (hd : t*‖u-u'‖ ≤ 2*(2*b)) :
    t*2*‖x-x'‖ ≤ 2*(c*(1+16*b)) := by
  have hv := mul_le_mul_of_nonneg_left (absorbs hp hs) hc
  have hd' := mul_le_mul_of_nonneg_left hd (norm_nonneg x')
  have hx' := mul_le_mul_of_nonneg_left hx hp
  apply le_of_mul_le_mul_right _ (by linarith only [hs] : 0 < 1-2*b)
  rw [mul_assoc (t*2)]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (denominator hu) (norm_nonneg _)).trans (difference he hf))
    (mul_nonneg ht (by norm_num))).trans ?_
  linarith only [hv,hd',hx',hy,hz]

end Qatlib.Papers.QImagTime19.MainResults.FilterDeletion
