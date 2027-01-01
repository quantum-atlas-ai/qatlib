/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Mirror
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The two restricted free energies cross inside the bracket

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- At either restricted minimum the tangent lower bound places its
weight within one billionth of the associated anchor. -/
theorem close {right : Bool} (ha : a ∈ Set.Icc low high) (hx : x ∈ sector right)
    (he : freeEnergySym 3 a x = bottom right a) : |x-anchor right| ≤ 0.000000001 := by
  have hl := sector_support (ordered.1.le.trans ha.1) hx
  have hu := he.le.trans (bottom_le a (anchor_mem right))
  have hv := mul_le_mul_of_nonneg_right (slope_small ha right) (abs_nonneg (x-anchor right))
  rw [← abs_mul] at hv
  have hg := (neg_le_abs _).trans hv
  by_contra! hh
  have hd := mul_lt_mul_of_pos_right hh
    (show 0 < |x-anchor right| by linarith only [hh])
  rw [← sq,sq_abs] at hd
  linarith only [hl,hu,hg,hd]

/-- A squared-gradient error bound on the true restricted energy. -/
theorem bottom_lower (ha : a ∈ Set.Icc low high) (right : Bool) :
    freeEnergySym 3 a (anchor right)-0.000000000000000001 ≤ bottom right a := by
  obtain ⟨x,hx,he⟩ := attained right a
  have hl := sector_support (ordered.1.le.trans ha.1) hx
  have hs := pow_le_pow_left₀ (abs_nonneg _) (slope_small ha right) 2
  rw [sq_abs] at hs
  linarith only [hl,hs,he,sq_nonneg (slope a (anchor right)+2*(x-anchor right))]

/-- The entire lower-weight sector wins at the low endpoint, in the
sense of the minimum values. -/
theorem low_wins : bottom false low < bottom true low := by
  have h := bottom_lower (show low ∈ Set.Icc low high from ⟨le_rfl,ordered.2.le⟩) true
  linarith only [h,low_margin,bottom_le low (anchor_mem false)]

/-- The other sector wins at the high endpoint. -/
theorem high_wins : bottom true high < bottom false high := by
  have h := bottom_lower (show high ∈ Set.Icc low high from ⟨ordered.2.le,le_rfl⟩) false
  linarith only [h,high_margin,bottom_le high (anchor_mem true)]

/-- A coexistence temperature is bracketed by strict inequalities. -/
theorem crossing : ∃ a ∈ Set.Ioo low high, bottom false a = bottom true a := by
  have hc := (bottom_cont false).sub (bottom_cont true)
  have hz : (0:ℝ) ∈ Set.Icc (bottom false low-bottom true low)
      (bottom false high-bottom true high) :=
    ⟨(sub_neg.mpr low_wins).le,(sub_pos.mpr high_wins).le⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc ordered.2.le hc.continuousOn hz
  have he' : bottom false a = bottom true a := sub_eq_zero.mp he
  refine ⟨a,⟨lt_of_le_of_ne ha.1 ?_,lt_of_le_of_ne ha.2 ?_⟩,he'⟩
  · rintro rfl
    exact low_wins.ne he'
  rintro rfl
  exact high_wins.ne he'.symm

/-- A specified coexistence temperature for the cubic problem. -/
def transition := Classical.choose crossing

/-- The threshold and the crossing property in unrounded units. -/
theorem transition_spec :
    transition ∈ Set.Ioo low high ∧ bottom false transition = bottom true transition :=
  Classical.choose_spec crossing

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
