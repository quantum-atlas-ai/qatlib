/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Branches
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Monotone motion of each global minimizer and the two extreme temperatures

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- A strictly interior point cannot be optimal at two different
positive temperatures. -/
theorem Winner.distinct (h : Winner a x) (k : Winner b x) (ha : 0 < a)
    (hab : a < b) : False := by
  have ht := h.interior ha
  have h₁ := h.critical ht
  have h₂ := k.critical ht
  unfold slope at h₁ h₂
  have he : (b-a)*(log x-log (1-x)) = 0 := by linarith only [h₁,h₂]
  have hh := (mul_eq_zero.mp he).resolve_left (sub_pos.mpr hab).ne'
  have hu := Real.log_injOn_pos ht.1 (sub_pos.mpr ht.2) (sub_eq_zero.mp hh)
  exact h.ne_half (by linarith)

/-- Below the critical temperature the minimizing fraction increases
strictly as the bath is warmed. -/
theorem cold_order (h : Winner a x) (k : Winner b y) (ha : 0 < a)
    (hab : a < b) (hb : b < transition) : x < y := by
  have hl := h.below (hab.trans hb)
  have hr := k.below hb
  have hp := point_bounds.1.2
  have ht := endpoint_order ⟨h.1.1,by linarith⟩ ⟨k.1.1,by linarith⟩
    (h.entropy_order k hab)
  exact lt_of_le_of_ne ht fun e => h.distinct (e.symm ▸ k) ha hab

/-- Above the critical temperature the minimizing fraction decreases
strictly toward one half as the bath is warmed. -/
theorem hot_order (h : Winner a x) (k : Winner b y) (ha : transition < a)
    (hab : a < b) : y < x := by
  have hl := (h.above ha).1
  have hr := (k.above (ha.trans hab)).1
  have he := h.entropy_order k hab
  rw [← entropy_symm x,← entropy_symm y] at he
  have ht := endpoint_order (show 1-x ∈ Set.Icc (0:ℝ) (1/2) from
    ⟨sub_nonneg.mpr h.1.2,by linarith⟩) ⟨sub_nonneg.mpr k.1.2,by linarith⟩ he
  have hv : 0 < a := by linarith only [ha,transition_digits.1]
  exact lt_of_le_of_ne (by linarith only [ht]) fun e => h.distinct (e ▸ k) hv hab

/-- A quantitative approach to zero on the colder branch. -/
theorem cold_limit (h : Winner a x) (ha : 0 < a) (hu : a < transition) :
    0 < x ∧ x ≤ a/50 := by
  have hp := h.interior ha
  have he := lower_scale ha.le hp.1 ((h.below hu).trans point_bounds.1.2.le) (h.critical hp)
  exact ⟨hp.1,by linarith⟩

/-- A uniform quantitative approach to one half at infinite temperature. -/
theorem hot_limit (h : Winner a x) (ha : 0 < a) :
    2*a*(x-1/2)^2 ≤ 13/6 := by
  have ht : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have hl := entropy_bound h.1 ht
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,sub_self,zero_mul,add_zero] at hl
  have he := mul_le_mul_of_nonneg_right (curvature_ge h.1 ht) (sq_nonneg (x-1/2))
  have hu : freeEnergySym 3 a x ≤ freeEnergySym 3 a (1/2) := h.2 ⟨ht.1.le,ht.2.le⟩
  rw [freeEnergySym_eq_add,freeEnergySym_eq_add,gSym_half] at hu
  linarith only [mul_le_mul_of_nonneg_left hl ha.le,mul_le_mul_of_nonneg_left he ha.le,
    hu,gSym_nonneg 3 (by norm_num) x h.1.1 h.1.2]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
