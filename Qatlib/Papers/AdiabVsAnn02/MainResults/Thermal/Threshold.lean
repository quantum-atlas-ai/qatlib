/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.LogAnchors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Strict opposite comparisons at the two certified endpoint temperatures

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- Lower end of the certified transition interval in the paper's units. -/
def low : ℝ := 3.05736710774

/-- Upper end of the certified transition interval. -/
def high : ℝ := 3.05736710776

/-- The two parameters are strictly ordered and both above three. -/
theorem ordered : 3 < low ∧ low < high := by norm_num [low,high]

/-- At the lower temperature, the smaller-weight trial wins by a
margin sufficient to absorb the tangent error on the entire other side. -/
theorem low_margin : freeEnergySym 3 low (anchor false)+0.000000000004 <
    freeEnergySym 3 low (anchor true) := by
  obtain ⟨ha,hb⟩ := entropy_left
  obtain ⟨hc,hd⟩ := entropy_right
  rw [freeEnergySym_eq_add,freeEnergySym_eq_add,gSym,gSym]
  norm_num only [anchor,low,Bool.false_eq_true,ite_false,ite_true] at hb hc ⊢
  linarith only [hb,hc]

/-- At the higher temperature, the larger-weight trial wins by a
similarly strict margin. -/
theorem high_margin : freeEnergySym 3 high (anchor true)+0.000000000004 <
    freeEnergySym 3 high (anchor false) := by
  obtain ⟨ha,hb⟩ := entropy_left
  obtain ⟨hc,hd⟩ := entropy_right
  rw [freeEnergySym_eq_add,freeEnergySym_eq_add,gSym,gSym]
  norm_num only [anchor,high,Bool.false_eq_true,ite_false,ite_true] at ha hd ⊢
  linarith only [ha,hd]

/-- The slopes stay small throughout the certified temperature interval. -/
theorem slope_small (ha : a ∈ Set.Icc low high) (right : Bool) :
    |slope a (anchor right)| ≤ 0.000000001 := by
  obtain ⟨hl,hu⟩ := ha
  have hp : 0 < a := ordered.1.trans_le hl |>.trans' (by norm_num)
  unfold low at hl
  unfold high at hu
  cases right
  · have hx := mul_le_mul_of_nonneg_left odds_left.1 hp.le
    have hy := mul_le_mul_of_nonneg_left odds_left.2 hp.le
    unfold slope
    simp only [anchor,Bool.false_eq_true,ite_false] at hx hy ⊢
    exact abs_le.mpr ⟨by linarith only [hx,hu],by linarith only [hy,hl]⟩
  have hx := mul_le_mul_of_nonneg_left odds_right.1 hp.le
  have hy := mul_le_mul_of_nonneg_left odds_right.2 hp.le
  unfold slope
  simp only [anchor,ite_true] at hx hy ⊢
  exact abs_le.mpr ⟨by linarith only [hx,hl],by linarith only [hy,hu]⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
