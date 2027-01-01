/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniqueness and localization of the classical transition

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- The two sides have exactly equal restricted minima only at the
certified temperature, regardless of which minimizing weights are used. -/
theorem crossing_iff (a : ℝ) :
    bottom false a = bottom true a ↔ a = transition := by
  constructor
  · intro hh
    by_contra! he
    rcases lt_or_gt_of_ne he with ha|ha
    · obtain ⟨x,hx,heq⟩ := attained true a
      have hu := (of_sector hx heq hh.ge).below ha
      have hv : 1/2 ≤ x := hx.1
      linarith only [hu,hv,point_bounds.1.2]
    obtain ⟨x,hx,heq⟩ := attained false a
    have hu := (of_sector hx heq hh.le).above ha
    have hv : x ≤ 0.18 := hx.2
    linarith only [hu.1,hv]
  rintro rfl
  exact transition_spec.2

/-- The printed critical temperature is correct to the nearest fourth
decimal place. The scaled parameter is eight times temperature divided
by size squared. -/
theorem transition_digits : 3.05736710774 < transition ∧ transition < 3.05736710776 ∧
    |transition-3.0574| < 0.00005 := by
  obtain ⟨hl,hu⟩ := transition_spec.1
  unfold low at hl
  unfold high at hu
  exact ⟨hl,hu,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

/-- Both sides at the transition and the direction of the jump at all
other positive temperatures. -/
theorem classical_switch :
    ∃! a : ℝ, 0 < a ∧
      (∃ x y, Winner a x ∧ Winner a y ∧ x < 1/2 ∧ 1/2 < y) := by
  refine ⟨transition,⟨by linarith only [transition_digits.1],point false,point true,
      (point_spec false).2.2,(point_spec true).2.2,
      by linarith only [point_bounds.1.2],by linarith only [point_bounds.2.1]⟩,?_⟩
  rintro a ⟨_,x,y,hx,hy,hxl,hyr⟩
  rcases lt_trichotomy a transition with ha|ha|ha
  · linarith only [hyr,hy.below ha,point_bounds.1.2]
  · exact ha
  linarith only [hxl,(hx.above ha).1]

/-- Any two optimal weights on opposite sides of the critical
temperature are separated by more than 47 percent of the sites. -/
theorem jump_size (ha : a < transition) (hb : transition < b)
    (hx : Winner a x) (hy : Winner b y) : 0.47 < y-x := by
  linarith only [hx.below ha,(hy.above hb).1,point_bounds.1.2]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
