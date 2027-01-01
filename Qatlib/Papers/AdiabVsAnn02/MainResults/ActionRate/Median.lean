/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Peaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interior levels of the exact action
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

variable {θ φ : ℝ}

variable {r : ℝ}

private theorem level (hs : s < 1) (hu : 0 < u) (hv : v < 1) (huv : u < v)
    (hl : primitive q s u < r) (hr : r < primitive q s v) :
    ∃ c ∈ Set.Ioo u v, primitive q s c = r := by
  have hc : ContinuousOn (primitive q s) (Set.Icc u v) :=
    (primitive_cont q hs).mono fun _ h => ⟨hu.trans_le h.1,h.2.trans_lt hv⟩
  obtain ⟨c,hc',he⟩ := intermediate_value_Icc huv.le hc
    (show r ∈ Set.Icc _ _ from ⟨hl.le,hr.le⟩)
  refine ⟨c,⟨hc'.1.lt_of_ne ?_,hc'.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    exact hl.ne he
  rintro rfl
  exact hr.ne' he

/-- A point between the wells bisects the exact action. -/
theorem median (h : Wells q s θ φ) :
    ∃ c ∈ Set.Ioo (weight θ) (weight φ),
      primitive q s c-primitive q s (weight θ) = instantonAction q s θ φ/2 ∧
      primitive q s (weight φ)-primitive q s c = instantonAction q s θ φ/2 := by
  have ha := action_eq h
  have hp := h.action_pos
  obtain ⟨hl,hr,hh⟩ := locations h
  obtain ⟨c,hc,he⟩ := level (q := q)
    (r := primitive q s (weight θ)+instantonAction q s θ φ/2) h.1.2 hl.1 hr.2 hh
      (by linarith only [hp]) (by linarith only [ha,hp])
  exact ⟨c,hc,by linarith only [he],by linarith only [he,ha]⟩

/-- The central portion of the barrier can be chosen strictly inside the wells
while retaining any prescribed fraction below one half of the action on each side. -/
theorem interior_levels (h : Wells q s θ φ) (hr : 0 < r)
    (hr' : r < instantonAction q s θ φ/2) :
    ∃ a c b, weight θ < a ∧ a < c ∧ c < b ∧ b < weight φ ∧
      primitive q s c-primitive q s a = r ∧ primitive q s b-primitive q s c = r := by
  obtain ⟨c,hc,h₁,h₂⟩ := median h
  obtain ⟨hl,hv,_⟩ := locations h
  obtain ⟨a,ha,ha'⟩ := level (q := q) (r := primitive q s c-r)
    h.1.2 hl.1 (hc.2.trans hv.2) hc.1 (by linarith only [h₁,hr']) (by linarith only [hr])
  obtain ⟨b,hb,hb'⟩ := level (q := q) (r := primitive q s c+r)
    h.1.2 (hl.1.trans hc.1) hv.2 hc.2 (by linarith only [hr]) (by linarith only [h₂,hr'])
  exact ⟨a,c,b,ha.1,ha.2,hb.1,hb.2,by linarith only [ha'],by linarith only [hb']⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
