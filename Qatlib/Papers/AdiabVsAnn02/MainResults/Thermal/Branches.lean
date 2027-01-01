/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Curvature
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exactly two global wells at coexistence and one everywhere else

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- Every winning point at coexistence belongs to the small
neighborhood of its side's trial. -/
theorem tight {right : Bool} (h : Winner transition x) (hx : x ∈ sector right) :
    |x-anchor right| ≤ 0.000000001 := by
  apply close ⟨transition_spec.1.1.le,transition_spec.1.2.le⟩ hx
  refine le_antisymm ?_ (bottom_le _ hx)
  obtain ⟨y,hy,he⟩ := attained right transition
  exact le_trans (h.2 (sector_sub _ hy)) he.le

/-- Every lower-side minimizer lies in the local region where an
interior stationarity test controls the singular logarithm. -/
theorem Winner.left (h : Winner a x) (hx : x < 1/2) : x ≤ 0.028 := by
  rcases lt_trichotomy a transition with ha|ha|ha
  · exact (h.below ha).trans point_bounds.1.2.le
  · subst a
    rcases h.cases with hl|hl
    · have hv := (abs_le.mp (tight h hl)).2
      norm_num [anchor] at hv
      linarith
    exact (not_lt.mpr hx.le hl.1).elim
  exact (not_lt.mpr hx.le (h.above ha).1).elim

/-- A right-side winner requires a temperature greater than three. -/
theorem Winner.hot (h : Winner a x) (hx : 1/2 < x) : 3 < a := by
  rcases lt_or_ge a transition with ha|ha
  · linarith only [h.below ha,point_bounds.1.2,hx]
  exact (ordered.1.trans transition_spec.1.1).trans_le ha

/-- Two distinct minimizing points span the central half-weight. -/
theorem Winner.opposite (h : Winner a x) (k : Winner a y) (ha : 0 < a)
    (he : x < y) : x < 1/2 ∧ 1/2 < y := by
  have hu := h.interior ha
  have hv := k.interior ha
  have hn : ¬ (∀ t ∈ Set.Icc x y, 0 < second a t) := by
    intro hs
    have hh := ordered_slope hu hv he hs
    rw [h.critical hu,k.critical hv] at hh
    exact lt_irrefl _ hh
  constructor
  · by_contra! hx
    apply hn
    intro t ht
    exact second_right ⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩ (hx.trans ht.1)
      (h.hot (lt_of_le_of_ne hx h.ne_half.symm))
  by_contra! hy
  have hl := k.left (lt_of_le_of_ne hy k.ne_half)
  have hh := lower_scale ha.le hv.1 hl (k.critical hv)
  apply hn
  intro t ht
  exact second_left ⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩
    (by linarith only [hh,ht.2])

/-- A global minimizer is unique at each positive temperature other
than the coexistence temperature. -/
theorem unique_winner (ha : 0 < a) (hne : a ≠ transition) : ∃! x, Winner a x := by
  obtain ⟨x,hx⟩ := winner_exists a
  have he {x y : ℝ} (h : Winner a x) (k : Winner a y) (hu : x < y) : False := by
    obtain ⟨hl,hr⟩ := h.opposite k ha hu
    rcases lt_or_gt_of_ne hne with h₁|h₁
    · linarith only [hr,k.below h₁,point_bounds.1.2]
    linarith only [hl,(h.above h₁).1]
  refine ⟨x,hx,?_⟩
  intro y hy
  exact le_antisymm (not_lt.mp (he hx hy)) (not_lt.mp (he hy hx))

/-- The full minimizing set at coexistence consists of exactly the
two certified, distinct points. -/
theorem critical_pair (x : ℝ) : Winner transition x ↔ x = point false ∨ x = point true := by
  have hp : 0 < transition := by linarith only [transition_digits.1]
  have hu := (point_spec false).2.2
  have hv := (point_spec true).2.2
  obtain ⟨ha,hb⟩ := point_bounds
  constructor
  · intro h
    rcases lt_or_gt_of_ne h.ne_half with hl|hl
    · left
      rcases lt_trichotomy x (point false) with hd|hd|hd
      · linarith only [ha.2,(h.opposite hu hp hd).2]
      · exact hd
      linarith only [hl,(hu.opposite h hp hd).2]
    right
    rcases lt_trichotomy x (point true) with hd|hd|hd
    · linarith only [hl,(h.opposite hv hp hd).1]
    · exact hd
    linarith only [hb.1,(hv.opposite h hp hd).1]
  rintro (rfl|rfl)
  · exact hu
  exact hv

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
