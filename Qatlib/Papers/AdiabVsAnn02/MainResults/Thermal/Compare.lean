/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Cross
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Ordering all minimizing weights across coexistence

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- A representative of the minimum on either side at coexistence. -/
def point (right : Bool) := Classical.choose (attained right transition)

/-- Both representatives are global minima, arbitrarily chosen from
their respective compact sets. -/
theorem point_spec (right : Bool) :
    point right ∈ sector right ∧ freeEnergySym 3 transition (point right) =
      bottom right transition ∧ Winner transition (point right) := by
  obtain ⟨hx,he⟩ := Classical.choose_spec (attained right transition)
  refine ⟨hx,he,of_sector hx he ?_⟩
  cases right
  · exact transition_spec.2.le
  exact transition_spec.2.ge

/-- Both weights are tightly enclosed at the critical temperature. -/
theorem point_close (right : Bool) : |point right-anchor right| ≤ 0.000000001 :=
  close ⟨transition_spec.1.1.le,transition_spec.1.2.le⟩
    (point_spec right).1 (point_spec right).2.1

/-- Separate the two weights without relying on a uniqueness argument. -/
theorem point_bounds : point false ∈ Set.Ioo (0.027:ℝ) 0.028 ∧
    point true ∈ Set.Ioo (0.675:ℝ) 0.676 := by
  have hu := abs_le.mp (point_close false)
  have hv := abs_le.mp (point_close true)
  norm_num [anchor] at hu hv
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- As the temperature increases, the negative binary entropy of any
optimal solution can only decrease. -/
theorem Winner.entropy_order (h : Winner a x) (k : Winner b y) (hab : a < b) :
    entropyTerm y ≤ entropyTerm x := by
  have hp : freeEnergySym 3 a x ≤ freeEnergySym 3 a y := h.2 k.1
  have hq : freeEnergySym 3 b y ≤ freeEnergySym 3 b x := k.2 h.1
  rw [freeEnergySym_eq_add,freeEnergySym_eq_add] at hp hq
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [hp,hq]

/-- Compare the distances from the nearer endpoint through the strictly
decreasing branch of the entropy. -/
theorem endpoint_order (hx : x ∈ Set.Icc (0:ℝ) (1/2))
    (hy : y ∈ Set.Icc (0:ℝ) (1/2)) (h : entropyTerm y ≤ entropyTerm x) : x ≤ y := by
  by_contra! hh
  exact h.not_gt (entropy_decreasing hy hx hh)

/-- Every global minimizer strictly below the transition is at or to
the left of the lower coexistence weight. -/
theorem Winner.below (h : Winner a x) (ha : a < transition) : x ≤ point false := by
  have hv := h.entropy_order (point_spec false).2.2 ha
  obtain ⟨hl,hu⟩ := point_bounds.1
  have he : point false ∈ Set.Icc (0:ℝ) (1/2) := ⟨by linarith,by linarith⟩
  rcases h.cases with hx|hx
  · have hh : x ≤ 0.18 := hx.2
    exact endpoint_order ⟨hx.1,by linarith⟩ he hv
  rw [← entropy_symm x] at hv
  obtain ⟨ha',hb'⟩ := hx
  have hh := endpoint_order (show 1-x ∈ Set.Icc (0:ℝ) (1/2) from
    ⟨by linarith,by linarith⟩) he hv
  linarith

/-- Every global minimizer above the transition lies strictly above
half and at or below the higher coexistence weight. -/
theorem Winner.above (h : Winner a x) (ha : transition < a) :
    1/2 < x ∧ x ≤ point true := by
  have hv := (point_spec true).2.2.entropy_order h ha
  obtain ⟨hl,hu⟩ := point_bounds.2
  have he : 1-point true ∈ Set.Icc (0:ℝ) (1/2) := ⟨by linarith,by linarith⟩
  rw [← entropy_symm (point true)] at hv
  rcases h.cases with hx|hx
  · have hh : x ≤ 0.18 := hx.2
    linarith only [hu,hh,endpoint_order he ⟨hx.1,by linarith⟩ hv]
  rw [← entropy_symm x] at hv
  obtain ⟨ha',hb'⟩ := hx
  have hh := endpoint_order he (show 1-x ∈ Set.Icc (0:ℝ) (1/2) from
    ⟨by linarith,by linarith⟩) hv
  exact ⟨ha',by linarith⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
