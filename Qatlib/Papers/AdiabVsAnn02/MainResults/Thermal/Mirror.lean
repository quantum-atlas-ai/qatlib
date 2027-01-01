/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Minima
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Separating the two allowed regions by reflecting the binary weight

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- The derivative in the open interval vanishes at a global minimum. -/
theorem Winner.critical (h : Winner a x) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    slope a x = 0 :=
  (h.2.isLocalMin (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero (slope_deriv hx a)

/-- Half the bits is never a finite-temperature minimizer. -/
theorem Winner.ne_half (h : Winner a x) : x ≠ 1/2 := by
  rintro rfl
  have he := h.critical (by norm_num)
  norm_num [slope] at he

/-- Reflection leaves the entropy unchanged. The odd part of the cost
can therefore exclude entire intervals at every temperature. -/
theorem Winner.mirror (h : Winner a x) :
    (2*x-1)*(7*(2*x-1)^2-3) ≤ 0 := by
  have hx : 1-x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr h.1.2,sub_le_self _ h.1.1⟩
  have he : freeEnergySym 3 a x ≤ freeEnergySym 3 a (1-x) := h.2 hx
  rw [freeEnergySym_eq_add,freeEnergySym_eq_add,entropy_symm,gSym,gSym] at he
  linarith only [he]

/-- Every global minimizer belongs to one of the two sectors. On the
right its distance to the endpoint is bounded below as well. -/
theorem Winner.cases (h : Winner a x) :
    x ∈ sector false ∨ x ∈ Set.Ioo (1/2:ℝ) 0.84 := by
  rcases lt_or_gt_of_ne h.ne_half with hl|hr
  · left
    refine ⟨h.1.1,?_⟩
    by_contra! hx
    have hu : 7*(2*x-1)^2-3 < 0 := by
      nlinarith only [mul_neg_of_pos_of_neg (show 0 < 2*x-1+0.64 by linarith)
        (show 2*x-1 < 0 by linarith),hl,hx]
    exact (not_lt.mpr h.mirror) (mul_pos_of_neg_of_neg (by linarith) hu)
  right
  refine ⟨hr,?_⟩
  by_contra! hx
  have hp : 0.68 ≤ 2*x-1 := by linarith
  have hu : 0 < 7*(2*x-1)^2-3 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hp 2]
  exact (not_lt.mpr h.mirror) (mul_pos (by linarith) hu)

/-- A point attaining the smaller of the two sector values is a
global minimizer, including in the equality case. -/
theorem of_sector {right : Bool} (hx : x ∈ sector right)
    (he : freeEnergySym 3 a x = bottom right a) (h : bottom right a ≤ bottom (!right) a) :
    Winner a x := by
  obtain ⟨y,hy⟩ := winner_exists a
  have hu : bottom right a ≤ freeEnergySym 3 a y := by
    rcases hy.cases with hl|hr
    · cases right
      · exact bottom_le _ hl
      exact h.trans (bottom_le _ hl)
    have hh := bottom_le a (show y ∈ sector true from ⟨hr.1.le,hy.1.2⟩)
    cases right
    · exact h.trans hh
    exact hh
  exact ⟨sector_sub _ hx,fun _ hz => he.le.trans (hu.trans (hy.2 hz))⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
