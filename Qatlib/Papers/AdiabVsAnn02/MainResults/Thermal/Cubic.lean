/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Entropy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A tangent lower bound on each candidate sector

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- Slope of the q = 3 free energy at an interior point. -/
def slope (a u : ℝ) := 12-40*u+28*u^2+a*(log u-log (1-u))

/-- The polynomial part of this slope is the one in the actual
triple-penalty free energy. -/
theorem slope_deriv (ht : t ∈ Set.Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (freeEnergySym 3 a) (slope a t) t := by
  convert hasDerivAt_freeEnergySym 3 a t ht.1.ne' ht.2.ne using 1
  unfold slope
  ring

/-- The exact third-degree term is retained in the quadratic coefficient. -/
theorem support (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (ha : 0 ≤ a) (hc : 1 ≤ -20+28/3*(x+2*t)+a*curvature x t) :
    freeEnergySym 3 a t+slope a t*(x-t)+(x-t)^2 ≤ freeEnergySym 3 a x := by
  have he := mul_le_mul_of_nonneg_left (entropy_bound hx ht) ha
  have hg := mul_le_mul_of_nonneg_right hc (sq_nonneg (x-t))
  rw [freeEnergySym_eq_add,freeEnergySym_eq_add,slope,gSym,gSym]
  linarith only [he,hg]

/-- The two closed intervals that can contain global minima. -/
def sector (right : Bool) : Set ℝ :=
  if right then Set.Icc (1/2:ℝ) 1 else Set.Icc (0:ℝ) 0.18

/-- The two locations around which to evaluate the comparison. -/
def anchor (right : Bool) : ℝ :=
  if right then 0.675672324339 else 0.027243764901

/-- Both comparison points are in their respective domains. -/
theorem anchor_mem (right : Bool) : anchor right ∈ sector right := by
  cases right <;> norm_num [anchor,sector]

/-- Both sectors consist of admissible Hamming fractions. -/
theorem sector_sub (right : Bool) : sector right ⊆ Set.Icc (0:ℝ) 1 := by
  cases right <;> simp only [sector,Bool.false_eq_true,ite_false,ite_true]
  · exact Set.Icc_subset_Icc le_rfl (by norm_num)
  exact Set.Icc_subset_Icc (by norm_num) le_rfl

/-- A single anchor on either side controls the entire corresponding
sector at every temperature in the switching window. -/
theorem sector_support {right : Bool} (ha : 3 ≤ a) (hx : x ∈ sector right) :
    freeEnergySym 3 a (anchor right)+slope a (anchor right)*(x-anchor right)+
      (x-anchor right)^2 ≤ freeEnergySym 3 a x := by
  have ht : anchor right ∈ Set.Ioo (0:ℝ) 1 := by cases right <;> norm_num [anchor]
  apply support (sector_sub _ hx) ht (by linarith)
  cases right
  · have he := curvature_left hx (show anchor false ∈ Set.Icc (0.027:ℝ) 0.028 by
      norm_num [anchor])
    have hx' : 0 ≤ x := (sector_sub _ hx).1
    have ht' : 0.027 ≤ anchor false := by norm_num [anchor]
    nlinarith only [ha,he,hx',ht']
  have he := curvature_ge (sector_sub _ hx) ht
  have hx' : 1/2 ≤ x := hx.1
  have ht' : 0.675 ≤ anchor true := by norm_num [anchor]
  nlinarith only [ha,he,hx',ht']

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
