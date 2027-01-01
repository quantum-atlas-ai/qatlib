/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SpineGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The rational site and leaf potentials of equation (8)

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ}


namespace Caterpillar

/-- The linear part of the potential at the interior spine sites, including the apex. -/
def valley (k j : ℕ) : ℝ := -(1/2) - j/(4*((k:ℝ)+2))

/-- The coefficient multiplying the adjacent spine amplitude on an outer leaf. -/
def ratio (i : Fin (k+1)) : ℝ :=
  (if i.val = 0 then 11/12 else 2/3) - ((i.val:ℝ)+1)/(8*((k:ℝ)+2))

/-- The full potential on all vertices. At the two central leaves a = 1/8. -/
def cost : Tree k → ℝ
  | .inl none => valley k (k+2)
  | .inl (some _) => 7
  | .inr (_,none) => 0
  | .inr (_,some (i,none)) => valley k (i.val+1)
  | .inr (_,some (i,some _)) => 1/ratio i - 1

/-- Every interior spine potential is strictly below the endpoint potential. -/
theorem valley_neg (k j : ℕ) : valley k j < 0 := by
  unfold valley
  have h : 0 ≤ (j:ℝ)/(4*((k:ℝ)+2)) := by positivity
  linarith

/-- The exact depth of the funnel. -/
theorem valley_base (k : ℕ) : valley k (k+2) = -(3/4) := by
  unfold valley
  push_cast
  field_simp
  ring

/-- Strict decrease in the index of a spine site. -/
theorem valley_drop (k : ℕ) {i j : ℕ} (h : i < j) : valley k j < valley k i := by
  unfold valley
  exact sub_lt_sub_left (div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)) _

/-- The exceptional first leaf and all later leaves have positive, smaller amplitudes. -/
theorem ratio_range (i : Fin (k+1)) : 1/2 < ratio i ∧ ratio i < 1 := by
  have hi : (i.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have h : ((i.val:ℝ)+1)/(8*((k:ℝ)+2)) < 1/8 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have h0 : 0 < ((i.val:ℝ)+1)/(8*((k:ℝ)+2)) := by positivity
  unfold ratio
  split <;> constructor <;> linarith

/-- The noncentral leaves all have strictly positive potential. -/
theorem leaf_pos (s : Bool) (i : Fin (k+1)) (b : Bool) : 0 < cost (leaf s i b) := by
  have ha := ratio_range i
  rw [cost]
  apply sub_pos.mpr
  rw [lt_div_iff₀ (by linarith : 0 < ratio i),one_mul]
  exact ha.2

/-- Cost after one step away from the center. -/
theorem outer_cost (s : Bool) (i : Fin (k+1)) : cost (beam s i) < cost (prev s i) := by
  rw [cost,prev]
  split
  · rw [cost]
    exact valley_drop _ (by dsimp only; omega)
  · rw [cost]
    exact valley_neg _ _

/-- Cost after one step towards the center. -/
theorem inner_cost (s : Bool) (i : Fin (k+1)) : cost (inward s i) < cost (beam s i) := by
  rw [cost,inward]
  split
  · rw [cost]
    exact valley_drop _ (by dsimp only; omega)
  · rw [cost]
    exact valley_drop _ (by omega)

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
