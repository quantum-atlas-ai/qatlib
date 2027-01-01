/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict separation of every pair of competing kinetic energies
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- The initial potential has its only minimizer at the central layer. -/
theorem initial_best (hb : Best q 0 u) : u = 1/2 := by
  by_contra h
  have hh := hb.2 (1/2) (by constructor <;> norm_num)
  simp only [V,sub_zero,one_mul,zero_mul,add_zero,middle] at hh
  exact (K_pos h).not_ge hh

/-- The terminal cubic has a unique zero at the left endpoint. -/
theorem final_best (hb : Best q 1 u) : u = 0 := by
  have hh := hb.2 0 (Set.left_mem_Icc.mpr zero_le_one)
  simp only [V,sub_self,zero_mul,one_mul,zero_add,gSym_zero] at hh
  rcases hb.1.2.eq_or_lt with h|h
  · rw [h] at hh
    norm_num [gSym] at hh
  exact le_antisymm (le_of_not_gt (fun hp => (gSym_pos _ (Nat.cast_nonneg q) u hp h).not_ge hh))
    hb.1.1

/-- The reference kinetic energy is strictly between zero and two. -/
theorem ridge_range (hq : 3 ≤ q) : ridge q ∈ Set.Ioo (0:ℝ) 2 := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < 3*(q:ℝ)-2 := by linarith
  have h₁ : √(1/(3*(q:ℝ)-2)) < 1/2 :=
    (Real.sqrt_lt' (by norm_num)).mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have h₂ : 0 < √(1/(3*(q:ℝ)-2)) := by positivity
  unfold ridge
  constructor <;> linarith

private theorem reflected_cost_le (hs : 0 < s) (hb : Best q s u) :
    (2*u-1)*(1-(3*(q:ℝ)-2)*(u*(1-u))) ≤ 0 := by
  have hr : 1-u ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hb.1.2,sub_le_self _ hb.1.1⟩
  apply le_of_mul_le_mul_left _ hs
  linarith only [reflect q s u,hb.2 _ hr]

/-- Every minimum to the left of the center has kinetic energy
strictly above the reflection threshold. -/
theorem above (hq : 3 ≤ q) (hs : 0 ≤ s) (hb : Best q s u) (hu : u < 1/2) :
    ridge q < K u := by
  rcases hs.eq_or_lt with h|h
  · subst s
    exact ((initial_best hb).not_lt hu).elim
  have h₁ := nonneg_of_mul_nonpos_right (reflected_cost_le h hb) (by linarith : 2*u-1 < 0)
  have h₂ : (3*(q:ℝ)-2)*(u*(1-u)) < 1 :=
    lt_of_le_of_ne (sub_nonneg.mp h₁) (unequal hq h hb)
  have hp : 0 < 3*(q:ℝ)-2 := by linarith only [show (3:ℝ) ≤ q by exact_mod_cast hq]
  have hx : √(u*(1-u)) < √(1/(3*(q:ℝ)-2)) := sqrt_lt_sqrt (mul_nonneg hb.1.1 (sub_nonneg.mpr hb.1.2))
    ((lt_div_iff₀ hp).mpr (by linarith only [h₂]))
  unfold K ridge
  linarith only [hx]

/-- No minimum lies between the finite proof cut and the center
unless it is the initial central minimum. -/
theorem right_of_cut (hq : 3 ≤ q) (hs : 0 < s) (hb : Best q s u) (hu : 37/80 ≤ u) :
    1/2 < u := by
  refine lt_of_le_of_ne ?_ (fun he => no_middle hq hs (he.symm ▸ hb))
  by_contra! h
  have h₁ := nonneg_of_mul_nonpos_right (reflected_cost_le hs hb) (by linarith : 2*u-1 < 0)
  have h₂ : (7:ℝ) ≤ 3*(q:ℝ)-2 := by linarith only [show (3:ℝ) ≤ q by exact_mod_cast hq]
  have h₃ := mul_le_mul hu (show 1/2 ≤ 1-u by linarith) (by norm_num) hb.1.1
  linarith only [mul_le_mul h₂ h₃ (by norm_num) (by linarith),h₁]

/-- Every minimum in the right-hand support has kinetic energy
strictly below the reflection threshold. -/
theorem below (hq : 3 ≤ q) (hs : 0 ≤ s) (hb : Best q s u) (hu : 37/80 ≤ u) :
    K u < ridge q := by
  rcases hs.eq_or_lt with h|h
  · subst s
    rw [initial_best hb,middle]
    exact (ridge_range hq).1
  have hh := right_of_cut hq h hb hu
  have h₁ := nonpos_of_mul_nonpos_right (reflected_cost_le h hb) (by linarith : 0 < 2*u-1)
  have h₂ : 1 < (3*(q:ℝ)-2)*(u*(1-u)) :=
    lt_of_le_of_ne (sub_nonpos.mp h₁) (unequal hq h hb).symm
  have hp : 0 < 3*(q:ℝ)-2 := by linarith only [show (3:ℝ) ≤ q by exact_mod_cast hq]
  have hx : √(1/(3*(q:ℝ)-2)) < √(u*(1-u)) := sqrt_lt_sqrt (show 0 ≤ 1/(3*(q:ℝ)-2) by positivity)
    ((div_lt_iff₀ hp).mpr (by linarith only [h₂]))
  unfold K ridge
  linarith only [hx]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
