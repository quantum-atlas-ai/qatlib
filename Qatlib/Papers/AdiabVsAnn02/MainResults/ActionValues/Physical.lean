/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Cubic
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cubic associated to the actual triple Hamiltonian
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

open Triple ActionRate

variable {q : ℕ} {s a b x θ φ : ℝ}

/-- Divide the limiting diagonal excess by four times the transverse
strength. Its intersection with the semicircle describes the wells. -/
def auxiliary (q : ℕ) (s : ℝ) : Cubic :=
  ⟨s/(1-s)*(q-2/3),s/(1-s)*(1-2*q),s/(1-s)*q,1/2-bottom q s/(4*(1-s))⟩

/-- The leading coefficient is positive for every original integer q. -/
theorem leading (hq : 3 ≤ q) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    0 < (auxiliary q s).A := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast hq
  exact mul_pos (div_pos hs.1 (sub_pos.mpr hs.2)) (by linarith only [h])

/-- Exact identity between the cubic and the scaled potential. -/
theorem height (q : ℕ) (hs : s < 1) (x : ℝ) :
    (auxiliary q s).value x = √(arc x)+(V q s x-bottom q s)/(4*(1-s)) := by
  have ht := (sub_pos.mpr hs).ne'
  simp only [Cubic.value,auxiliary,V,K,arc,gSym]
  field_simp
  ring

/-- The polynomial lies on or above the upper semicircle. -/
theorem dominates (q : ℕ) (hs : s < 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    √(arc x) ≤ (auxiliary q s).value x := by
  rw [height q hs x]
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (bottom_le q s hx))
    (mul_pos (by norm_num) (sub_pos.mpr hs)).le)

/-- At a minimizing weight the upper semicircle and cubic coincide. -/
theorem touches (hs : s < 1) (hb : Best q s x) :
    (auxiliary q s).value x = √(arc x) := by
  rw [height q hs x,hb.value,sub_self,zero_div,add_zero]

/-- Normalize the cubic slope by the same kinetic coefficient. -/
theorem derivative (q : ℕ) (hs : s < 1) (x : ℝ) :
    (auxiliary q s).slope x = s*grad q x/(4*(1-s)) := by
  have ht := (sub_pos.mpr hs).ne'
  simp only [Cubic.slope,auxiliary,grad]
  field_simp
  ring

/-- Stationarity supplies the first-order part of the contact. -/
theorem contact (hs : s ∈ Set.Ioo (0:ℝ) 1) (hb : Best q s x) :
    (auxiliary q s).Contact x := by
  have hx := inner hs hb
  have hy : 0 < arc x := mul_pos hx.1 (sub_pos.mpr hx.2)
  unfold Cubic.Contact
  rw [touches hs.2 hb,sq_sqrt hy.le,derivative q hs.2 x]
  refine ⟨rfl,?_⟩
  have he := stationary hx hb
  have hr := (sqrt_pos.mpr hy).ne'
  have ht := (sub_pos.mpr hs.2).ne'
  unfold Triple.slope at he
  unfold arc at hr ⊢
  field_simp at he ⊢
  linarith only [he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
