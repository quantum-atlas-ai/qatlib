/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The first minimum is on the right of half weight

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Filter Set
open scoped Topology ContDiff
variable {s t x y z r C θ φ : ℝ}

namespace Profiles



/-- On a fixed strip immediately to the left of one half the leading
cost is bounded below by its value at the centre. -/
theorem strip (ha : 9/20 ≤ x) (hb : x ≤ 1/2) : shape (1/2) ≤ shape x := by
  have hp : 0 < x := by linarith
  rw [formula (by norm_num : (0:ℝ)<1/2),formula hp,exp_le_exp]
  have h : 0 ≤ 10*x^2-2*x-1 := by nlinarith [sq_nonneg (x-9/20)]
  have e := mul_nonneg (by linarith : 0 ≤ 1-2*x) h
  field_simp
  linarith

/-- This parameter is positive, below one, and makes the cost term
smaller than the potential increase away from the middle strip. -/
def start (C : ℝ) := 1/(100*C+2)

/-- Time comparison for any choice of positive scaling. -/
theorem early (hc : 0 < C) : 0 < start C ∧ start C < 1 ∧
    100*start C*C < 1-start C := by
  have h : 0 < 100*C+2 := by positivity
  unfold start
  refine ⟨by positivity,(div_lt_one h).mpr (by linarith),?_⟩
  field_simp
  linarith

/-- Every angle in the left half has energy at least the central value
at the chosen initial time. -/
theorem first_left (hc : 0 < C) (ha : 0 ≤ θ) (hb : θ ≤ π/2) :
    V C (start C) (π/2) ≤ V C (start C) θ := by
  obtain ⟨hs,ht,he⟩ := early hc
  have hd := sub_pos.mpr ht
  have hh : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hb⟩
  have hx := sub_nonneg.mpr (sin_le_one θ)
  have hy := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hd.le) hx
  simp only [V,Profile.potential,sin_pi_div_two,cos_pi_div_two,sub_zero,sub_self,mul_zero,zero_add]
  rcases le_total (cos θ) (1/10) with h|h
  · have hu := strip (by linarith : 9/20 ≤ (1-cos θ)/2) (by linarith)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hc.le) hs.le).trans
      (le_add_of_nonneg_left hy)
  have hs' : sin θ ≤ 199/200 := by nlinarith [sin_sq_add_cos_sq θ]
  have hv : 0 ≤ shape ((1-cos θ)/2) := mul_nonneg (expNegInvGlue.nonneg _) (exp_pos _).le
  have hu : shape (1/2) ≤ 1 := by
    rw [formula (by norm_num : (0:ℝ) < 1/2),exp_le_one_iff]
    norm_num
  have hw := mul_le_mul_of_nonneg_left hu (mul_pos hs hc).le
  linarith only [hw,he,mul_le_mul_of_nonneg_left hs' hd.le,
    mul_nonneg hs.le (mul_nonneg hc.le hv)]

/-- Any minimizer starts strictly on the other side. -/
theorem on_right (hc : 0 < C) (h : best C (start C) θ) : π/2 < θ := by
  exact lt_of_not_ge fun e => (barrier hc (early hc).1 h).not_ge (first_left hc h.1.1 e)

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
