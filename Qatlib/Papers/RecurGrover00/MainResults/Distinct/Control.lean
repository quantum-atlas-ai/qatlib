/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Perturbation estimates for the frequency at distinct fixed phases
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Distinct

open Word Modes
open Real (pi sqrt sin cos)
variable {β γ w : ℝ}

/-- Nonnegative limiting angle in §IV.A. -/
def offset (β γ : ℝ) : ℝ := |β-γ|/2

/-- Fixed unequal angles in the printed range have a strictly positive
limiting sine. This also records why a nonzero separation is required. -/
theorem positive (hb : 0 < β) (hb' : β < 2*pi) (hg : 0 < γ) (hg' : γ < 2*pi)
    (hne : β ≠ γ) : 0 < offset β γ ∧ offset β γ < pi ∧ 0 < sin (offset β γ) := by
  have h₁ : 0 < offset β γ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have h₂ : offset β γ < pi := by
    have hu : |β-γ| < 2*pi := abs_lt.mpr ⟨by linarith,by linarith⟩
    unfold offset
    linarith
  exact ⟨h₁,h₂,Real.sin_pos_of_pos_of_lt_pi h₁ h₂⟩

/-- Unweighted limit of the cosine, including both orderings of the angles. -/
theorem limit_cos (β γ : ℝ) : cos (offset β γ) = cos ((β-γ)/2) := by
  rw [show offset β γ = |(β-γ)/2| by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)];rfl, Real.cos_abs]

/-- The cosine perturbation is uniformly at most twice the marked weight. -/
theorem cos_close (β γ : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1) :
    |cos (ω β γ w)-cos (offset β γ)| ≤ 2*w := by
  rw [characteristic β γ hw hu,cosine,limit_cos,show
    w * cos ((β+γ)/2) + (1-w)*cos ((β-γ)/2) - cos ((β-γ)/2) =
      w * (cos ((β+γ)/2) - cos ((β-γ)/2)) by ring, abs_mul,abs_of_nonneg hw]
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [abs_le]
  constructor <;> linarith [Real.neg_one_le_cos ((β+γ)/2),Real.neg_one_le_cos ((β-γ)/2),
    Real.cos_le_one ((β+γ)/2),Real.cos_le_one ((β-γ)/2)]

/-- A cosine estimate controls the sine if the limiting angle is interior. -/
theorem sin_distance {u v : ℝ} (hu : 0 ≤ sin u) (hv : 0 < sin v) :
    |sin u-sin v| * sin v ≤ 2*|cos u-cos v| := by
  have hh : (sin u-sin v)*(sin u+sin v) = (cos v+cos u)*(cos v-cos u) := by
    linarith [Real.sin_sq_add_cos_sq u,Real.sin_sq_add_cos_sq v]
  calc
    _ ≤ |sin u-sin v| * (sin u+sin v) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hu) (abs_nonneg _)
    _ = |cos v+cos u| * |cos u-cos v| := by
      rw [← abs_of_nonneg (add_nonneg hu hv.le),← abs_mul,hh,abs_mul,abs_sub_comm (cos v)]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by
      linarith [Real.abs_cos_le_one u,Real.abs_cos_le_one v])) (abs_nonneg _)

end Qatlib.Papers.RecurGrover00.MainResults.Distinct
