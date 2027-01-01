/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Remainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entrywise comparison with the unscaled Figure 7a approximation

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

/-- The approximating magnitudes have explicit lower bounds. -/
theorem lower (hn : 16 ≤ n) : (Real.sqrt n)⁻¹ ≤ small n ∧
    Real.sqrt n ≤ outer n ∧ Real.sqrt n ≤ cross n := by
  have hp : 0 < n := by linarith
  have hs : 0 < Real.sqrt n := by positivity
  have h₁ : (1:ℝ) ≤ Real.sqrt 6 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),Real.sqrt_nonneg 6]
  have h₂ : (1:ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have h₃ : (1:ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have hc : 6 ≤ n := by linarith
  rw [small,(factor hc).1,(factor hc).2]
  refine ⟨?_,?_,?_⟩
  · rw [← one_div,div_le_div_iff_of_pos_right hs]
    linarith
  · have ht : (3:ℝ)/2 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Real.sq_sqrt hp.le,mul_le_mul_of_nonneg_right ht
      (by linarith : 0 ≤ 2*n-3),hn]
  rw [le_div_iff₀ hs,Real.mul_self_sqrt hp.le]
  nlinarith only [hn,mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ 2*n-13)]

private theorem square_bound {a b L c : ℝ} (hb : 0 ≤ b) (h : L ≤ a)
    (he : |a^2-b^2| ≤ c) : |b-a| * L ≤ c := by
  rw [sq_sub_sq,abs_mul,mul_comm] at he
  rw [abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left
    ((h.trans (le_add_of_nonneg_right hb)).trans (le_abs_self _)) (abs_nonneg _)).trans he

/-- Three corrected radical terms have individual errors of order n to
the power −3/2, including the inter-block transition. -/
theorem radical_bounds (hn : 16 ≤ n) :
    |full n 0 1-small n| ≤ 216/(n*Real.sqrt n) ∧
    |full n 0 3-outer n| ≤ 64/(n*Real.sqrt n) ∧
    |full n 2 3 - -cross n| ≤ 512/(n*Real.sqrt n) := by
  obtain ⟨h₁,h₂,h₃⟩ := signs hn
  obtain ⟨a,b,c⟩ := lower hn
  have hp : 0 < n := by linarith
  have hs : 0 < Real.sqrt n := by positivity
  refine ⟨?_,?_,?_⟩
  · have ht := mul_le_mul_of_nonneg_right
      (square_bound h₁ a (first_square_error hn)) hs.le
    rw [mul_assoc,inv_mul_cancel₀ hs.ne',mul_one] at ht
    refine ht.trans_eq ?_
    field_simp
    rw [Real.sq_sqrt hp.le]
  · rw [← div_div,le_div_iff₀ hs]
    exact square_bound h₂ b (outer_square_error hn)
  rw [← abs_neg,neg_sub,← div_div,le_div_iff₀ hs]
  rw [show -cross n - full n 2 3 = -(full n 2 3) - cross n by ring]
  exact square_bound h₃ c (cross_square_error hn)

/-- The diagonal remainder formulas expose exactly which entries differ
from the leading isolated scalar levels. -/
theorem diagonals (hn : 16 ≤ n) :
    full n 1 1 = 3*n-9-18/(n^2+2) ∧
    full n 2 2 = 2*n-17+36/(n+4) ∧
    full n 3 3 = n-2-36/(n+4)+18/(n^2+2) := by
  unfold full
  rw [transformed]
  simp only [Real.sq_sqrt (by linarith : 0 ≤ n+4),Real.sq_sqrt (by positivity : 0 ≤ n^2+2)]
  exact ⟨rfl,rfl,rfl⟩

/-- All three diagonal errors are uniformly bounded by 54/n. -/
theorem diagonal_bounds (hn : 16 ≤ n) :
    |full n 1 1-(3*n-9)| ≤ 54/n ∧
    |full n 2 2-(2*n-17)| ≤ 54/n ∧
    |full n 3 3-(n-2)| ≤ 54/n := by
  have hp : 0 < n := by linarith
  have ha : 18/(n^2+2) ≤ 18/n :=
    div_le_div_of_nonneg_left (by norm_num) hp (by nlinarith)
  have hb : 36/(n+4) ≤ 36/n :=
    div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
  have hc : 0 < 1/n := by positivity
  have hd : 0 < 18/(n^2+2) := by positivity
  have he : 0 < 36/(n+4) := by positivity
  obtain ⟨h₁,h₂,h₃⟩ := diagonals hn
  rw [h₁,h₂,h₃]
  simp only [div_eq_mul_inv] at ha hb hc hd he ⊢
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [ha,hb,hc,hd,he]

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
