/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.LowTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict sign changes in the two low energy intervals

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

/-- Midpoint of the magnitude bracket, shifted inwards. -/
def innerPoint (z : ℝ) := Real.sqrt 6 - 80*z^2

/-- Same magnitude shifted outwards. -/
def outerPoint (z : ℝ) := Real.sqrt 6 + 80*z^2

/-- Both intervals have nonzero width and remain in the certified box. -/
theorem magnitude (hz : 0 < z) (hb : z ≤ 1/20) :
    1 < innerPoint z ∧ innerPoint z < outerPoint z ∧ outerPoint z < 3 := by
  have ht : 80*z^2 ≤ 1/5 := by nlinarith
  have h₁ : 2 < Real.sqrt 6 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),Real.sqrt_nonneg 6]
  have h₂ : Real.sqrt 6 < 5/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  rw [innerPoint,outerPoint]
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,ht,sq_pos_of_pos hz]

/-- At both inner endpoints the determinant is strictly negative. -/
theorem inside (hz : 0 < z) (hb : z ≤ 1/20)
    (h : s = innerPoint z ∨ s = -innerPoint z) : scaled z (level z s) < 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := magnitude hz hb
  have hs : |s| ≤ 3 := by
    rw [abs_le]
    rcases h with h|h <;> constructor <;> linarith
  have ht := (abs_le.mp (low_bound (z:=z) (by rwa [abs_of_pos hz]) hs)).2
  have he : s^2 = 6 - 80*z^2*(2*Real.sqrt 6-80*z^2) := by
    have hq : s^2 = (innerPoint z)^2 := by rcases h with rfl|rfl <;> simp
    rw [hq,innerPoint]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have hl : 7/2 ≤ 2*Real.sqrt 6 - 80*z^2 := by
    have hu : 2 ≤ Real.sqrt 6 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),Real.sqrt_nonneg 6]
    nlinarith
  rw [low_expansion]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  linarith only [he,sq_pos_of_pos hz,mul_le_mul_of_nonneg_left ht (sq_nonneg z),
    mul_le_mul_of_nonneg_left hl (sq_nonneg z)]

/-- At both outer endpoints the determinant is strictly positive. -/
theorem outside (hz : 0 < z) (hb : z ≤ 1/20)
    (h : s = outerPoint z ∨ s = -outerPoint z) : 0 < scaled z (level z s) := by
  obtain ⟨h₁,h₂,h₃⟩ := magnitude hz hb
  have hs : |s| ≤ 3 := by
    rw [abs_le]
    rcases h with h|h <;> constructor <;> linarith
  have ht := (abs_le.mp (low_bound (z:=z) (by rwa [abs_of_pos hz]) hs)).1
  have he : s^2 = 6 + 80*z^2*(2*Real.sqrt 6+80*z^2) := by
    have hq : s^2 = (outerPoint z)^2 := by rcases h with rfl|rfl <;> simp
    rw [hq,outerPoint]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have hl : 4 ≤ 2*Real.sqrt 6 + 80*z^2 := by
    have hu : 2 ≤ Real.sqrt 6 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),Real.sqrt_nonneg 6]
    nlinarith
  rw [low_expansion]
  refine mul_pos (by positivity) ?_
  linarith only [he,sq_pos_of_pos hz,mul_le_mul_of_nonneg_left ht (sq_nonneg z),
    mul_le_mul_of_nonneg_left hl (sq_nonneg z)]

/-- The highest of the four endpoints remains below the designated cutoff. -/
theorem cutoff (hz : 0 < z) (hb : z ≤ 1/20) : level z (outerPoint z) < -5/6 := by
  have h := level_order hz (magnitude hz hb).2.2
  have he : level z 3 < -5/6 := by
    rw [level,axis]
    have h₂ := pow_le_pow_left₀ hz.le hb 3
    have h₃ := pow_le_pow_left₀ hz.le hb 4
    linarith only [sq_nonneg z,h₂,h₃]
  exact h.trans he

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
