/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.DyadicValue.Digits

@[expose] public section

/-!
# Componentwise truncation and its precision guarantee
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.DyadicValue

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults

variable {D d n b l m : ℕ} {M x : ℝ} {z : ℂ}

/-- Signed truncation toward zero. -/
def truncate (M : ℝ) (b : ℕ) (x : ℝ) :=
  if x < 0 then -(step M b * magnitude M b x) else step M b * magnitude M b x

theorem magnitude_zero (M : ℝ) (b : ℕ) : magnitude M b 0 = 0 := by
  simp [magnitude]

theorem zero (M : ℝ) (b : ℕ) : truncate M b 0 = 0 := by
  simp [truncate,magnitude_zero]

theorem odd (M : ℝ) (b : ℕ) (x : ℝ) :
    truncate M b (-x) = -truncate M b x := by
  have he : magnitude M b (-x) = magnitude M b x := by simp [magnitude]
  rcases lt_trichotomy x 0 with h|h|h
  · simp [truncate,he,h,not_lt.mpr h.le]
  · subst x
    simp [zero]
  · simp [truncate,he,h,not_lt.mpr h.le]

theorem residue (h : 0 < M) (b : ℕ) (x : ℝ) :
    0 ≤ |x| - step M b * magnitude M b x ∧
      |x| - step M b * magnitude M b x < step M b := by
  have hs := positive h b
  have hu : (magnitude M b x:ℝ) ≤ |x|/step M b :=
    Nat.floor_le (div_nonneg (abs_nonneg _) hs.le)
  have hv : |x|/step M b < (magnitude M b x:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hs] at hu
  rw [div_lt_iff₀ hs] at hv
  constructor <;> linarith

theorem error (h : 0 < M) (b : ℕ) (x : ℝ) :
    |truncate M b x - x| < step M b := by
  obtain ⟨hu,hv⟩ := residue h b x
  by_cases hx : x < 0
  · rw [abs_of_neg hx] at hu hv
    rw [truncate,ite_eq_left hx,abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (not_lt.mp hx)] at hu hv
    rw [truncate,ite_eq_right hx,abs_of_nonpos (by linarith)]
    linarith

/-- The total unsigned binary coefficient mass stays below twice
the scale regardless of the number of precision bits. -/
theorem weights (h : 0 < M) (b : ℕ) :
    (∑ i : Fin (b+1), step M b * 2^i.val) ≤ 2*M := by
  rw [←Finset.mul_sum]
  have hh := mass (b+1)
  have hw := mul_le_mul_of_nonneg_left (show
    (∑ i : Fin (b+1), (2:ℝ)^i.val) ≤ 2^(b+1) by linarith) (positive h b).le
  rw [pow_succ,←mul_assoc,step,div_mul_cancel₀ _ (by positivity),mul_comm M] at hw
  exact hw

end Qatlib.Papers.LindbladSim16.MainResults.DyadicValue
