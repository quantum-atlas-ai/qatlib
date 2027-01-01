/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Admissible last-step angles and the sign issue on page 12
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Phases

open scoped Classical
open Real (sqrt pi)

open Real (sin cos)

variable {θ α φ ϕ : ℝ} {m : ℕ}

/-- Ideal real number of standard iterations. -/
def ideal (θ : ℝ) := pi / (4*θ) - 1/2

def startAngle (θ : ℝ) (m : ℕ) := (2*(m:ℝ)+1)*θ

theorem ideal_positive (hp : 0 < θ) (hu : θ < pi/2) : 0 < ideal θ := by
  rw [ideal,sub_pos,lt_div_iff₀ (by positivity)]
  linarith only [hu]

theorem ideal_eq (hp : 0 < θ) :
    (2*ideal θ+1)*θ = pi/2 := by
  unfold ideal
  field_simp
  ring

theorem at_floor (hp : 0 < θ) (hu : θ < pi/2)
    (h : (⌊ideal θ⌋₊:ℝ) ≠ ideal θ) :
    θ ≤ startAngle θ ⌊ideal θ⌋₊ ∧ startAngle θ ⌊ideal θ⌋₊ < pi/2 ∧
    pi/2 < 2*θ + startAngle θ ⌊ideal θ⌋₊ := by
  have hl := (Nat.floor_le (ideal_positive hp hu).le).lt_of_ne h
  have hh := Nat.lt_floor_add_one (ideal θ)
  unfold startAngle
  exact ⟨by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) ⌊ideal θ⌋₊) hp.le],
    by nlinarith only [ideal_eq hp,mul_lt_mul_of_pos_right hl hp],
    by nlinarith only [ideal_eq hp,mul_lt_mul_of_pos_right hh hp]⟩

/-- The correct bound is stated without division by cos(2θ). It therefore
covers θ = π/4, and uses its absolute value when θ > π/4. -/
theorem final_margin (hp : 0 < θ) (hu : θ < pi/2) (h₁ : θ ≤ α)
    (h₂ : α < pi/2) (h₃ : pi/2 < 2*θ+α) :
    0 < cos α / sin α ∧ cos α / sin α * |cos (2*θ)| < sin (2*θ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (hp.trans_le h₁) (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo (x:=α) ⟨by linarith,h₂⟩
  have hl := Real.cos_pos_of_mem_Ioo (x:=2*θ-α) ⟨by linarith,by linarith⟩
  have hh := Real.cos_pos_of_mem_Ioo (x:=2*θ+α-pi) ⟨by linarith,by linarith⟩
  rw [Real.cos_sub_pi,Real.cos_add] at hh
  rw [Real.cos_sub] at hl
  refine ⟨div_pos hc hs,?_⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ hs]
  rcases le_total 0 (cos (2*θ)) with h|h
  · rw [abs_of_nonneg h]
    linarith only [hh]
  · rw [abs_of_nonpos h]
    linarith only [hl]

/-- The printed *signed* comparison fails on a valid nonintegral
instance. The ideal count is exactly one quarter at θ = π/3. -/
theorem signed_counterexample :
    0 < pi/3 ∧ pi/3 < pi/2 ∧ ideal (pi/3) = 1/4 ∧ ⌊ideal (pi/3)⌋₊ = 0 ∧
    Real.tan (2*(pi/3)) < 0 ∧ 0 < cos (pi/3) / sin (pi/3) := by
  have h : ideal (pi/3) = 1/4 := by
    unfold ideal
    field_simp
    ring
  refine ⟨by positivity,by linarith [Real.pi_pos],h,?_,?_,?_⟩
  · rw [h,Nat.floor_eq_zero]
    norm_num
  · rw [Real.tan_eq_sin_div_cos,show 2*(pi/3) = pi-pi/3 by ring,
      Real.sin_pi_sub,Real.cos_pi_sub,Real.cos_pi_div_three]
    exact div_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_pos])) (by norm_num)
  · rw [Real.cos_pi_div_three]
    exact div_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_pos]))

end Qatlib.Papers.AmpEstBrass00.MainResults.Phases
