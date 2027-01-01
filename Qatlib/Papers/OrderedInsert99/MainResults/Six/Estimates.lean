/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Printed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Analytic error bounds for the two exact columns
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {n k j : ℕ}


/-- A rational approximation used only to verify the displayed figures. -/
def root : ℝ := 2449490/1000000

theorem root_error : |sqrt 6 - root| < 1/1000000 := by
  have h : sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h₀ := Real.sqrt_nonneg 6
  unfold root
  rw [abs_lt]
  constructor <;> nlinarith

theorem seed_bound (i : Z) : |minus center i| ≤ 1 := by
  have h : ∀ j, |seed j| ≤ d := by decide +kernel
  have hd : (0:ℝ) < d := by exact_mod_cast positive_d
  have he : |center (fold i)| ≤ 1 := by
    rw [center, scaled, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    exact_mod_cast h (fold i)
  rw [minus]
  split <;> simpa using he

theorem diff_bound (i : Z) : |diff (minus center) i| ≤ 2 := by
  rw [diff]
  exact (abs_sub _ _).trans ((add_le_add (seed_bound i) (seed_bound (i-1))).trans (by norm_num))

theorem minus_error (v : Vec) (h : ∀ j, |v j - center j| ≤ 1 / 1000000000) (i : Z) :
    |minus v i - minus center i| ≤ 1 / 1000000000 := by
  rw [minus, minus]
  split
  · exact h _
  · rw [neg_sub_neg, abs_sub_comm]
    exact h _

theorem diff_error (v : Vec) (h : ∀ j, |v j - center j| ≤ 1 / 1000000000) (i : Z) :
    |diff (minus v) i - diff (minus center) i| ≤ 2 / 1000000000 := by
  rw [diff, diff, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (minus_error v h i) (minus_error v h (i-1))).trans
    (by norm_num))

def approx₁ (i : Z) := impulse 1 i/2 + root/4 * diff (minus center) i

theorem first_error (v : Vec) (h : ∀ j, |v j - center j| ≤ 1 / 1000000000) (i : Z) :
    |first v i - approx₁ i| < 1 / 1000000 := by
  have hh : |sqrt 6| ≤ 3 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have hu := mul_le_mul hh (diff_error v h i) (abs_nonneg _) (by norm_num)
  have hl := mul_le_mul root_error.le (diff_bound i) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hu hl
  rw [first, approx₁, abs_lt]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hl).1,(abs_le.mp hl).2]

theorem second_error (v : Vec) (h : ∀ j, |v j - center j| ≤ 1 / 1000000000) (i : Z) :
    |second v i - second center i| < 1 / 1000000 := by
  rw [second, second, plus, plus, abs_lt]
  constructor <;> linarith only [abs_le.mp (h (fold (-i)))]

end Qatlib.Papers.OrderedInsert99.MainResults.Six
