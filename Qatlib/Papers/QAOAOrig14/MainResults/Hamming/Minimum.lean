/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The true minimum and the opposite endpoint

For n ≥ 3 the all-zero string uniquely minimizes the finite objective.
The two largest weights have the same cost. The wrong endpoint is
therefore not a strict local minimum of the finite discrete polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming

open Qatlib.Papers.AdiabVsAnn02.MainResults

variable {n : ℕ}

/-- The cost per occupied site is bounded below by its value at
full weight. -/
theorem cost_lower {w : ℕ} (hw : 1 ≤ w) (hwn : w ≤ n) :
    (w : ℝ) * (n-1:ℝ) * (n-2:ℝ) / 6 ≤ cost13 3 n w := by
  have he : cost13 3 n w =
      (w : ℝ) * (n-1:ℝ) * (n-2:ℝ) / 6 +
        w * ((n:ℝ)-w) * (4/3 * ((n:ℝ)-w-1) + 1/6 * ((w:ℝ)-1)) := by
    unfold cost13
    push_cast
    ring
  rw [he]
  apply le_add_of_nonneg_right
  rcases hwn.eq_or_lt with rfl|hlt
  · simp
  · have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
    have hd : (w:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h1 : 0 ≤ (n:ℝ) - w := by linarith
    have h2 : 0 ≤ (n:ℝ) - w - 1 := by linarith
    have h3 : 0 ≤ (w:ℝ) - 1 := by linarith
    positivity

/-- Zero weight singles out the all-zero string. -/
theorem weight_zero_iff (z : Fin n → Bool) :
    hammingWeight z = 0 ↔ z = (fun _ => false) := by
  constructor
  · intro h
    funext i
    rw [split_weight i] at h
    cases he : z i
    · rfl
    · simp [he,bitToNat] at h
  · rintro rfl
    simp [hammingWeight,bitToNat]

/-- The all-zero string has zero cost. -/
theorem cost_zero (n : ℕ) : cost (n := n) (fun _ => false) = 0 := by
  rw [cost,(weight_zero_iff _).mpr rfl,cost13_zero]

/-- For n ≥ 3 every other string has strictly larger cost. -/
theorem true_minimum (hn : 3 ≤ n) {z : Fin n → Bool} (hz : z ≠ (fun _ => false)) :
    cost (n := n) (fun _ => false) < cost z := by
  rw [cost_zero,cost]
  have hw : 0 < hammingWeight z := Nat.pos_of_ne_zero (mt (weight_zero_iff z).mp hz)
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n:ℝ)-1 := by linarith
  have h2 : 0 < (n:ℝ)-2 := by linarith
  exact lt_of_lt_of_le (by positivity) (cost_lower hw (weight_le z))

/-- The last two discrete values coincide for every size n+1. -/
theorem endpoint_plateau (n : ℕ) :
    cost13 3 (n+1) (n+1) = cost13 3 (n+1) n := by
  rw [← sub_eq_zero,difference,increment]
  simp

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming
