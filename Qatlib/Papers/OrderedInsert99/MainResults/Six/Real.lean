/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real bounds and a right inverse verified by integer identities
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}


/-- Scale six integral coefficients by a common denominator. -/
def scaled (D : ℤ) (v : Fin 6 → ℤ) : Vec := fun i => (v i:ℝ) / D

/-- The center of the validated enclosure. -/
def center : Vec := scaled d seed

/-- Column j of the inverse for the derivative at the center. -/
def column (j : Fin 6) : Vec := scaled den (columns j)

/-- Displacement of the autocorrelations from the exact target. -/
def residual (i : Fin 6) : ℝ := pair center center i - (target i:ℝ)/6

theorem scaled_pair (A B : ℤ) (a b : Fin 6 → ℤ) (k : Fin 6) :
    pair (scaled A a) (scaled B b) k = ((pair a b k:ℤ):ℝ) / ((A:ℝ)*B) := by
  unfold pair
  rw [Int.cast_sum, sum_div]
  apply sum_congr rfl
  intro i _
  split
  · simp only [scaled, Int.cast_mul, div_mul_div_comm]
  · simp

theorem residual_bound (k : Fin 6) : |residual k| ≤ 1 / 1000000000000 := by
  have h := (show |6 * ((pair seed seed k:ℤ):ℝ) - (target k:ℝ)*(d:ℝ)^2| ≤ 6 * (d:ℝ) by
    exact_mod_cast small_residual k)
  rw [residual, center, scaled_pair]
  norm_num only [d, Int.cast_ofNat] at h ⊢
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem exact_column (k j : Fin 6) :
    pair center (column j) k + pair (column j) center k = if j = k then 1 else 0 := by
  have hd : (0:ℝ) < d := by exact_mod_cast positive_d
  have he : (0:ℝ) < den := by exact_mod_cast positive_den
  rw [center, column, scaled_pair, scaled_pair, mul_comm (den:ℝ), ← add_div, ← Int.cast_add,
    inverse_certificate]
  split <;> simp [mul_ne_zero hd.ne' he.ne']

theorem column_bound (i j : Fin 6) : |column j i| ≤ 3 := by
  have he : (0:ℝ) < den := by exact_mod_cast positive_den
  rw [column, scaled, abs_div, abs_of_pos he, div_le_iff₀ he]
  exact_mod_cast inverse_bound i j

end Qatlib.Papers.OrderedInsert99.MainResults.Six
