/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Stability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Nonnegative digits for all samples in a finite dual witness
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

variable {n D x : ℕ}

/-- The source coordinates are shifted by the scale so that both
endpoint samples are represented by natural numbers. -/
def abscissa (D x : ℕ) : ℤ := (x : ℤ) - D

/-- Convert the natural coordinate test to the exact interval bound. -/
theorem within (hx : x ≤ 2*D) : |abscissa D x| ≤ (D : ℤ) := by
  unfold abscissa
  exact abs_le.mpr ⟨by omega,by omega⟩

/-- Offset by twice the scale to store rounded moments as nonnegative digits. -/
def shifted (D x j : ℕ) : ℤ := sample D (abscissa D x) j + 2*D

/-- When the scale dominates the square of the degree, no rounding
error can move a shifted digit out of the interval from zero to `4D`. -/
theorem digit_bound (hd : 0 < D) (hx : x ≤ 2*D) (j : ℕ) (hj : j^2 ≤ D) :
    0 ≤ shifted D x j ∧ shifted D x j ≤ (4:ℤ)*D := by
  have hh := accuracy hd (within hx) j
  have hm := Complex.abs_re_le_norm ((point D (abscissa D x)) ^ j)
  rw [norm_pow,point_norm,one_pow] at hm
  have hp := Nat.cast_nonneg (α := ℝ) D
  have hj' : (j:ℝ)^2 ≤ D := by exact_mod_cast hj
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp hm).1 hp
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hm).2 hp
  have he := abs_le.mp hh
  have h : (0:ℝ) ≤ sample D (abscissa D x) j + 2 * (D:ℝ) ∧
      (sample D (abscissa D x) j : ℝ) + 2 * D ≤ 4 * D :=
    ⟨by linarith only [hb,he.1,hj'],by linarith only [hu,he.2,hj']⟩
  unfold shifted
  exact_mod_cast h

/-- A single natural-number update of the shifted three-term recurrence. -/
def nextDigit (D x a b : ℕ) : ℕ :=
  (2*x*b + 8*D*D - (2*D*b + D*a + 4*x*D)) / D

/-- The fast update uses ordinary natural subtraction and division.
The nonnegative next digit justifies each of these operations. -/
theorem advance (hd : 0 < D) (x a b j : ℕ)
    (ha : (a:ℤ) = shifted D x j) (hb : (b:ℤ) = shifted D x (j+1))
    (hc : 0 ≤ shifted D x (j+2)) :
    (nextDigit D x a b : ℤ) = shifted D x (j+2) := by
  let s := 2*x*b + 8*D*D
  let t := 2*D*b + D*a + 4*x*D
  have hz : (D : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : ((s : ℤ) - t) / D = shifted D x (j+2) := by
    have heq : (s : ℤ) - t =
        2 * abscissa D x * sample D (abscissa D x) (j+1) +
        (D : ℤ) * (2*D - sample D (abscissa D x) j) := by
      unfold s t
      push_cast
      rw [ha,hb]
      unfold shifted abscissa
      ring
    rw [heq, Int.add_mul_ediv_left _ _ hz, shifted, sample]
    ring
  have hl : t ≤ s := by
    by_contra hlo
    have hn : (s:ℤ) - t < 0 := by omega
    have hx : ((s:ℤ)-t) / D < 0 := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0:ℤ)<D), zero_mul]
      exact hn
    omega
  unfold nextDigit
  rw [Int.natCast_ediv, Nat.cast_sub hl]
  exact he

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
