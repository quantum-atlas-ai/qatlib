/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Short
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer matching tests for normalized Laurent vectors
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Certificate

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}


open Circle

variable [NeZero n] {d : ℕ} {a b : ℕ → ℤ}

theorem normalized (hd : 0 < d) (h : a 0 = (d:ℤ)) :
    divide n d a 0 = 1 := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  simp [divide, h, hd']

omit [NeZero n] in
theorem reflect (h : ∀ i : Fin n, i.val ≠ 0 → a i.val = a (n-i.val)) :
    Circle.Symmetric (divide n d a) := by
  intro i
  by_cases hi : i.val = 0
  · simp [mirrorIndex, hi]
  rw [divide, divide, mirror_val i hi, h i hi]

theorem integer_match (hd : 0 < d) (h₀ : a 0 = b 0)
    (h : ∀ i : Fin n, i.val ≠ 0 →
      2 * (n:ℤ) * (a i.val - b i.val) = d * ((n:ℤ) - 2 * i.val)) :
    divide n d a = joined (divide n d b) := by
  ext i
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    rw [he, joined_zero]
    simp [divide, h₀]
  have hr : 2 * (n:ℝ) * ((a i.val:ℝ) - b i.val) = d * ((n:ℝ) - 2 * i.val) := by
    exact_mod_cast h i hi
  have hn : 0 < n := NeZero.pos n
  simp only [joined, Pi.add_apply, divide, skew, ite_eq_right hi]
  field_simp
  linarith only [hr]

/-- Integer numerator for the constant one polynomial. -/
def center (d j : ℕ) : ℤ := if j = 0 then d else 0

theorem divide_center (n : ℕ) [NeZero n] (hd : 0 < d) :
    divide n d (center d) = last n := by
  ext i
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    rw [he, normalized hd (by simp [center])]
    simp [last]
  simp [hi, divide, center, last]

theorem build_two {v : ℕ → ℤ} {e : ℕ} (hd : 0 < d)
    (h₀ : a 0 = (d:ℤ))
    (h : ∀ i : Fin n, i.val ≠ 0 →
      2 * (n:ℤ) * (a i.val - center d i.val) = d * ((n:ℤ) - 2 * i.val))
    (ht : test n a v e) : exactTIProgram n 2 := by
  rw [two_iff, ← divide_center n hd, ← integer_match hd (by simpa [center] using h₀) h]
  exact fun _ hz => sound hd ht hz

end Qatlib.Papers.OrderedInsert99.MainResults.Certificate
