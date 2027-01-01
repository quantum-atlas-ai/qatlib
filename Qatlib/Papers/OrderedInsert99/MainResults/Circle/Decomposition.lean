/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Matching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complementary coefficients for the two- and three-query constraints
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}


variable [NeZero n]

/-- The forced skew part of the first post-query polynomial. -/
def skew (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 then 0 else ((n : ℝ) - 2 * i.val) / (2 * n)

/-- Adding the forced skew coefficients leaves the constant term unchanged. -/
def joined (v : Fin n → ℝ) : Fin n → ℝ := v + skew n

theorem joined_zero (v : Fin n → ℝ) : joined v 0 = v 0 := by simp [joined, skew]

theorem initial_zero (n : ℕ) [NeZero n] : fejerCoeffs n 0 = 1 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp [fejerCoeffs, h]

omit [NeZero n] in
theorem mirror_val (i : Fin n) (hi : i.val ≠ 0) :
    (mirrorIndex i).val = n - i.val := by rw [mirrorIndex, dite_eq_right hi]

omit [NeZero n] in
theorem skew_neg (i : Fin n) (hi : i.val ≠ 0) :
    skew n (mirrorIndex i) = -skew n i := by
  have hm := mirror_val i hi
  have hn : (mirrorIndex i).val ≠ 0 := by omega
  rw [skew, ite_eq_right hn, skew, ite_eq_right hi, hm, Nat.cast_sub i.isLt.le]
  ring

omit [NeZero n] in
theorem skew_forced (i : Fin n) (hi : i.val ≠ 0) :
    fejerCoeffs n i - fejerCoeffs n (mirrorIndex i) = 2 * skew n i := by
  simp only [fejerCoeffs, mirror_val i hi, Nat.cast_sub i.isLt.le, skew, ite_eq_right hi]
  ring

omit [NeZero n] in
theorem last_mirror (i : Fin n) (hi : i.val ≠ 0) : last n (mirrorIndex i) = 0 := by
  have hm := mirror_val i hi
  exact ite_eq_right (by omega)

theorem match_last (v : Fin n → ℝ) :
    matchAt 3 (last n) v ↔ v 0 = 1 ∧ Symmetric v := by
  rw [match_iff]
  have h₀ : last n 0 = 1 := by simp [last]
  have h₃ : ¬ 2 ∣ 3 := by decide
  simp only [h₀, ite_eq_right h₃, one_mul]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv.symm, fun i => ?_⟩
    by_cases hi : i.val = 0
    · simp [mirrorIndex, hi]
    specialize h i hi
    rw [last_mirror i hi, last, ite_eq_right hi] at h
    linarith
  · rintro ⟨hv, h⟩
    refine ⟨hv.symm, fun i hi => ?_⟩
    rw [last_mirror i hi, last, ite_eq_right hi, h i]

theorem match_first_two (w v : Fin n → ℝ) (hv : v 0 = 1) (hs : Symmetric v) :
    matchAt 1 w (fejerCoeffs n) ∧ matchAt 2 v w ↔ w = joined v := by
  rw [match_iff, match_iff]
  have h₁ : ¬ 2 ∣ 1 := by decide
  simp only [ite_eq_right h₁, ite_eq_left (dvd_refl 2), one_mul, neg_one_mul, initial_zero]
  constructor
  · rintro ⟨⟨h₀, h⟩, _, g⟩
    ext i
    by_cases hi : i.val = 0
    · have hi' : i = 0 := Fin.ext hi
      rw [hi', joined_zero, hv, h₀]
    change w i = v i + skew n i
    linarith only [h i hi, g i hi, hs i, skew_forced i hi]
  · rintro rfl
    refine ⟨⟨by rw [joined_zero, hv], ?_⟩, (joined_zero v).symm, ?_⟩
    · intro i hi
      simp only [joined, Pi.add_apply, skew_neg i hi]
      linarith only [hs i, skew_forced i hi]
    · intro i hi
      simp only [joined, Pi.add_apply, skew_neg i hi]
      ring

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
