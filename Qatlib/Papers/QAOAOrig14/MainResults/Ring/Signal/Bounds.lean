/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Chebyshev bounds for the ring response

The desired defect amplitude at length N is the second-kind
Chebyshev polynomial of order N−1 divided by N. Its modulus is
bounded by one on the signal interval and bounded below by one
outside the interval, as required for exact phase synthesis.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Real Polynomial Polynomial.Chebyshev

/-- On the real unit interval the absolute value of Uₙ is at most n+1. -/
theorem inside (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    |(U ℝ n).eval x| ≤ (n:ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : |(T ℝ ((n:ℤ) + 1)).eval x| ≤ 1 := by
      rw [← cos_arccos hx.1 hx.2,T_real_cos]
      exact abs_cos_le_one _
    rw [Nat.cast_succ,U_eq_X_mul_U_add_T,eval_add,eval_mul,eval_X,Nat.cast_succ]
    apply (abs_add_le _ _).trans
    exact add_le_add (by rw [abs_mul]; exact (mul_le_of_le_one_left
      (abs_nonneg _) (abs_le.mpr hx)).trans ih) ht

/-- For x ≥ 1, successive values of U grow by at least one. -/
theorem right_bound (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (n:ℝ)+1 ≤ (U ℝ n).eval x ∧ (U ℝ n).eval x + 1 ≤ (U ℝ ((n:ℤ)+1)).eval x := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,show (n:ℤ)+1+1 = n+2 by ring,U_add_two,eval_sub,
      eval_mul,eval_mul,eval_X,eval_ofNat]
    have hp : 0 ≤ (U ℝ ((n:ℤ)+1)).eval x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by linarith,by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hp]⟩

/-- Outside the open real unit interval the absolute value of Uₙ
is at least n+1 for the odd orders used by the circuit. -/
theorem outside (p : ℕ) {x : ℝ} (hx : x ∉ Set.Ioo (-1:ℝ) 1) :
    ((2*p+1:ℕ):ℝ)+1 ≤ |(U ℝ (↑(2*p+1:ℕ))).eval x| := by
  by_cases h : 1 ≤ x
  · exact (right_bound _ h).1.trans (le_abs_self _)
  have hl : 1 ≤ -x := by
    by_contra! hh
    exact hx ⟨by linarith,lt_of_not_ge h⟩
  have hi : Odd (↑(2*p+1:ℕ):ℤ) := ⟨p,by push_cast; ring⟩
  have he := U_eval_neg ℝ (2*p+1) x
  rw [Int.negOnePow_odd _ hi] at he
  apply (right_bound _ hl).1.trans
  rw [he]
  simpa using neg_le_abs ((U ℝ (↑(2*p+1:ℕ))).eval x)

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
