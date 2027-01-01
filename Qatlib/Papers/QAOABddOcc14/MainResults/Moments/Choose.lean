/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Even coefficients in the two-point inequality used for Equation (29)

Compare consecutive coefficients without dividing by a factorial.
This keeps the argument valid at both endpoints.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators


/-- The coefficient inequality for the even part of a binomial. -/
theorem even_choose (l j : ℕ) :
    (2*l).choose (2*j) ≤ l.choose j * (2*l-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < l
    · apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*(j+1))*(2*j+1) by positivity)
      have h : 2*l - (2*j+1) ≤ (2*l-1)*(2*j+1) :=
        (show 2*l - (2*j+1) ≤ 2*l-1 by omega).trans
          (Nat.le_mul_of_pos_right _ (by omega))
      calc
        _ = ((2*l).choose (2*j) * (2*l-2*j)) * (2*l-(2*j+1)) := by
          rw [← Nat.choose_succ_right_eq,mul_right_comm ((2*l).choose (2*j+1)),
            ← Nat.choose_succ_right_eq,
            show 2*(j+1) = 2*j+1+1 by omega]
          ring
        _ ≤ (l.choose j * (2*l-1)^j * (2*l-2*j)) * ((2*l-1)*(2*j+1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ ih) h
        _ = _ := by
          rw [show 2*l-2*j = 2*(l-j) by omega,pow_succ]
          have he := Nat.choose_succ_right_eq l j
          calc
            _ = (l.choose j * (l-j)) * ((2*l-1)^(j+1) * (2*(2*j+1))) := by ring
            _ = _ := by rw [← he]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2*l < 2*(j+1))]
      exact Nat.zero_le _

/-- Sum only the even coefficients when the odd ones vanish. -/
theorem even_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    (h : ∀ i, f (2*i+1) = 0) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m+1), f i = ∑ i ∈ Finset.range (m+1), f (2*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    conv => rhs; rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ,show 2*(m+1) = 2*m+1+1 by omega,
      Finset.sum_range_succ,h,add_zero,ih]

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
