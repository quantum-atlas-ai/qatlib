/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Reversal.Columns
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonality and diagonalization of the reversal matrix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Reversal

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.LaurentDefs

variable {n : ℕ}

/-- A column has only the two entries in its reversal orbit, counted
with the fixed-point convention at the center. -/
theorem dot (i : Label n) (v : Fin n → ℂ) :
    ∑ x, transform n x i * v x =
      weight i * (v (place i) + parity i * v (revFin n (place i))) := by
  simp only [transform,of_apply,mul_assoc,add_mul,ite_mul,one_mul,zero_mul]
  simp_rw [← mul_sum,sum_add_distrib,← mul_sum]
  simp

/-- Orthogonality of distinct columns follows from disjoint supports
or opposite parities on the same pair of indices. -/
theorem pair (i j : Label n) :
    ((transform n)ᴴ * transform n) i j = if i = j then 1 else 0 := by
  simp only [mul_apply,conjTranspose_apply,real_entry]
  rw [dot i (fun x => transform n x j),eigen]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    have h : parity i * parity i = 1 := by cases i <;> norm_num [parity]
    rw [← mul_assoc (parity i),h,one_mul]
    by_cases c : place i = revFin n (place i)
    · simp only [transform,of_apply,weight,ite_eq_left c,central i c]
      norm_num
    · simp only [transform,of_apply,weight,ite_eq_right c,ite_true,mul_zero,add_zero,mul_one]
      rw [← two_mul, mul_left_comm, ← sq,twice]
  rw [ite_eq_right e]
  by_cases h : place i = place j
  · have ha : parity i ≠ parity j := fun he => e (unique h he)
    have hp : parity i * parity j = -1 := by
      cases i <;> cases j <;> simp [parity] at ha ⊢
    rw [← mul_assoc (parity i),hp]
    ring
  · have hx : place i ≠ revFin n (place j) := fun he => h (reversed he)
    simp [transform,h,hx]

/-- The change of basis has orthonormal columns. -/
theorem left_inverse (n : ℕ) : (transform n)ᴴ * transform n = 1 := by
  ext i j
  exact (pair i j).trans Matrix.one_apply.symm

/-- The labels have the correct total dimension in both parities. -/
theorem dimension (n : ℕ) : Fintype.card (Label n) = n := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

/-- The columns span the full space, including at size one. -/
theorem right_inverse (n : ℕ) : transform n * (transform n)ᴴ = 1 := by
  have e : Label n ≃ Fin n := Fintype.equivOfCardEq
    ((dimension n).trans (Fintype.card_fin _).symm)
  exact (Matrix.mul_eq_one_comm_of_equiv e).mp (left_inverse n)

/-- The intertwining identity for the two eigenspaces of the counteridentity. -/
theorem intertwine (n : ℕ) :
    counteridentity n * transform n = transform n * diagonal parity := by
  ext x i
  rw [mul_diagonal,mul_comm,← eigen]
  simp [mul_apply,counteridentity]

/-- There are exactly ceil(n/2) copies of +1 and floor(n/2) copies of
−1, indexed by the two summands of `Label n`. -/
theorem diagonalizes (n : ℕ) :
    (transform n)ᴴ * counteridentity n * transform n = diagonal parity := by
  rw [Matrix.mul_assoc,intertwine,← Matrix.mul_assoc,left_inverse,Matrix.one_mul]

end Qatlib.Papers.OrderedSearch06.MainResults.Reversal
