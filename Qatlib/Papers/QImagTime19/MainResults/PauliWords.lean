/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FitDirection
public import Qatlib.Foundations.Information.States.PureStateMath.QubitPauli
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pauli words with an odd number of Y letters

Equations (15)–(21) of [QImagTime19] count the surviving generators
for real input and target coordinates. We use the signed generating
sum over the actual words. The count is of generators, before
converting any Gram entry into a measurement of an operator product.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PauliWords

open Matrix
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- One of four Pauli labels for each selected site. -/
abbrev Word (d : ℕ) := Fin d → Fin 4

/-- Computational basis of the selected sites. -/
abbrev Basis (d : ℕ) := Fin d → Fin 2

variable {d : ℕ}

/-- The product-basis matrix of a Pauli word. -/
def op (w : Word d) : Matrix (Basis d) (Basis d) ℂ :=
  Matrix.of fun x y => ∏ i, pauliMatrix (w i) (x i) (y i)

/-- Number of occurrences of Pauli Y, whose label is 2. -/
def occurrences (w : Word d) : ℕ := (Finset.univ.filter fun i => w i = 2).card

/-- The finite family of words with odd Y parity. -/
def active (d : ℕ) : Finset (Word d) :=
  Finset.univ.filter fun w => Odd (occurrences w)

/-- The parity sign attached to one letter. -/
def sign (a : Fin 4) : ℤ := if a = 2 then -1 else 1

/-- The sign multiplies over the sites of the word. -/
theorem parity (w : Word d) :
    ∏ i, sign (w i) = (-1 : ℤ)^occurrences w := by
  rw [occurrences, ← Finset.prod_const, Finset.prod_filter]
  rfl

/-- The signed sum counts the excess of even over odd words. -/
theorem signed_sum (d : ℕ) :
    ∑ w : Word d, (-1 : ℤ)^occurrences w = 2^d := by
  have h : ∑ j : Fin 4, sign j = 2 := by decide
  simp only [← parity]
  rw [← Fintype.prod_sum (fun _ : Fin d => fun j : Fin 4 => sign j)]
  simp [h]

/-- Twice the actual odd-word count is 4^d − 2^d. -/
theorem balance (d : ℕ) : 2 * (active d).card + 2^d = 4^d := by
  have he (w : Word d) :
      (-1 : ℤ)^occurrences w + 2 * (if Odd (occurrences w) then 1 else 0) = 1 := by
    rcases Nat.even_or_odd (occurrences w) with h|h
    · simp [h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
    · norm_num [h, h.neg_one_pow]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun w _ => he w
  rw [Finset.sum_add_distrib, signed_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const] at hs
  have h : (2 : ℤ)^d + 2 * (active d).card = 4^d := by
    simpa [active, Word] using hs
  rw [add_comm]
  exact_mod_cast h

/-- The number of active generators is the closed form in Eq. (21). -/
theorem count (d : ℕ) : (active d).card = 2^d * (2^d - 1) / 2 := by
  have h := balance d
  have hh : 2^d * (2^d - 1 : ℕ) = 4^d - 2^d := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← mul_pow, show (2:ℕ) * 2 = 4 from rfl]
  rw [hh]
  omega

/-- Appending the last Pauli gives the recurrence in Eq. (20). -/
theorem recurrence (d : ℕ) :
    (active (d+1)).card = 3 * (active d).card + (4^d - (active d).card) := by
  have h := balance d
  have ht := balance (d+1)
  rw [pow_succ, pow_succ] at ht
  omega

/-- Exact values for one, two and three sites, including the full family
of six generators at two sites. -/
theorem small_counts :
    (active 1).card = 1 ∧ (active 2).card = 6 ∧ (active 3).card = 28 := by
  norm_num [count]

private theorem letter_hermitian (i : Fin 4) : (pauliMatrix i).IsHermitian := by
  fin_cases i <;> simp [pauliMatrix, Matrix.IsHermitian]

/-- The tensor product in the word convention is Hermitian. -/
theorem hermitian (w : Word d) : (op w).IsHermitian := by
  ext x y
  simp only [op, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  exact Finset.prod_congr rfl fun i _ =>
    congrArg (fun A => A (x i) (y i)) (letter_hermitian (w i)).eq

private theorem letter_star (i : Fin 4) (x y : Fin 2) :
    star (pauliMatrix i x y) = (sign i : ℂ) * pauliMatrix i x y := by
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    simp [pauliMatrix, sign, pauliX, pauliY, pauliZ]

/-- Conjugation changes the sign exactly for words of odd Y parity. -/
theorem op_star (w : Word d) (x y : Basis d) :
    star (op w x y) = (if w ∈ active d then (-1:ℂ) else 1) * op w x y := by
  have h : ((∏ i, sign (w i) : ℤ) : ℂ) = if w ∈ active d then -1 else 1 := by
    rw [parity]
    rcases Nat.even_or_odd (occurrences w) with he|ho
    · simp [active, he.neg_one_pow, Nat.not_odd_iff_even.mpr he]
    · simp [active, ho, ho.neg_one_pow]
  rw [← h, Int.cast_prod]
  simp only [op, Matrix.of_apply, star_prod, letter_star, Finset.prod_mul_distrib]

end Qatlib.Papers.QImagTime19.MainResults.PauliWords
