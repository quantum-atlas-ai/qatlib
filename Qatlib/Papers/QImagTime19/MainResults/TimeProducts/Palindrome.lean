/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.TrotterCommutatorSegments
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# The two endpoint conventions in the QITE time-step formula

Equation (67) on p. 15 of arXiv:1901.07653v3 has a full last factor
on its right. We keep that list distinct from the symmetric word,
where the two copies of each noncentral term are half steps. Both
lists have the same length. The symmetric word matches the required
matrix exponential through second order.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TimeProducts.Palindrome

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.GeneralOrder

variable {I : Type}

/-- One occurrence of a half-time factor. -/
def half (A : Matrix I I ℂ) : Matrix I I ℂ := (1 / 2 : ℝ) • A

/-- Corrected step, with exactly one full central factor. -/
def symmetric (front : List (Matrix I I ℂ)) (B : Matrix I I ℂ) : List (Matrix I I ℂ) :=
  front.map half ++ [B] ++ (front.map half).reverse

/-- Literal list of Eq. (67), with the full right endpoint kept. -/
def printed (A : Matrix I I ℂ) (middle : List (Matrix I I ℂ)) (B : Matrix I I ℂ) :
    List (Matrix I I ℂ) := half A :: (symmetric middle B ++ [A])

/-- Each noncentral term contributes exactly two occurrences. -/
theorem length_symmetric (front : List (Matrix I I ℂ)) (B : Matrix I I ℂ) :
    (symmetric front B).length = 2*(front.length+1)-1 := by
  simp only [symmetric,List.length_append,List.length_reverse,List.length_map,
    List.length_singleton]
  omega

/-- The endpoint correction preserves the number of factors. -/
theorem length_printed (A : Matrix I I ℂ) (middle : List (Matrix I I ℂ)) (B : Matrix I I ℂ) :
    (printed A middle B).length = (symmetric (A :: middle) B).length := by
  simp only [printed,List.length_cons,List.length_append,List.length_nil,length_symmetric]
  omega

/-- The two outer factors of the corrected word have identical coefficients. -/
theorem outer (A : Matrix I I ℂ) (front : List (Matrix I I ℂ)) (B : Matrix I I ℂ) :
    symmetric (A :: front) B = half A :: (symmetric front B ++ [half A]) := by
  simp [symmetric]

/-- The list with paired half steps is palindromic. -/
theorem reverse_symmetric (front : List (Matrix I I ℂ)) (B : Matrix I I ℂ) :
    (symmetric front B).reverse = symmetric front B := by
  simp [symmetric]

private theorem halves (A : Matrix I I ℂ) :
    (1/2 : ℝ) • A + (1/2 : ℝ) • A = A := by
  rw [← add_smul]
  norm_num

/-- The complete corrected list represents the sum of the original Hamiltonian terms. -/
theorem sum_symmetric (front : List (Matrix I I ℂ)) (B : Matrix I I ℂ) :
    (symmetric front B).sum = front.sum + B := by
  induction front with
  | nil => simp [symmetric]
  | cons A xs ih =>
    rw [outer,List.sum_cons,List.sum_append,List.sum_singleton,ih,List.sum_cons,half]
    calc
      _ = (1/2 : ℝ) • A + (1/2 : ℝ) • A + (xs.sum + B) := by abel
      _ = _ := by rw [halves]; abel

variable [Fintype I] [DecidableEq I]

private theorem append_two (xs : List (Matrix I I ℂ)) (A : Matrix I I ℂ) :
    suzukiSeries (xs ++ [A]) 2 = suzukiSeries xs 2 + xs.sum * A + (1/2 : ℝ) • A^2 := by
  induction xs with
  | nil => simp
  | cons B ys ih =>
    rw [List.cons_append,suzukiSeries_cons_two,ih,pf_word_series_one,List.sum_append,
      List.sum_singleton,suzukiSeries_cons_two,pf_word_series_one,List.sum_cons]
    simp only [mul_add,add_mul]
    abel

private theorem reverse_two (xs : List (Matrix I I ℂ)) :
    suzukiSeries xs 2 + suzukiSeries xs.reverse 2 = xs.sum ^ 2 := by
  induction xs with
  | nil => simp
  | cons A ys ih =>
    rw [List.reverse_cons,append_two,suzukiSeries_cons_two,pf_word_series_one,
      List.sum_reverse,List.sum_cons]
    calc
      _ = (suzukiSeries ys 2 + suzukiSeries ys.reverse 2) +
        ((1/2:ℝ) • A^2 + (1/2:ℝ) • A^2) + (A*ys.sum + ys.sum*A) := by abel
      _ = _ := by rw [ih,halves]; simp only [pow_two,mul_add,add_mul]; abel

/-- Coefficient matching for the actual unsplit central factor of Eq. (67). -/
theorem degree_two (front : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (j : ℕ) (hj : j ≤ 2) :
    suzukiSeries (symmetric front B) j = ((j.factorial:ℝ)⁻¹) • (front.sum + B)^j := by
  match j with
  | 0 => simp
  | 1 => simp [pf_word_series_one,sum_symmetric]
  | 2 =>
    have h := reverse_two (symmetric front B)
    rw [reverse_symmetric,sum_symmetric] at h
    rw [← h,show ((2:ℕ).factorial:ℝ)⁻¹ = 1/2 by norm_num [Nat.factorial],smul_add,halves]
  | _ + 3 => omega

end Qatlib.Papers.QImagTime19.MainResults.TimeProducts.Palindrome
