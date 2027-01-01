/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.TimeProducts.Palindrome
import Mathlib.Tactic.Ring

/-!
# First- and second-order imaginary-time products in QITE

With fixed total imaginary time β and n positive steps, Eqs. (1)
and (67) of arXiv:1901.07653v3 concern the error of the full product.
The second-order estimate below uses the corrected right half step.
The general commutator estimate allows growing exponentials and
requires no unitary evolution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TimeProducts.ProductErrors

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.GeneralOrder

variable {I : Type} [Fintype I] [DecidableEq I]
open Filter Asymptotics Topology

/-- The actual product on the left of the comparison, in the matrix order
printed in the source. The sign is imaginary-time decay. -/
def product (xs : List (Matrix I I ℂ)) (β : ℝ) (n : ℕ) : Matrix I I ℂ :=
  suzukiExponentialWord xs (-(β/n)) ^ n

/-- The total product error relative to the exact imaginary-time exponential. -/
def defect (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ) (β : ℝ) (n : ℕ) : Matrix I I ℂ :=
  product xs β n - NormedSpace.exp ((-β) • H)

/-- A constant independent of n, using the commutator mass of the given word. -/
def errorFactor (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ) (β : ℝ) (p : ℕ) : ℝ :=
  (p.factorial:ℝ) * pfCommAlphaSelf xs (p+1) * |β| / ((p+1).factorial : ℝ) *
    Real.exp (4 * |β| * (suzukiMass xs + ‖H‖))

/-- Fixed-β form of the finite segmented bound for the actual exponential word. -/
theorem global_bound (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ) (β : ℝ)
    (p n : ℕ) (hp : 1 ≤ p) (hn : 0 < n)
    (h : ∀ j ≤ p, suzukiSeries xs j = ((j.factorial:ℝ)⁻¹) • H^j) :
    ‖defect xs H β n‖ ≤ errorFactor xs H β p * |β/n|^p := by
  have he := pf_matched_word_segmented_general xs H p n (-β) hp hn h
  rw [abs_neg,neg_div] at he
  refine he.trans_eq ?_
  rw [errorFactor,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),div_pow,pow_succ]
  ring

/-- The same finite estimate gives big-O as n tends to infinity. -/
theorem order (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ) (β : ℝ)
    (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ j ≤ p, suzukiSeries xs j = ((j.factorial:ℝ)⁻¹) • H^j) :
    defect xs H β =O[atTop] (fun n : ℕ => (β/n)^p) := by
  refine IsBigO.of_bound (errorFactor xs H β p) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_eq_abs,abs_pow]
  exact global_bound xs H β p n hp hn h

/-- The product in Eq. (1) is first order for any finite list of terms.
This applies also to the reversed list used for chronological action. -/
theorem equation_one (xs : List (Matrix I I ℂ)) (β : ℝ) :
    defect xs xs.sum β =O[atTop] (fun n : ℕ => β/n) := by
  have h (j : ℕ) (hj : j ≤ 1) :
      suzukiSeries xs j = ((j.factorial:ℝ)⁻¹) • xs.sum^j := by
    match j with
    | 0 => simp
    | 1 => simp [pf_word_series_one]
    | _+2 => omega
  simpa only [pow_one] using order xs xs.sum β 1 le_rfl h

/-- With the right half step restored, the actual Eq. (67) word has
second-order accumulated error across n steps. -/
theorem corrected_order (front : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (β : ℝ) :
    defect (Palindrome.symmetric front B) (front.sum+B) β =O[atTop]
      (fun n : ℕ => (β/n)^2) :=
  order _ _ _ 2 (by decide) (Palindrome.degree_two front B)

/-- The coefficient and the count both refer to the same corrected
unsplit-center product, with n(2K−1) matrix exponential occurrences. -/
theorem corrected_finite (front : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (β : ℝ)
    (n : ℕ) (hn : 0 < n) :
    let xs := Palindrome.symmetric front B
    ((List.replicate n xs).flatten).length = n * (2*(front.length+1)-1) ∧
    ‖defect xs (front.sum+B) β n‖ ≤ errorFactor xs (front.sum+B) β 2 * |β/n|^2 := by
  intro xs
  refine ⟨?_,global_bound xs _ β 2 n (by decide) hn (Palindrome.degree_two front B)⟩
  simp [xs,Palindrome.length_symmetric]

end Qatlib.Papers.QImagTime19.MainResults.TimeProducts.ProductErrors
