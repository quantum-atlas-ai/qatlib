/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.TimeProducts.Palindrome
public import Qatlib.Papers.QImagTime19.MainResults.PauliWords
import Mathlib.Tactic.Ring

/-!
# Counting the Pauli-string requests in Eqs. (66) and (68)

The indices count repeated expectation requests in the specified
simulation budget of arXiv:1901.07653v3, pp. 15–17. No sampling
precision, shot count or convergence threshold follows from this
accounting. Odd-Y generator counts alone do not certify that measuring
just those observables recovers a linear system.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TimeProducts.Occurrences

open Matrix PauliWords

variable {d : ℕ} {I : Type}

/-- Two SPSA objective evaluations per iteration, each requesting all
M Hamiltonian terms. The two signs are indexed by Bool. -/
def vqe (N M : ℕ) := Fintype.card (Bool × Fin N × Fin M)

/-- Equation (66) counts one trajectory with N iterations. -/
theorem vqe_count (N M : ℕ) : vqe N M = 2*N*M := by
  simp [vqe,mul_assoc]

/-- At each step, request all words of P at every actual factor position.
Repeated equal matrices at different positions have distinct labels. -/
def requests (T : ℕ) (xs : List (Matrix I I ℂ)) (P : Finset (Word d)) : ℕ :=
  Fintype.card (Fin T × Fin xs.length × ↥P)

/-- Exact request count for any finite factor list. -/
theorem requests_eq (T : ℕ) (xs : List (Matrix I I ℂ)) (P : Finset (Word d)) :
    requests T xs P = xs.length * T * P.card := by
  simp only [requests,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  ring

/-- Correcting the endpoint of Eq. (67) preserves this accounting.
No combination of neighboring half steps is assumed. -/
theorem same_count (T : ℕ) (A B : Matrix I I ℂ) (middle : List (Matrix I I ℂ))
    (P : Finset (Word d)) :
    requests T (Palindrome.printed A middle B) P =
      requests T (Palindrome.symmetric (A :: middle) B) P := by
  rw [requests_eq,requests_eq,Palindrome.length_printed]

/-- The full family has one Pauli word for every choice of four letters
on each of the d sites. -/
theorem all_words (d : ℕ) : (Finset.univ : Finset (Word d)).card = 4^d := by
  simp [Word]

/-- Equation (68) on the actual list, for the four-site domains used in
the numerical comparison. K is the number of unsplit input terms. -/
theorem qite_count (T : ℕ) (front : List (Matrix I I ℂ)) (B : Matrix I I ℂ) :
    requests T (Palindrome.symmetric front B) (Finset.univ : Finset (Word 4)) =
      (2*(front.length+1)-1)*T*256 := by
  rw [requests_eq,Palindrome.length_symmetric,all_words,show (4:ℕ)^4 = 256 from rfl]

/-- Number of odd-Y generator positions behind the parenthesized totals
of Table X. This counts labels only. -/
theorem odd_count (T : ℕ) (front : List (Matrix I I ℂ)) (B : Matrix I I ℂ) :
    requests T (Palindrome.symmetric front B) (active 4) =
      (2*(front.length+1)-1)*T*120 := by
  rw [requests_eq,Palindrome.length_symmetric,PauliWords.count,
    show (2:ℕ)^4 * (2^4-1) / 2 = 120 from rfl]

/-- Term occurrences for a model with b bonds, a Pauli interactions per
bond and one field term on each of s sites. -/
def terms (s b a : ℕ) := Fintype.card (Fin s ⊕ Fin b × Fin a)

/-- The numbers in Table VII agree with Eq. (66) for one bond per site,
three letters per Heisenberg bond and one per Ising bond. -/
theorem table_seven :
    vqe 800 (terms 4 4 3) = 25600 ∧ vqe 8400 (terms 6 6 3) = 403200 ∧
    vqe 800 (terms 4 4 1) = 12800 ∧ vqe 2890 (terms 6 6 1) = 69360 := by
  norm_num [vqe_count,terms]

/-- Pauli-request arithmetic of Tables IX and X at the tabulated step
counts. The two four-site rows use the same count of factors and steps. -/
theorem tables_nine_ten (A : List (Matrix I I ℂ)) (B : Matrix I I ℂ)
    (C : List (Matrix I I ℂ)) (D : Matrix I I ℂ) (hA : A.length = 3) (hC : C.length = 5) :
    let four := Palindrome.symmetric A B
    let six := Palindrome.symmetric C D
    let allP := (Finset.univ : Finset (Word 4))
    let oddP := active 4
    requests 7 four allP = 12544 ∧ requests 7 four oddP = 5880 ∧
    requests 17 six allP = 47872 ∧ requests 17 six oddP = 22440 ∧
    requests 8 six allP = 22528 ∧ requests 8 six oddP = 10560 := by
  dsimp only
  rw [qite_count,odd_count,qite_count,odd_count,qite_count,odd_count,hA,hC]
  decide

end Qatlib.Papers.QImagTime19.MainResults.TimeProducts.Occurrences
