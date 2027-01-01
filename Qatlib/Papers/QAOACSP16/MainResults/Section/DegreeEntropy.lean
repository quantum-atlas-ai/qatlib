/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.Subadditive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entropy bound in terms of the Walsh degree

The two-point inequality controls each restriction. Subadditivity
and the loss of one degree for the odd part give the exact factor
2k needed for the strict tail in the nonconstant case.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Entropy

open PredicateFour.CSPModel PredicateFour.Typicality PredicateFour.FamilySupport
open TypicalQaoa.QaoaState Bonami

variable {V : Type} [Fintype V] [DecidableEq V]
variable {f : (V → Bool) → ℝ} {k : ℕ}

/-- Entropy of the square after exposing one sign. -/
theorem expose (j : V) (f : (V → Bool) → ℝ) :
    ent (fun x => f x ^ 2) ≤
      ent (fun x => evenPart j f x ^ 2) + ent (fun x => oddPart j f x ^ 2) +
        2 * moment (oddPart j f) 2 := by
  have hp (x : V → Bool) :
      evenPart j (fun y => phi (f y ^ 2)) x ≤
        phi (evenPart j f x ^ 2 + oddPart j f x ^ 2) + 2 * oddPart j f x ^ 2 := by
    rw [odd_value,mul_pow,← sq_abs (charFun {j} x),Walsh.abs_char,one_pow,mul_one]
    unfold evenPart
    rw [show ((f x + f (flipAt j x))/2)^2 + ((f x - f (flipAt j x))/2)^2 =
      (f x ^ 2 + f (flipAt j x) ^ 2)/2 by ring]
    linarith only [two_point (f x) (f (flipAt j x))]
  have h := mono hp
  rw [preserve,uniformExpect_add,uniformExpect_smul] at h
  refine le_trans ?_ (add_le_add_left
    (subadditive (fun x => sq_nonneg (evenPart j f x)) (fun x => sq_nonneg (oddPart j f x)))
    _)
  have he := two j f
  unfold moment at he ⊢
  unfold ent
  rw [he,uniformExpect_add]
  linarith only [h]

private theorem constant (h : ∀ T, Walsh.coeff f T ≠ 0 → T = ∅) (k : ℕ) :
    ent (fun x => f x ^ 2) ≤ 2*k*moment f 2 := by
  have he (x : V → Bool) : f x = Walsh.coeff f ∅ := by
    rw [← Walsh.inversion f x,Finset.sum_eq_single ∅]
    · simp [charFun]
    · intro T _ ht
      rw [show Walsh.coeff f T = 0 by exact not_not.mp (mt (h T) ht),zero_mul]
    · simp
  simp only [ent,moment,he,uniformExpect_const,sub_self]
  positivity

/-- The dimension-free logarithmic Sobolev bound for a polynomial
supported on a specified set of sites. -/
theorem within_set (S : Finset V) (hf : Within f S k) :
    ent (fun x => f x ^ 2) ≤ 2*k*moment f 2 := by
  induction S using Finset.induction_on generalizing f k with
  | empty => exact constant (fun T h => Finset.subset_empty.mp (hf T h).1) k
  | @insert j S _ ih =>
    cases k with
    | zero =>
      exact constant (fun T h => Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hf T h).2)) 0
    | succ k =>
      obtain ⟨h₁,h₂⟩ := Bonami.split j f hf
      have he := ih h₁
      have ho := ih h₂
      rw [two j f,Nat.cast_succ]
      rw [Nat.cast_succ] at he
      linarith only [expose j f,he,ho]

/-- The logarithmic Sobolev inequality in terms of Fourier degree. -/
theorem degree (hf : ∀ T, k < T.card → Walsh.coeff f T = 0) :
    ent (fun x => f x ^ 2) ≤ 2*k*moment f 2 :=
  within_set Finset.univ (fun T ht => ⟨Finset.subset_univ T,le_of_not_gt (mt (hf T) ht)⟩)

end Qatlib.Papers.QAOACSP16.MainResults.Entropy
