/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Excluding a Boolean solution

The complement equations and the product of matching literals in [ChenGaoBoolean2017],
Lemma 4.10 remove exactly the specified Boolean solution under projection. Solutions
are assignments to actual complex polynomials. This gives the algebraic step of
enumeration in [arXiv:1712.06239v3](https://arxiv.org/abs/1712.06239v3).
-/

@[expose] public section

namespace Qatlib.Papers.BoolEquation17.MainResults.BooleanExclusion

open MvPolynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The Boolean equations impose that every complex coordinate is idempotent. -/
noncomputable def booleanEquation (i : ι) : MvPolynomial ι ℂ :=
  X i ^ 2 - X i

/-- Complex common zeros of the input polynomials and the Boolean equations. -/
def booleanZeros (F : Set (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {x | (∀ f ∈ F, eval x f = 0) ∧ ∀ i, eval x (booleanEquation i) = 0}

/-- The matching-literal polynomial uses complementary variables on the right summand. -/
noncomputable def matchingLiteralProduct (a : ι → ℂ) : MvPolynomial (ι ⊕ ι) ℂ := by
  classical
  exact ∏ i, if a i = 0 then X (Sum.inr i) else X (Sum.inl i)

/-- The complement constraints and the zero matching-literal product project to the
original Boolean zero set with the designated solution removed. -/
theorem project_boolean_zeros_excluding (F : Set (MvPolynomial ι ℂ))
    (a : ι → ℂ) (ha : a ∈ booleanZeros F) :
    {x | ∃ y : ι → ℂ, x ∈ booleanZeros F ∧
        (∀ i, eval (Sum.elim x y) (X (Sum.inr i) + X (Sum.inl i) - 1) = 0) ∧
        eval (Sum.elim x y) (matchingLiteralProduct a) = 0} =
      booleanZeros F \ {a} := by
  classical
  have bits {x : ι → ℂ} (hx : x ∈ booleanZeros F) (i : ι) : x i = 0 ∨ x i = 1 := by
    have hi : x i ^ 2 - x i = 0 := by simpa [booleanEquation] using hx.2 i
    rw [show x i ^ 2 - x i = x i * (x i - 1) by ring, mul_eq_zero, sub_eq_zero] at hi
    exact hi
  ext x
  change (∃ y : ι → ℂ, x ∈ booleanZeros F ∧
    (∀ i, eval (Sum.elim x y) (X (Sum.inr i) + X (Sum.inl i) - 1) = 0) ∧
    eval (Sum.elim x y) (matchingLiteralProduct a) = 0) ↔ x ∈ booleanZeros F ∧ x ≠ a
  have match_eval (y : ι → ℂ) :
      eval (Sum.elim x y) (matchingLiteralProduct a) =
        ∏ i, if a i = 0 then y i else x i := by
    rw [matchingLiteralProduct, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> simp
  constructor
  · rintro ⟨y, hx, hcomplement, hprod⟩
    refine ⟨hx, ?_⟩
    intro hxa
    subst x
    rw [match_eval] at hprod
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
    rcases bits ha i with h | h
    · have hc : y i + a i - 1 = 0 := by simpa using hcomplement i
      have hy : y i = 1 := sub_eq_zero.mp (by simpa only [h, add_zero] using hc)
      simp [h, hy] at hi
    · simp [h] at hi
  · rintro ⟨hx, hne⟩
    refine ⟨fun i => 1 - x i, hx, fun i => ?_, ?_⟩
    · simp
    · rw [match_eval]
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ a i := by
        by_contra! h
        exact hne (funext h)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rcases bits ha i with hai | hai <;> rcases bits hx i with hxi | hxi
      · exact (hi (hxi.trans hai.symm)).elim
      · simp [hai, hxi]
      · simp [hai, hxi]
      · exact (hi (hxi.trans hai.symm)).elim

end Qatlib.Papers.BoolEquation17.MainResults.BooleanExclusion
