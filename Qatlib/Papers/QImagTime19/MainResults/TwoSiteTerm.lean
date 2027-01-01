/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalFilter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A genuine two-site QITE term

The operator has energies -1 and 1 on the two constant strings.
On the other two strings it projects onto their antisymmetric
combination. The off-diagonal transition changes both bits. Hence
the term cannot be replaced by a sum of one-site operators.
This example tests the literal support sizes in Equations (25)
and (37) of arXiv:1901.07653v3.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TwoSiteTerm

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport

/-- The full two-qubit register. -/
abbrev Register := Bits 2

/-- Form a basis label from its two physical bits. -/
def point (a b : Bool) : Register := (finTwoArrowEquiv Bool).symm (a,b)

/-- Enumerate the two bits of an arbitrary basis state. -/
theorem cases (x : Register) : ∃ a b, x = point a b := by
  obtain ⟨⟨a,b⟩,h⟩ := (finTwoArrowEquiv Bool).symm.surjective x
  exact ⟨a,b,h.symm⟩

/-- The sum over a two-site register in explicit coordinate order. -/
theorem sum {α : Type*} [AddCommMonoid α] (f : Register → α) :
    (∑ x, f x) = (f (point true true) + f (point true false)) +
      (f (point false true) + f (point false false)) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, point]

/-- Two adjacent sites on the integer line. -/
def line : Fin 2 ↪ (Fin 1 → ℤ) where
  toFun i _ := i.val
  inj' := by
    intro i j h
    exact Fin.ext (Int.ofNat_injective (congrFun h 0))

/-- The Hamiltonian term in the original computational basis. -/
def term : Matrix Register Register ℂ :=
  Matrix.of fun x y =>
    if x 0 = x 1 then
      if x 0 = y 0 ∧ x 1 = y 1 then (if x 0 then 1 else -1) else 0
    else
      if y 0 = y 1 then 0 else if x 0 = y 0 then 1/2 else -1/2

/-- The term is Hermitian. -/
theorem hermitian : term.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  obtain ⟨a,b,rfl⟩ := cases x
  obtain ⟨c,d,rfl⟩ := cases y
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Matrix.conjTranspose_apply, term, point]

/-- Each eigenvalue belongs to the roots of the polynomial `X³ - X`. -/
theorem cubic : term * term * term = term := by
  ext x y
  obtain ⟨a,b,rfl⟩ := cases x
  obtain ⟨c,d,rfl⟩ := cases y
  simp only [Matrix.mul_apply, sum]
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [term,point]

/-- The L² operator norm is at most one, as required in Equation (22). -/
theorem bounded : ‖term‖ ≤ 1 := by
  have h₂ : ‖term * term‖ = ‖term‖ ^ 2 := by
    have h := CStarRing.norm_star_mul_self (x := term)
    rw [sq]
    rwa [Matrix.star_eq_conjTranspose, hermitian.eq] at h
  have he : (term * term)ᴴ = term * term := by rw [Matrix.conjTranspose_mul, hermitian.eq]
  have hh := CStarRing.norm_star_mul_self (x := term * term)
  rw [Matrix.star_eq_conjTranspose, he, ← Matrix.mul_assoc, cubic] at hh
  have hu : ‖term * term‖ ≤ 1 := by nlinarith [sq_nonneg (‖term * term‖ - 1)]
  nlinarith [norm_nonneg term]

/-- A nonzero off-diagonal amplitude flips both distinct sites. -/
theorem coupling : term (point true false) (point false true) = -1/2 := by
  norm_num [term,point]

/-- Every operator on at most one fixed physical site has a zero there. -/
theorem absent {V : Matrix Register Register ℂ} {S : Finset (Fin 2)}
    (hS : S.card ≤ 1) (h : Supported S V) :
    V (point true false) (point false true) = 0 := by
  obtain ⟨W,rfl⟩ := h
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset (Fin 2)).card by simpa using hS)
  rw [splitSites_apply]
  apply ite_eq_right
  intro e
  have he := congrFun e ⟨i,hi⟩
  fin_cases i <;> simp [point] at he

/-- No sum of two one-site terms has this Hamiltonian. -/
theorem interaction {A B : Matrix Register Register ℂ} {S T : Finset (Fin 2)}
    (hs : S.card ≤ 1) (ht : T.card ≤ 1) (ha : Supported S A) (hb : Supported T B) :
    term ≠ A + B := by
  intro h
  have he := congrArg (fun M : Matrix Register Register ℂ =>
    M (point true false) (point false true)) h
  rw [coupling, Matrix.add_apply, absent hs ha, absent ht hb] at he
  norm_num at he

/-- Both wires suffice. -/
theorem support : Supported Finset.univ term := by
  let f (x : {i : Fin 2 // i ∈ (Finset.univ : Finset (Fin 2))} → Bool) : Register :=
    fun i => x ⟨i,Finset.mem_univ _⟩
  refine ⟨term.submatrix f f,?_⟩
  ext x y
  rw [splitSites_apply]
  have h : (fun i : {j // j ∉ (Finset.univ : Finset (Fin 2))} => x i) =
      (fun i : {j // j ∉ (Finset.univ : Finset (Fin 2))} => y i.val) := by
    funext i
    exact (i.property (Finset.mem_univ _)).elim
  rw [ite_eq_left h]
  rfl

end Qatlib.Papers.QImagTime19.MainResults.TwoSiteTerm
