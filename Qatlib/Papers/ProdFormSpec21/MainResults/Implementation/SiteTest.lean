/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.SiteRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Witnesses that a qubit must be present in a matrix support

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace OneSite



/-- A single matrix unit on the selected site, tensored with the other identities. -/
def test (σ : Fin D ≃ (Fin (n+1) → Bool)) (j : Fin (n+1)) (i l : Fin D) :=
  siteMatrix σ j (Matrix.of fun a b => if a = σ i j ∧ b = σ l j then 1 else 0)

/-- A column of the test selects the row with the changed bit. -/
theorem column (h : ∀ k, k ≠ j → σ i k = σ l k) (p : Fin D) :
    test σ j i l p l = if p=i then 1 else 0 := by
  by_cases hp : p=i
  · subst p
    simp [test,siteMatrix]
    exact h
  have hn : ¬ ((∀ k, k ≠ j → σ p k = σ l k) ∧ σ p j = σ i j) := by
    rintro ⟨hc,he⟩
    apply hp
    apply σ.injective
    funext k
    by_cases hk : k=j
    · rwa [hk]
    exact (hc _ hk).trans (h _ hk).symm
  simp only [test,siteMatrix,of_apply,ite_eq_right hp]
  split
  · rename_i he
    exact ite_eq_right fun hh => hn ⟨he,hh.1⟩
  rfl

/-- The analogous row selects the column with the changed bit. -/
theorem row (h : ∀ k, k ≠ j → σ i k = σ l k) (p : Fin D) :
    test σ j i l i p = if p=l then 1 else 0 := by
  have hh (p : Fin D) :
      (∀ k, k ≠ j → σ i k = σ p k) ↔ (∀ k, k ≠ j → σ p k = σ i k) :=
    ⟨fun he k hk => (he k hk).symm,fun he k hk => (he k hk).symm⟩
  rw [← column (σ:=σ) (j:=j) (i:=l) (l:=i) (fun k hk => (h k hk).symm)]
  simp [test,siteMatrix,hh p]

/-- If a site is absent from the support, flipping just this bit cannot change the diagonal. -/
theorem same_diagonal {S : Finset (Fin (n+1))} (hl : LocalOn σ S A) (hj : j ∉ S)
    (h : ∀ k, k ≠ j → σ i k = σ l k) : A i i = A l l := by
  have he : A * test σ j i l = test σ j i l * A := (hl j hj _).eq
  have hx := congrArg (fun X : Matrix (Fin D) (Fin D) ℂ => X i l) he
  simpa [Matrix.mul_apply,column h,row h] using hx

/-- Flipping a qubit with nonzero amplitude forces this bit into the support. -/
theorem required {S : Finset (Fin (n+1))} (hl : LocalOn σ S A)
    (hne : σ i j ≠ σ l j) (ha : A i l ≠ 0) : j ∈ S := by
  by_contra hj
  have he : A * test σ j i i = test σ j i i * A := (hl j hj _).eq
  have hx := congrArg (fun X : Matrix (Fin D) (Fin D) ℂ => X i l) he
  have hz (p : Fin D) : test σ j i i p l = 0 := by
    simp [test,siteMatrix,Ne.symm hne]
  have hr := row (σ:=σ) (j:=j) (i:=i) (l:=i) (fun _ _ => rfl)
  simp [Matrix.mul_apply,hz,hr] at hx
  exact ha hx.symm

end OneSite

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
