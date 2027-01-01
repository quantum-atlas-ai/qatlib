/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Locality of the controlled terms in the full computational basis

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

/-- The central swap commutes with each observable on a different site. -/
theorem switch_local (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (hj : j ≠ 0)
    (B : Matrix Bool Bool ℂ) : Commute (switch σ) (siteMatrix σ j B) := by
  have he (x y : Fin D) : (∀ q, q ≠ j → σ (flip σ x) q = σ (flip σ y) q) ↔
      ∀ q, q ≠ j → σ x q = σ y q := by
    constructor
    · intro h q hq
      have hx := h q hq
      by_cases hs : q = 0
      · simpa [hs, center] using hx
      rwa [other hs, other hs] at hx
    intro h q hq
    by_cases hs : q = 0
    · subst q
      rw [center, center, h _ hq]
    rw [other hs, other hs, h q hq]
  have hu (x y : Fin D) :
      siteMatrix σ j B (flip σ x) (flip σ y) = siteMatrix σ j B x y := by
    simp only [siteMatrix, of_apply, he, other hj]
  show switch σ * siteMatrix σ j B = siteMatrix σ j B * switch σ
  ext x y
  rw [switch_left, switch_right]
  simpa only [twice] using hu x (flip σ y)

/-- A diagonal observable whose entries use only these coordinates is local on the pair. -/
theorem mask_local {p : Bool × Fin r}
    (hf : ∀ x y, σ x 0 = σ y 0 → σ x (leaf p) = σ y (leaf p) → f x = f y) :
    LocalOn σ (sites p) (Matrix.diagonal f) := by
  intro j hj B
  have h₀ : 0 ≠ j := fun h => hj (h ▸ Finset.mem_insert_self _ _)
  have h₁ : leaf p ≠ j := fun h => hj (h ▸ (by simp [sites] : leaf p ∈ sites p))
  show Matrix.diagonal f * siteMatrix σ j B = siteMatrix σ j B * Matrix.diagonal f
  ext x y
  rw [diagonal_mul, mul_diagonal]
  by_cases he : ∀ q : Fin (r+r+1), q ≠ j → σ x q = σ y q
  · rw [hf _ _ (he _ h₀) (he _ h₁), mul_comm]
  simp [siteMatrix, he]

/-- Each controlled term is local with arity two. -/
theorem term_local (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r) :
    LocalOn σ (sites p) (term σ p) := by
  rcases p with ⟨b, i⟩
  cases b
  · have hm : LocalOn σ (sites (false,i)) (Matrix.diagonal
        (fun u => (active σ (false,i) u:ℂ))) := by
      apply mask_local
      intro x y _ he
      simp only [active, he]
    intro j hj B
    exact (hm j hj B).mul_left (switch_local σ (by rintro rfl; simp [sites] at hj) B)
  change LocalOn σ (sites (true,i)) (zTerm σ i)
  apply mask_local
  intro x y h₀ h₁
  simp only [active, sign, h₀, h₁]

/-- All pairs share their center. In particular the disjoint-support rule holds. -/
theorem supported (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (ps : List (Bool × Fin r)) :
    Supported (term σ) sites ps := by
  refine ⟨fun p _ _ => ⟨0, by simp [sites]⟩, ?_⟩
  intro a _ b _ hd
  exact False.elim (Finset.disjoint_left.mp hd (by simp [sites] : 0 ∈ sites a)
    (by simp [sites]))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
