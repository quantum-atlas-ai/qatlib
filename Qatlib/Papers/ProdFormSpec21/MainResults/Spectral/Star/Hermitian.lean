/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Terms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hermitian pulses and two internally commuting layers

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

/-- The mask is invariant under the central permutation. -/
theorem x_symmetric (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (i : Fin r) :
    (xTerm σ i).IsSymm := by
  ext u v
  simp only [xTerm, transpose_apply, diagonal_mul, switch, of_apply, flip_iff (u := v)]
  by_cases h : v = flip σ u
  · simp [h, active_flip]
  simp [h, Ne.symm h]

/-- The real matrix in either bank is symmetric. -/
theorem symmetric (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r) :
    (term σ p).IsSymm := by
  unfold term
  split
  · exact isSymm_diagonal _
  exact x_symmetric _ _

/-- Hermiticity of each individual term. -/
theorem hermitian (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r) :
    (term σ p).IsHermitian := by
  rw [IsHermitian]
  ext u v
  have he : term σ p v u = term σ p u v :=
    congrArg (fun A : Matrix (Fin D) (Fin D) ℂ => A u v) (symmetric σ p)
  rw [conjTranspose_apply, he]
  unfold term
  split
  · by_cases h : u = v <;> simp [zTerm, h]
  by_cases h : flip σ u = v <;> simp [xTerm, diagonal_mul, switch, h]

/-- Commutation within each bank follows from the actual masks. -/
theorem same_bank (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (b : Bool) (i l : Fin r) :
    Commute (term σ (b,i)) (term σ (b,l)) := by
  show term σ (b,i) * term σ (b,l) = term σ (b,l) * term σ (b,i)
  apply Matrix.ext_of_mulVec_single
  intro j
  funext u
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  cases b
  · change (xTerm σ i *ᵥ (xTerm σ l *ᵥ _)) u = (xTerm σ l *ᵥ (xTerm σ i *ᵥ _)) u
    simp only [x_action, active_flip]
    ring
  change (zTerm σ i *ᵥ (zTerm σ l *ᵥ _)) u = (zTerm σ l *ᵥ (zTerm σ i *ᵥ _)) u
  simp only [z_action]
  ring

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
