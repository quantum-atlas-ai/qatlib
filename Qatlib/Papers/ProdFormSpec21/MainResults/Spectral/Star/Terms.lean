/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unit-cost controlled Pauli terms with distinct physical supports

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

/-- The central X operator in the full computational labelling. -/
def switch (σ : Fin D ≃ (Fin (r+r+1) → Bool)) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun u v => if flip σ u = v then 1 else 0

/-- The first bank acts as a central X when its control leaf is zero. -/
def xTerm (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (i : Fin r) :=
  Matrix.diagonal (fun u => (active σ (false,i) u:ℂ)) * switch σ

/-- The second bank acts as a central Z when its control leaf is zero. -/
def zTerm (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (i : Fin r) :=
  Matrix.diagonal (fun u => ((active σ (true,i) u * sign σ u:ℝ):ℂ))

/-- A physical decomposition with exactly one term for each pair of sites. -/
def term (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r) :=
  if p.1 then zTerm σ p.2 else xTerm σ p.2

/-- Left multiplication by the central X relabels rows. -/
theorem switch_left (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (A : Matrix (Fin D) (Fin D) ℂ)
    (u v : Fin D) : (switch σ * A) u v = A (flip σ u) v := by
  simp [mul_apply, switch]

/-- Right multiplication by the central X relabels columns. -/
theorem switch_right (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (A : Matrix (Fin D) (Fin D) ℂ)
    (u v : Fin D) : (A * switch σ) u v = A u (flip σ v) := by
  simp only [mul_apply, switch, of_apply, flip_iff]
  simp

/-- Only the other state in the same two-dimensional sector is coupled. -/
theorem x_action (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (i : Fin r) (f : Fin D → ℂ) (u : Fin D) :
    (xTerm σ i *ᵥ f) u = (active σ (false,i) u:ℂ)*f (flip σ u) := by
  rw [xTerm, ← mulVec_mulVec, mulVec_diagonal]
  simp [mulVec, dotProduct, switch]

/-- Diagonal action of a controlled Z on any vector. -/
theorem z_action (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (i : Fin r) (f : Fin D → ℂ) (u : Fin D) :
    (zTerm σ i *ᵥ f) u = ((active σ (true,i) u * sign σ u:ℝ):ℂ)*f u :=
  mulVec_diagonal _ _ _

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
