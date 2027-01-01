/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Strength
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two-dimensional sectors of the full star Hamiltonian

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

/-- Each layer acts on the entire register as a sum over its own controls. -/
theorem layer_sum (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (b : Bool) :
    layer σ b = ∑ i : Fin r, term σ (b,i) := by
  rw [layer, bank, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _)]
  have h : (List.finRange r).toFinset = Finset.univ := by ext; simp
  rw [h]
  rfl

/-- The first layer flips the center with coefficient equal to the first active count. -/
theorem layer_x (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (f : Fin D → ℂ) (u : Fin D) :
    (layer σ false *ᵥ f) u = (count σ false u:ℂ) * f (flip σ u) := by
  rw [layer_sum, sum_mulVec, Finset.sum_apply]
  change ∑ i : Fin r, (xTerm σ i *ᵥ f) u = _
  simp only [x_action, count, Complex.ofReal_sum, Finset.sum_mul]

/-- The second layer multiplies by the signed second active count. -/
theorem layer_z (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (f : Fin D → ℂ) (u : Fin D) :
    (layer σ true *ᵥ f) u = ((count σ true u * sign σ u:ℝ):ℂ) * f u := by
  rw [layer_sum, sum_mulVec, Finset.sum_apply]
  change ∑ i : Fin r, (zTerm σ i *ᵥ f) u = _
  simp only [z_action, count, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]

/-- The true Hamiltonian preserves each pair of strings differing at the center. -/
theorem total_action (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (f : Fin D → ℂ) (u : Fin D) :
    (total σ *ᵥ f) u = (count σ false u:ℂ) * f (flip σ u) +
      ((count σ true u * sign σ u:ℝ):ℂ) * f u := by
  rw [total, add_mulVec, Pi.add_apply, layer_x, layer_z]

/-- Orthogonal Pauli actions remove every off-diagonal term from the square. -/
theorem total_square (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (f : Fin D → ℂ) (u : Fin D) :
    (total σ *ᵥ (total σ *ᵥ f)) u =
      (((count σ false u)^2 + (count σ true u)^2:ℝ):ℂ) * f u := by
  simp only [total_action, count_flip, opposite, twice]
  have he : (sign σ u:ℂ)^2 = 1 := by exact_mod_cast sign_sq σ u
  push_cast
  linear_combination (count σ true u:ℂ)^2 * f u * he

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
