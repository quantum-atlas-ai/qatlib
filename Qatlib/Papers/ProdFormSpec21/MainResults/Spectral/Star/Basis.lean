/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Blocks
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eigenmodes of each bank inside an arbitrary control sector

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

open ChainDepth

/-- The sum of a bank is unchanged by ordinary transposition. -/
theorem layer_symmetric (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (b : Bool) :
    (layer σ b).IsSymm := by
  unfold layer
  apply symmetric_sum
  intro A h
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
  exact symmetric σ p

/-- The central X sends a coordinate vector to the other member of the pair. -/
theorem x_basis (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) :
    layer σ false *ᵥ basis u = (count σ false u:ℂ) • basis (flip σ u) := by
  funext v
  rw [layer_x, Pi.smul_apply, smul_eq_mul]
  simp only [basis, Pi.single_apply, flip_iff]
  by_cases h : v = flip σ u
  · simp [h, count_flip]
  simp [h]

/-- The second bank gives the signed active count on a coordinate vector. -/
theorem z_basis (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) :
    layer σ true *ᵥ basis u = ((count σ true u * sign σ u:ℝ):ℂ) • basis u := by
  funext v
  rw [layer_z, Pi.smul_apply, smul_eq_mul]
  by_cases h : v = u
  · rw [h]
  simp [basis, h]

/-- Equal amplitudes diagonalize the first bank at positive count. -/
theorem x_plus (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) :
    layer σ false *ᵥ (basis u + basis (flip σ u)) =
      (count σ false u:ℂ) • (basis u + basis (flip σ u)) := by
  rw [mulVec_add, x_basis, x_basis, twice, count_flip, smul_add, add_comm]

/-- Opposite amplitudes give the negative of that same count. -/
theorem x_minus (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) :
    layer σ false *ᵥ (basis u - basis (flip σ u)) =
      ((-count σ false u:ℝ):ℂ) • (basis u - basis (flip σ u)) := by
  rw [mulVec_sub, x_basis, x_basis, twice, count_flip, Complex.ofReal_neg, neg_smul,
    smul_sub, neg_sub]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
