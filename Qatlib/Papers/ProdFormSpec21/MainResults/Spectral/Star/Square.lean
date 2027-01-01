/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Masks
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Each physical term is a nonzero partial isometry of norm one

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

/-- Squaring either controlled Pauli gives its control projection. -/
theorem square_action (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r)
    (f : Fin D → ℂ) (u : Fin D) :
    ((term σ p * term σ p) *ᵥ f) u = (active σ p u:ℂ)*f u := by
  rw [← mulVec_mulVec]
  rcases p with ⟨b,i⟩
  cases b
  · change (xTerm σ i *ᵥ (xTerm σ i *ᵥ f)) u = _
    rw [x_action, x_action, active_flip, twice]
    unfold active
    split <;> simp
  change (zTerm σ i *ᵥ (zTerm σ i *ᵥ f)) u = _
  rw [z_action, z_action]
  unfold active sign
  split <;> split <;> norm_num

/-- A nonzero projection follows after two pulses at the level of the generators. -/
theorem square_projector (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r) :
    let P := term σ p * term σ p
    P * P = P ∧ P ≠ 0 := by
  dsimp only
  constructor
  · apply Matrix.ext_of_mulVec_single
    intro j
    funext u
    rw [← mulVec_mulVec, square_action, square_action]
    unfold active
    split <;> simp
  intro hz
  have h := square_action σ p (fun _ => 1) (empty σ)
  rw [hz, zero_mulVec] at h
  simp [active, empty] at h

/-- For a Hermitian matrix the square norm is the norm of the square. -/
theorem norm_square (ha : A.IsHermitian) : ‖A*A‖ = ‖A‖*‖A‖ := by
  have hx : star A = A := ha
  exact (show ‖A*A‖ = ‖star A*A‖ by rw [hx]).trans CStarRing.norm_star_mul_self

/-- Every term has operator norm exactly one on the full qubit space. -/
theorem term_norm (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r) :
    ‖term σ p‖ = 1 := by
  have ha := hermitian σ p
  have hh : (term σ p * term σ p).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, ha.eq]
  obtain ⟨he,hne⟩ := square_projector σ p
  have h := norm_square hh
  rw [he] at h
  have hp := norm_pos_iff.mpr hne
  have hx : ‖term σ p * term σ p‖ = 1 :=
    mul_left_cancel₀ hp.ne' (h.symm.trans (mul_one _).symm)
  rw [norm_square ha] at hx
  nlinarith only [hx, norm_nonneg (term σ p)]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
