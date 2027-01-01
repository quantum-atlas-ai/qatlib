/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ResolventChange
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic control of diagonal blocks for moving projectors
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}


/-- Both off-diagonal blocks relative to the tracked line. -/
def crossing (P X : Matrix (Fin D) (Fin D) ℂ) := (1-P)*X*P + P*X*(1-P)

/-- Signed difference of the two diagonal blocks. -/
def diagonalPart (P X : Matrix (Fin D) (Fin D) ℂ) := X - P*X - X*P

/-- The complement of the crossing terms has norm at most
three times that of the signed diagonal blocks. -/
theorem diagonal_part_bound (hp : Projector P) (hn : ‖P‖ ≤ 1)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    ‖X-crossing P X‖ ≤ 3*‖diagonalPart P X‖ := by
  have h : X-crossing P X = diagonalPart P X - P*diagonalPart P X - P*diagonalPart P X := by
    have he : P*diagonalPart P X = -(P*X*P) := by
      rw [diagonalPart,mul_sub,mul_sub,← Matrix.mul_assoc,hp.2,sub_self,zero_sub,
        ← Matrix.mul_assoc]
    rw [he,diagonalPart,crossing]
    noncomm_ring
  have hh := mul_bound hn (le_refl ‖diagonalPart P X‖)
  rw [h]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add le_rfl hh)) hh).trans_eq (by ring))

/-- Idempotence makes the signed diagonal part of a
projection difference exactly quadratic. -/
theorem diagonal_projection (hp : Projector P) (hq : Projector Q) :
    diagonalPart P (P-Q) = -((P-Q)*(P-Q)) := by
  simp only [diagonalPart,mul_sub,sub_mul,hp.2,hq.2]
  abel

/-- Discarding the diagonal part of one projector increment
costs only a second-order error. -/
theorem crossing_remainder (hp : Projector P) (hq : Projector Q) (hn : ‖P‖ ≤ 1)
    (hd : ‖P-Q‖ ≤ 4*α) : ‖P-Q-crossing P (P-Q)‖ ≤ 48*α^2 := by
  refine (diagonal_part_bound hp hn _).trans ?_
  rw [diagonal_projection hp hq,norm_neg]
  exact (mul_le_mul_of_nonneg_left (mul_bound hd hd) (by norm_num : (0:ℝ) ≤ 3)).trans_eq
    (by ring)

/-- The diagonal blocks of a second difference are
controlled by the squares of its two first differences. -/
theorem diagonal_second (hp : Projector P) (hq : Projector Q) (hr : Projector P₀)
    (hn : ‖P‖ ≤ 1) (hd : ‖P-Q‖ ≤ 4*α) (he : ‖P₀-P‖ ≤ 4*α) :
    let X := (P₀-P)-(P-Q)
    ‖X-crossing P X‖ ≤ 96*α^2 := by
  intro X
  have hh : diagonalPart P X = -(diagonalPart P (P-P₀)) - diagonalPart P (P-Q) := by
    unfold X diagonalPart
    noncomm_ring
  rw [norm_sub_rev] at he
  refine (diagonal_part_bound hp hn _).trans ?_
  rw [hh,diagonal_projection hp hr,diagonal_projection hp hq,neg_neg]
  have hb := norm_sub_le ((P-P₀)*(P-P₀)) (-((P-Q)*(P-Q)))
  rw [norm_neg] at hb
  exact (mul_le_mul_of_nonneg_left (hb.trans (add_le_add (mul_bound he he) (mul_bound hd hd)))
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
