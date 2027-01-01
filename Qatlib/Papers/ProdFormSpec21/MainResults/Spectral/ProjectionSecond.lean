/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.InverseComm
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second differences along an isolated unitary eigenline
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
open Qatlib.Foundations.OperatorErrors.OperatorError


/-- Commutator bound with supplied operator norms. -/
theorem comm_bound (ha : ‖A‖ ≤ x) (hb : ‖B‖ ≤ y) : ‖pfComm A B‖ ≤ 2*x*y :=
  (norm_sub_le _ _).trans ((add_le_add (mul_bound ha hb) (mul_bound hb ha)).trans_eq
    (by ring))

/-- The discrete second derivative of a spectral projection
has a commutator fixed by the first differences and the
second difference of the sampled unitary. -/
theorem comm_second (hu : U*P = P*U) (hv : V*Q = Q*V) (hw : W*P₀ = P₀*W) :
    pfComm U ((P₀-P)-(P-Q)) =
      -(pfComm ((W-U)-(U-V)) P + pfComm (W-U) (P₀-P) + pfComm (U-V) (P-Q)) := by
  calc
    _ = - (pfComm ((W-U)-(U-V)) P + pfComm (W-U) (P₀-P) + pfComm (U-V) (P-Q)) +
        ((W*P₀-P₀*W) - (U*P-P*U) - (U*P-P*U) + (V*Q-Q*V)) := by
          unfold pfComm
          noncomm_ring
    _ = _ := by simp only [hu,hv,hw,sub_self,add_zero]

/-- The arising commutator is quadratic in the dimensionless
first-difference scale, with an extra phase-gap factor. -/
theorem comm_second_bound (hu : U*P = P*U) (hv : V*Q = Q*V) (hw : W*P₀ = P₀*W)
    (hn : ‖P‖ ≤ 1) (h₁ : ‖W-U‖ ≤ g*α) (h₂ : ‖U-V‖ ≤ g*α)
    (h₃ : ‖(W-U)-(U-V)‖ ≤ g*α^2)
    (hd : ‖P-Q‖ ≤ 4*α) (he : ‖P₀-P‖ ≤ 4*α) :
    ‖pfComm U ((P₀-P)-(P-Q))‖ ≤ 18*g*α^2 := by
  rw [comm_second hu hv hw,norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (comm_bound h₃ hn) (comm_bound h₁ he))) (comm_bound h₂ hd)).trans_eq
      (by ring))

/-- Spectral isolation and the first two finite differences
of the physical step control the projection's second difference.
No derivatives of eigenvectors are required. -/
theorem projection_second {c : ℂ} (hu : Sample U P R a g) (hv : Sample V Q S b g)
    (hw : Sample W P₀ R₀ c g) (hg : 0 < g)
    (h₁ : ‖W-U‖ ≤ g*α) (h₂ : ‖U-V‖ ≤ g*α) (h₃ : ‖(W-U)-(U-V)‖ ≤ g*α^2)
    (hd : ‖P-Q‖ ≤ 4*α) (he : ‖P₀-P‖ ≤ 4*α) : ‖(P₀-P)-(P-Q)‖ ≤ 132*α^2 := by
  have ht := comm_second_bound hu.commutes hv.commutes hw.commutes hu.2.2.1 h₁ h₂ h₃ hd he
  have ha := hu.crossing_bound ht
  have hb := diagonal_second hu.2.1 hv.2.1 hw.2.1 hu.2.2.1 hd he
  let X := (P₀-P)-(P-Q)
  have hh := norm_sub_norm_le X (crossing P X)
  have hx : 2*(18*g*α^2)/g = 36*α^2 := by field_simp;ring
  rw [hx] at ha
  exact (sub_le_iff_le_add.mp (hh.trans hb)).trans (by linarith only [ha])

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
