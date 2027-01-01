/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Corrector
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The local intertwining identity for discrete adiabatic transport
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


/-- The correction exactly accounts for the off-diagonal
part of one projector increment under commutation. -/
theorem Sample.correction_comm (h : Sample U P R a g) (X : Matrix (Fin D) (Fin D) ℂ) :
    pfComm U (corrector U P R X) = U*crossing P X := by
  rw [corrector,← h.right_inverse,pfComm,pfComm,mul_sub,Matrix.mul_assoc U _ U]

/-- The one-step defect in intertwining corrected projectors
is precisely the sum of a diagonal remainder and the
change in the correction. -/
theorem Sample.defect (h : Sample U P R a g) (Q Y : Matrix (Fin D) (Fin D) ℂ) :
    let X := corrector U P R (P-Q)
    (P+X)*U-U*(Q+Y) = U*((P-Q-crossing P (P-Q))+(X-Y)) := by
  intro X
  have he : U*X-X*U = U*crossing P (P-Q) := h.correction_comm _
  rw [add_mul,mul_add,mul_add,mul_sub,mul_sub,← h.commutes]
  rw [mul_sub U X Y]
  rw [← he]
  abel

/-- For neighboring samples the corrected intertwining
defect is quadratic in the dimensionless step size. -/
theorem Sample.defect_bound (h : Sample U P R a g)
    (hq : Projector Q) (hg : 0 < g) (hg' : g ≤ 1)
    (hd : ‖P-Q‖ ≤ 4*α)
    (hc : ‖corrector U P R (P-Q)-Y‖ ≤ 384*α^2/g) :
    ‖(P+corrector U P R (P-Q))*U-U*(Q+Y)‖ ≤ 432*α^2/g := by
  rw [h.defect,CStarRing.norm_mem_unitary_mul _ h.1]
  refine (norm_add_le _ _).trans ((add_le_add
    (crossing_remainder h.2.1 hq h.2.2.1 hd) hc).trans ?_)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hg' (sq_nonneg α)]

/-- Composition adds two intertwining errors without
amplification because the outside factors are unitary. -/
theorem transport_add (hu : U ∈ unitaryGroup (Fin D) ℂ)
    (hv : V ∈ unitaryGroup (Fin D) ℂ) (h₁ : ‖P*U-U*Q‖ ≤ x)
    (h₂ : ‖Q*V-V*P₀‖ ≤ y) : ‖P*(U*V)-(U*V)*P₀‖ ≤ x+y := by
  have he : P*(U*V)-(U*V)*P₀ = (P*U-U*Q)*V+U*(Q*V-V*P₀) := by noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mem_unitary_mul _ hu,CStarRing.norm_mul_mem_unitary _ hv]
  exact add_le_add h₁ h₂

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
