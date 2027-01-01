/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ProjectionSecond
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The first correction of the moving spectral projection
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


/-- Three-factor variation estimate for neighboring samples. -/
theorem triple_change {γ₁ γ₂ γ₃ x y p b : ℝ}
    (ha : ‖A-B‖ ≤ γ₁) (hx : ‖X-Y‖ ≤ γ₂) (hp : ‖P-Q‖ ≤ γ₃)
    (hb : ‖B‖ ≤ b) (hc : ‖X‖ ≤ x) (hd : ‖Y‖ ≤ y)
    (he : ‖P‖ ≤ p) :
    ‖A*X*P-B*Y*Q‖ ≤ γ₁*x*p+b*γ₂*p+b*y*γ₃ := by
  have hh : A*X*P-B*Y*Q = (A-B)*X*P+B*(X-Y)*P+B*Y*(P-Q) := by noncomm_ring
  rw [hh]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (mul_bound (mul_bound ha hc) he) (mul_bound (mul_bound hb hx) he)))
      (mul_bound (mul_bound hb hd) hp))

/-- Applying the inverse commutator to a slowly varying
increment produces second-order variations. -/
theorem inverse_change (hu : Sample U P R a g) (hv : Sample V Q S b g)
    (hp : ‖P-Q‖ ≤ 4*α) (hr : ‖R-S‖ ≤ 10*α/g)
    (hx : ‖X‖ ≤ 4*α) (hy : ‖Y‖ ≤ 4*α) (he : ‖X-Y‖ ≤ 132*α^2) :
    ‖inverseComm P R X-inverseComm Q S Y‖ ≤ 376*α^2/g := by
  obtain ⟨_,_,hp₀,hr₀,_⟩ := hu
  obtain ⟨_,_,hq₀,hs₀,_⟩ := hv
  have h₁ := triple_change hr he hp hs₀ hx hy hp₀
  have h₂ := triple_change hp he hr hq₀ hx hy hr₀
  rw [inverseComm,inverseComm,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- First correction to the moving projection, constructed
from the unitary, reduced resolvent and one difference. -/
def corrector (U P R X : Matrix (Fin D) (Fin D) ℂ) := U*inverseComm P R X

/-- The endpoint correction is first order in the
dimensionless sample difference. -/
theorem Sample.correction_bound (hu : Sample U P R a g) (hx : ‖X‖ ≤ 4*α) :
    ‖corrector U P R X‖ ≤ 8*α/g := by
  rw [corrector,CStarRing.norm_mem_unitary_mul _ hu.1]
  exact (hu.inverse_bound hx).trans_eq (by ring)

/-- One more sample changes the endpoint correction by a
quadratic amount. -/
theorem correction_change (hu : Sample U P R a g) (hv : Sample V Q S b g)
    (hg : 0 < g) (hg' : g ≤ 1) (hd : ‖U-V‖ ≤ g*α)
    (hp : ‖P-Q‖ ≤ 4*α) (hr : ‖R-S‖ ≤ 10*α/g)
    (hx : ‖X‖ ≤ 4*α) (hy : ‖Y‖ ≤ 4*α) (he : ‖X-Y‖ ≤ 132*α^2) :
    ‖corrector U P R X-corrector V Q S Y‖ ≤ 384*α^2/g := by
  have hh : corrector U P R X-corrector V Q S Y =
      (U-V)*inverseComm P R X+V*(inverseComm P R X-inverseComm Q S Y) := by
    unfold corrector;noncomm_ring
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mem_unitary_mul _ hv.1]
  refine (add_le_add (mul_bound hd (hu.inverse_bound hx))
    (inverse_change hu hv hp hr hx hy he)).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hg' (sq_nonneg α)]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
