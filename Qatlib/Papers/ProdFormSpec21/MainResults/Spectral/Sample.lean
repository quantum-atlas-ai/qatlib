/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.BandParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Samples of a gapped digital adiabatic path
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


/-- Center a step at its tracked spectral value. -/
def center (U : Matrix (Fin D) (Fin D) ℂ) (a : ℂ) :=
  U-a•(1 : Matrix (Fin D) (Fin D) ℂ)

/-- A unitary sample equipped with a projection and the
inverse on its complement, at the prescribed phase gap. -/
def Sample (U P R : Matrix (Fin D) (Fin D) ℂ) (a : ℂ) (g : ℝ) :=
  U ∈ unitaryGroup (Fin D) ℂ ∧ Complement (center U a) P R g

/-- Centering does not affect the matrix commutator. -/
theorem center_comm (U X : Matrix (Fin D) (Fin D) ℂ) (a : ℂ) :
    pfComm (center U a) X = pfComm U X := by
  rw [pfComm,pfComm,center,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one]
  abel

/-- The tracked projection and its physical unitary commute. -/
theorem Sample.commutes (h : Sample U P R a g) : U*P = P*U := by
  obtain ⟨_,_,_,_,hl,hr,_⟩ := h
  apply sub_eq_zero.mp
  change pfComm U P = 0
  rw [← center_comm U P a,pfComm,hl,hr,sub_self]

/-- If the unitary and its selected phase each move at
most gα then the centered operator moves at most 2gα. -/
theorem centered_step (hu : ‖U-V‖ ≤ g*α) (ha : ‖a-b‖ ≤ g*α) :
    ‖center U a - center V b‖ ≤ 2*g*α := by
  have he : center U a-center V b = U-V-(a-b)•(1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [center,center,sub_smul]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have hh := mul_le_of_le_one_right (norm_nonneg (a-b))
    (l2_norm_one_le (I := Fin D))
  linarith only [hh,hu,ha]

/-- Inverse of the commutator on the off-diagonal
blocks, applied to an arbitrary matrix. -/
def inverseComm (P R X : Matrix (Fin D) (Fin D) ℂ) := R*X*P - P*X*R

/-- A sample bounds its commutator inverse with two
off-diagonal blocks and one reciprocal gap factor. -/
theorem Sample.inverse_bound (h : Sample U P R a g) (hx : ‖X‖ ≤ x) :
    ‖inverseComm P R X‖ ≤ 2*x/g := by
  obtain ⟨_,_,hp,hr,_⟩ := h
  exact (norm_sub_le _ _).trans ((add_le_add (mul_bound (mul_bound hr hx) hp)
    (mul_bound (mul_bound hp hx) hr)).trans_eq (by ring))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
