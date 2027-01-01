/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinSeparation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A family of final qubit generators approaching the negative initial spin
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
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- A family of final spins approaching −Z through a positive
X component, with no change to the two-pulse schedule. -/
def tiltedSpin (x : ℝ) := x•pauliX - (1-x)•pauliZ

/-- Every real member of the tilted family is Hermitian. -/
theorem tilted_hermitian (x : ℝ) : (tiltedSpin x).IsHermitian := by
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  have hx : pauliX.IsHermitian := pauliX_conjTranspose
  exact (hx.smul (show IsSelfAdjoint x from rfl)).sub (hz.smul
    (show IsSelfAdjoint (1-x) from rfl))

/-- On the unit interval the final generator remains a contraction. -/
theorem tilted_contraction (hx : 0 ≤ x) (hx' : x ≤ 1) : ‖tiltedSpin x‖ ≤ 1 := by
  refine (norm_sub_le _ _).trans ?_
  rw [add_comm]
  exact weighted_norms (CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary).le
    (CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary).le hx hx'

/-- The midpoint of this drive has norm at most x. -/
theorem tilted_midpoint (hx : 0 ≤ x) :
    ‖drive pauliZ (tiltedSpin x) (1/2)‖ ≤ x := by
  have he : drive pauliZ (tiltedSpin x) (1/2) = (x/2)•(pauliZ+pauliX) := by
    unfold drive tiltedSpin
    module
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hh := norm_add_le pauliZ pauliX
  rw [CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary,
    CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x/2)).trans_eq (by ring)

/-- The affine drive has explicit Z and X components. -/
theorem tilted_components (x s : ℝ) :
    drive pauliZ (tiltedSpin x) s = (1-(2-x)*s)•pauliZ + (x*s)•pauliX := by
  unfold drive tiltedSpin
  module

/-- The endpoint distance stays bounded away from zero even as
the interpolation gap decreases. -/
theorem tilted_distance (hx : x ≤ 1) : 1 ≤ ‖pauliZ - tiltedSpin x‖ := by
  have he : pfComm pauliX (pauliZ-tiltedSpin x) = (2-x)•pfComm pauliX pauliZ := by
    simp only [tiltedSpin,pfComm,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul]
    module
  have hh := comm_bound (CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary).le
    (le_refl ‖pauliZ-tiltedSpin x‖)
  rw [he,norm_smul,Real.norm_eq_abs,xz_norm] at hh
  linarith only [hh,hx,le_abs_self (2-x)]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
