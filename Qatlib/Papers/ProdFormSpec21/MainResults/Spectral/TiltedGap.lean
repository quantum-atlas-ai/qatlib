/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.TiltedEndpoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual small spectral gap of the tilted drive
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

/-- Either Cartesian component of a Z–X combination is bounded by
its norm, by taking the commutator with the other axis. -/
theorem component_bounds (x y : ℝ) :
    x ≤ ‖x•pauliZ + y•pauliX‖ ∧ y ≤ ‖x•pauliZ + y•pauliX‖ := by
  have h₁ : pfComm pauliX (x•pauliZ + y•pauliX) = x•pfComm pauliX pauliZ := by
    simp only [pfComm,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    abel
  have h₂ : pfComm pauliZ (x•pauliZ + y•pauliX) = y•(-pfComm pauliX pauliZ) := by
    simp only [pfComm,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,neg_sub,smul_sub]
    abel
  have hu := comm_bound (CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary).le
    (le_refl ‖x•pauliZ + y•pauliX‖)
  have hv := comm_bound (CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary).le
    (le_refl ‖x•pauliZ + y•pauliX‖)
  rw [h₁,norm_smul,Real.norm_eq_abs,xz_norm] at hu
  rw [h₂,norm_smul,Real.norm_eq_abs,norm_neg,xz_norm] at hv
  exact ⟨by linarith only [hu,le_abs_self x],by linarith only [hv,le_abs_self y]⟩

/-- A linear combination of the two component inequalities
removes the interpolation parameter and gives a uniform lower
bound on the true generator norm. -/
theorem tilted_floor (hx : 0 ≤ x) (hx' : x ≤ 1) (s : ℝ) :
    x/2 ≤ ‖drive pauliZ (tiltedSpin x) s‖ := by
  rw [tilted_components]
  obtain ⟨h₁,h₂⟩ := component_bounds (1-(2-x)*s) (x*s)
  linarith only [mul_le_mul_of_nonneg_left h₁ hx,
    mul_le_mul_of_nonneg_left h₂ (by linarith only [hx'] : 0 ≤ 2-x)]

/-- Both physical levels of the tilted interpolation remain
separated by at least x over the entire path. -/
theorem tilted_gap (hz : pauliZ.IsHermitian) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (i : Fin 2) (s : ℝ) :
    EnergyGap (drive_hermitian hz (tilted_hermitian x) s).eigenvalues {i} x := by
  apply qubit_separation _ _ _ (by linarith only [tilted_floor hx hx' s])
  simp [drive,tiltedSpin]

/-- At the midpoint the actual ordered energy difference is
at most 2x. This upper bound concerns the true gap itself. -/
theorem tilted_gap_upper (hz : pauliZ.IsHermitian) (hx : 0 ≤ x) :
    let h := drive_hermitian hz (tilted_hermitian x) (1/2)
    |h.eigenvalues 0-h.eigenvalues 1| ≤ 2*x := by
  intro h
  refine (abs_sub _ _).trans ?_
  have hh := tilted_midpoint hx
  exact (add_le_add (((hermitian_basis h).bounded 0).trans hh)
    (((hermitian_basis h).bounded 1).trans hh)).trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
