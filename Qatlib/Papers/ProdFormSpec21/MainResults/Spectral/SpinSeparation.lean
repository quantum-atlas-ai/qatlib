/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PauliBracket
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint and spectral separation throughout a qubit interpolation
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

/-- Replacing the second input by its difference from any
commuting matrix gives a lower bound on the distance. -/
theorem commutes_distance (ha : ‖A‖ ≤ 1) (hb : A*B = B*A) (X : Matrix (Fin D) (Fin D) ℂ) :
    ‖pfComm A X‖ ≤ 2*‖X-B‖ := by
  have he : pfComm A X = pfComm A (X-B) := by
    rw [pfComm,pfComm,mul_sub,sub_mul,hb]
    abel
  rw [he]
  exact (comm_bound ha le_rfl).trans_eq (by ring)

/-- The chosen endpoints have a distance at least one and
at most two, independently of any spectral lower bound. -/
theorem spin_distance : 1 ≤ ‖pauliZ-pauliX‖ ∧ ‖pauliZ-pauliX‖ ≤ 2 := by
  have hx := CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary
  have hz := CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary
  have hh := commutes_distance hx.le (B := pauliX) rfl pauliZ
  rw [xz_norm] at hh
  exact ⟨by linarith only [hh],(norm_sub_le _ _).trans_eq (by rw [hx,hz];norm_num)⟩

/-- Every endpoint line is separated from either initial line.
The estimate is uniform in the phases of the eigenvectors. -/
theorem spin_lines (hz : pauliZ.IsHermitian) (hx : pauliX.IsHermitian) (i j : Fin 2) :
    1/2 ≤ ‖level hz i - level hx j‖ := by
  have hx' := CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary
  have hz' := CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary
  have hh := qubit_level_bracket hz pauliZ_trace i pauliX
  rw [xz_norm,hz'] at hh
  have hc : pauliX*level hx j = level hx j*pauliX :=
    (show Diagonalizes pauliX hx.eigenvectorBasis
      (fun r => (hx.eigenvalues r:ℂ)) from hermitian_basis hx).commutes _
  linarith only [hh,commutes_distance hx'.le hc (level hz i)]

/-- Each affine weight is bounded above by the operator norm of
the instantaneous generator, since the other component commutes. -/
theorem spin_norm_lower (s : ℝ) : 1/2 ≤ ‖drive pauliZ pauliX s‖ := by
  have he : pfComm pauliX (drive pauliZ pauliX s) = (1-s)•pfComm pauliX pauliZ := by
    rw [drive_weights,pfComm,pfComm,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    abel
  have he' : pfComm pauliZ (drive pauliZ pauliX s) = s•(-pfComm pauliX pauliZ) := by
    rw [drive_weights,pfComm,pfComm,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.smul_mul,neg_sub,smul_sub]
    abel
  have h₁ := comm_bound (CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary).le
    (le_refl ‖drive pauliZ pauliX s‖)
  have h₂ := comm_bound (CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary).le
    (le_refl ‖drive pauliZ pauliX s‖)
  rw [he,norm_smul,Real.norm_eq_abs,xz_norm] at h₁
  rw [he',norm_smul,norm_neg,Real.norm_eq_abs,xz_norm] at h₂
  linarith only [h₁,h₂,le_abs_self s,le_abs_self (1-s)]

/-- Both ordered energies of the affine interpolation are separated
by at least one across the full interval. -/
theorem spin_gap (hz : pauliZ.IsHermitian) (hx : pauliX.IsHermitian)
    (i : Fin 2) (s : ℝ) :
    EnergyGap (drive_hermitian hz hx s).eigenvalues {i} 1 := by
  apply qubit_separation _ _ _ (by linarith only [spin_norm_lower s])
  simp [drive]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
