/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.TiltedGap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transverse mixing and endpoint separation in the small-gap family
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

/-- The only noncommuting contribution to the endpoint bracket
comes from the chosen positive X component. -/
theorem tilted_bracket (x : ℝ) :
    pfComm (tiltedSpin x) pauliZ = x•pfComm pauliX pauliZ := by
  simp only [tiltedSpin,pfComm,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  abel

/-- In the tilted family the transverse bracket is exactly
proportional to the parameter governing the true energy gap. -/
theorem tilted_transverse (hz : pauliZ.IsHermitian) (hx : 0 ≤ x) (i : Fin 2) :
    ‖pfComm (pfComm pauliZ (tiltedSpin x)) (level hz i)‖ = 2*x := by
  have he : pfComm pauliZ (tiltedSpin x) = x•pfComm pauliZ pauliX := by
    simp only [tiltedSpin,pfComm,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    abel
  have hh : pfComm (x•pfComm pauliZ pauliX) (level hz i) =
      x•pfComm (pfComm pauliZ pauliX) (level hz i) := by
    rw [pfComm,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
    rfl
  rw [he,hh,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx,transverse_z,mul_comm]

/-- The actual endpoint lines are separated by at least x/2.
This is sufficient for the relative comparison at time x/256. -/
theorem tilted_lines (hz : pauliZ.IsHermitian) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (i j : Fin 2) :
    x/2 ≤ ‖level hz i - level (tilted_hermitian x) j‖ := by
  let hg := tilted_hermitian x
  have hh := qubit_level_bracket hz pauliZ_trace i (tiltedSpin x)
  rw [tilted_bracket,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx,xz_norm,
    CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary] at hh
  have hc : tiltedSpin x*level hg j = level hg j*tiltedSpin x :=
    (show Diagonalizes (tiltedSpin x) hg.eigenvectorBasis
      (fun r => (hg.eigenvalues r:ℂ)) from hermitian_basis hg).commutes _
  have hw := commutes_distance (tilted_contraction hx hx') hc (level hz i)
  linarith only [hh,hw]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
