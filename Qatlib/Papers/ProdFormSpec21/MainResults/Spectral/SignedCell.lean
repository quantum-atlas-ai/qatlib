/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Proposition
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PairBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed second-order weight of a digital adiabatic cell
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


/-- The affine interpolation as a weighted sum of the two endpoints. -/
theorem drive_weights (F G : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :
    drive F G s = (1-s)•F + s•G := by
  rw [drive,smul_sub,sub_smul,one_smul]
  abel

/-- Rescaling a generator implements a pulse of the corresponding duration. -/
theorem scale_pulse (F : Matrix (Fin D) (Fin D) ℂ) (t s : ℝ) :
    HamiltonianEvolution (s•F) t = HamiltonianEvolution F (t*s) := by
  simp only [generator_path,rotate_scale,mul_smul]

/-- The physical two-pulse step in (26), written at constant time and with
the affine weights absorbed into the two generators. -/
theorem weighted_pulse (F G : Matrix (Fin D) (Fin D) ℂ) (δ s : ℝ) :
    pulse F G δ (δ*s) =
      HamiltonianEvolution ((1-s)•F) δ * HamiltonianEvolution (s•G) δ := by
  rw [scale_pulse,scale_pulse,pulse,mul_sub,mul_one]

/-- The interpolation only changes the scalar coefficient of the bracket. -/
theorem weighted_bracket (F G : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :
    pfComm ((1-s)•F) (s•G) = ((1-s)*s)•pfComm F G := by
  rw [pfComm,pfComm,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,← smul_sub,← smul_sub,← mul_smul]

/-- The sum of norms of the weighted generators stays within the
unit budget for contractions on the entire interpolation. -/
theorem weighted_norms (hf : ‖F‖ ≤ 1) (hg : ‖G‖ ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖(1-s)•F‖ + ‖s•G‖ ≤ 1 := by
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,
    abs_of_nonneg (sub_nonneg.mpr hs')]
  linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hs'),
    mul_le_mul_of_nonneg_left hg hs]

/-- The norm of the actual commutator in one analog cell is at most two. -/
theorem weighted_bracket_bound (hf : ‖F‖ ≤ 1) (hg : ‖G‖ ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖pfComm ((1-s)•F) (s•G)‖ ≤ 2 := by
  have h := weighted_norms hf hg hs hs'
  have ha : ‖(1-s)•F‖ ≤ 1 := (le_add_of_nonneg_right (norm_nonneg _)).trans h
  have hb : ‖s•G‖ ≤ 1 := (le_add_of_nonneg_left (norm_nonneg _)).trans h
  simpa using comm_bound ha hb

/-- The exact scalar multiplying the same oriented commutator at one
point of the digital adiabatic sweep. -/
def cellWeight (δ s : ℝ) := δ^2/2*((1-s)*s)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
