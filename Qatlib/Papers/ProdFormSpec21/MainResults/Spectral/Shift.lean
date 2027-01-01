/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Nearby
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.DiagonalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An energy-shift estimate from actual eigenpairs and measured matrix elements
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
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


/-- Self-adjointness on the physical Hilbert space. -/
theorem hermitian_pair (hf : F.IsHermitian)
    (v w : EuclideanSpace ℂ (Fin D)) :
    ⟪v,act F w⟫_ℂ = ⟪act F v,w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,hf.star_eq]

/-- Matrix element between an original and a perturbed
eigenstate, expressed as the actual energy shift times overlap. -/
theorem shift_identity (hf : F.IsHermitian) (hv : act F v = (x:ℂ) • v)
    (hw : act G w = (y:ℂ) • w) :
    ⟪v,act (G-F) w⟫_ℂ = ((y-x:ℝ):ℂ)*⟪v,w⟫_ℂ := by
  rw [act_sub,inner_sub_right,hw,hermitian_pair hf,hv,inner_smul_right,inner_smul_left,
    Complex.ofReal_sub,sub_mul]
  simp

/-- Removing the original spectral component isolates an
extra small factor in the perturbation term. -/
theorem split_element (F : Matrix (Fin D) (Fin D) ℂ)
    (v w : EuclideanSpace ℂ (Fin D)) :
    ⟪v,act F w⟫_ℂ = ⟪v,w⟫_ℂ * ⟪v,act F v⟫_ℂ + ⟪v,act F (remainder v w)⟫_ℂ := by
  rw [remainder,map_sub,map_smul,inner_sub_right,inner_smul_right]
  abel

/-- Quantitative energy perturbation using the original
diagonal plus a product of the operator perturbation and
the orthogonal component of the true perturbed eigenstate. -/
theorem shift_bound (hf : F.IsHermitian) (hv : act F v = (x:ℂ) • v)
    (hw : act G w = (y:ℂ) • w) (hn : ‖v‖ = 1)
    (ha : 1/2 ≤ ‖⟪v,w⟫_ℂ‖) :
    |y-x| ≤ ‖⟪v,act (G-F) v⟫_ℂ‖ + 2*‖G-F‖*‖remainder v w‖ := by
  have hh := (shift_identity hf hv hw).symm.trans (split_element (G-F) v w)
  have ht := (congrArg norm hh).trans_le (norm_add_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs] at ht
  have hb := matrix_element (G-F) v (remainder v w)
  rw [hn,one_mul] at hb
  have hp : 0 < ‖⟪v,w⟫_ℂ‖ := by linarith only [ha]
  apply le_of_mul_le_mul_right _ hp
  have he := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ ‖G-F‖*‖remainder v w‖)
  linarith only [ht,hb,he]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
