/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.DirectCubic
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RobustCounterexample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unmatched components in the two measurements of Appendix G

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Readout

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {α β γ η ξ : ℂ}
variable {v₀ v₁ w₀ w₁ r₀ r₁ : EuclideanSpace ℂ (Fin D)}
variable {j k₀ k₁ : Fin D}


/-- Residual relative to a proposed phase factor for a unitary. -/
def residue (U : Matrix (Fin D) (Fin D) ℂ) (a : ℂ) (v : EuclideanSpace ℂ (Fin D)) :=
  act U v - a • v

/-- The physical matrix action preserves every inner product. -/
theorem unitary_inner (hu : U ∈ unitaryGroup _ ℂ) (v w : EuclideanSpace ℂ (Fin D)) :
    ⟪act U v,act U w⟫_ℂ = ⟪v,w⟫_ℂ := by
  let T : EuclideanSpace ℂ (Fin D) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D) :=
    ⟨(act U).toLinearMap,act_unitary hu⟩
  exact T.inner_map_map _ _

/-- The residual is unchanged if the input's component along the matched
eigenvector is discarded. -/
theorem residue_orthogonal (hw : act U w = a • w) (v : EuclideanSpace ℂ (Fin D)) :
    residue U a (remainder w v) = residue U a v := by
  rw [residue,remainder,map_sub,map_smul,hw,smul_sub,smul_comm a,sub_sub_sub_cancel_right]
  rfl

/-- Scalar cancellation supplied by a complex phase. -/
theorem unit (ha : ‖a‖ = 1) : a * (starRingEnd ℂ) a = 1 := by
  rw [mul_comm,starRingEnd_apply,RCLike.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,ha]
  norm_num

/-- Two bounds with different orders in the angular distance. The diagonal
response changes only quadratically. -/
theorem components (hu : U ∈ unitaryGroup _ ℂ) (ha : ‖a‖ = 1) (hw : act U w = a • w)
    (v : EuclideanSpace ℂ (Fin D)) :
    ‖residue U a v‖ ≤ 2*‖remainder w v‖ ∧
    ‖⟪v,residue U a v⟫_ℂ‖ ≤ 2*‖remainder w v‖^2 := by
  have hh : ‖residue U a v‖ ≤ 2*‖remainder w v‖ := by
    rw [← residue_orthogonal hw v,residue]
    exact (norm_sub_le _ _).trans_eq (by rw [act_unitary hu,norm_smul,ha,one_mul,two_mul])
  have hn : ⟪w,residue U a v⟫_ℂ = 0 := by
    have he := unitary_inner hu w v
    rw [hw,inner_smul_left] at he
    have hx := unit ha
    rw [residue,inner_sub_right,inner_smul_right,← he,← mul_assoc,hx,one_mul,sub_self]
  have he : ⟪remainder w v,residue U a v⟫_ℂ = ⟪v,residue U a v⟫_ℂ := by
    rw [remainder,inner_sub_left,inner_smul_left,hn,mul_zero,sub_zero]
  refine ⟨hh,?_⟩
  rw [← he]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hh
    (norm_nonneg _)).trans_eq (by ring))

/-- The mixed residual cannot contribute a first-order term. -/
theorem off_diagonal (hu : U ∈ unitaryGroup _ ℂ) (hv : ⟪v,w⟫_ℂ=0) (a b : ℂ) :
    ⟪a • v,residue U b w⟫_ℂ + ⟪residue U a v,b • w⟫_ℂ =
      -⟪residue U a v,residue U b w⟫_ℂ := by
  have hh : ⟪a • v,b • w⟫_ℂ = 0 := by simp [hv]
  simp only [residue,inner_sub_left,inner_sub_right,unitary_inner hu,hv,hh]
  ring

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
