/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutErrors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Balanced coherent inputs and Born probabilities for an arbitrary pair of levels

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


/-- Balanced input with relative phase α in the two specified lines. -/
def input (v w : EuclideanSpace ℂ (Fin D)) (α : ℂ) :=
  (((Real.sqrt 2:ℝ):ℂ)⁻¹) • (v + α • w)

/-- Prepare the phased input, apply the actual unitary and test the in-phase state. -/
def probability (U : Matrix (Fin D) (Fin D) ℂ)
    (v w : EuclideanSpace ℂ (Fin D)) (α : ℂ) :=
  ‖⟪input v w 1,act U (input v w α)⟫_ℂ‖^2

/-- The phase-only prediction for the same probability. -/
def prediction (a b α : ℂ) := ‖a+α*b‖^2/4

/-- An unnormalized sum of two orthogonal unit vectors has squared norm two. -/
theorem pair_norm (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫_ℂ = 0)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a • v + b • w‖^2 = 2 := by
  rw [@norm_add_sq ℂ _ _ _ _,inner_smul_left,inner_smul_right,ho,norm_smul,norm_smul,ha,hb,hv,hw]
  norm_num

/-- Normalization for any physical relative phase. -/
theorem input_unit (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫_ℂ = 0)
    (hα : ‖α‖ = 1) : ‖input v w α‖ = 1 := by
  have he := pair_norm hv hw ho (norm_one (α:=ℂ)) hα
  rw [one_smul] at he
  have hs : ‖v + α • w‖ = Real.sqrt 2 := by rw [← he,Real.sqrt_sq (norm_nonneg _)]
  rw [input,norm_smul,hs,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (by positivity)]

/-- The factor one quarter arises from two physical normalizations. -/
theorem probability_eq (U : Matrix (Fin D) (Fin D) ℂ)
    (v w : EuclideanSpace ℂ (Fin D)) (α : ℂ) :
    probability U v w α = ‖⟪v+w,act U (v+α • w)⟫_ℂ‖^2/4 := by
  rw [probability,input,input,one_smul,map_smul,inner_smul_left,starRingEnd_apply,
    inner_smul_right,← mul_assoc,balanced_factor,norm_mul,mul_pow,
    show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  ring

/-- The phase-only ideal output gives exactly the predicted amplitude. -/
theorem pair_amplitude (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪v,w⟫_ℂ = 0) (a b : ℂ) : ⟪v+w,a • v + b • w⟫_ℂ = a+b := by
  have hr : ⟪w,v⟫_ℂ = 0 := inner_eq_zero_symm.mp ho
  simp only [inner_add_left,inner_add_right,inner_smul_right,self_overlap hv,self_overlap hw,
    ho,hr,mul_one,zero_add,add_zero]

/-- The term linear in the residual pairs with the two exchanged coefficients. -/
theorem swap_coefficients (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫_ℂ=0) (a b : ℂ) :
    ⟪v+w,a • v + b • w⟫_ℂ • (v+w) - (a • v + b • w) = b • v + a • w := by
  rw [pair_amplitude hv hw ho,smul_add,add_smul,add_smul]
  abel

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
