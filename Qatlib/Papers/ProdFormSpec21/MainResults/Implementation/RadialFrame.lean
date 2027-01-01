/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moving both logarithmic derivatives into a common unitary frame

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


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- Passing a factor across the product swaps the endpoint of the resolvent. -/
theorem cross (hw : ‖V*U-1‖ < 1) (hq : ‖U*V-1‖ < 1) (ht : τ ∈ Icc (0:ℝ) 1) :
    left (V*U) τ * V = V * left (U*V) τ ∧
    U * (left (V*U) τ * V) = right (U*V) τ := by
  have he := transfer hw hq ht (mul_assoc V U V)
  exact ⟨he,by rw [he,right,mul_assoc]⟩

/-- In the moving frame the right factor becomes the transport from the other end. -/
theorem tangent_frame (hw : ‖V*U-1‖ < 1) (hq : ‖U*V-1‖ < 1) (ht : τ ∈ Icc (0:ℝ) 1)
    (X : Matrix (Fin D) (Fin D) ℂ) (y : ℝ) :
    first (V*U) (y • (V*X*U)) τ * V = y • (V * tangent (U*V) X τ) := by
  obtain ⟨he,hh⟩ := cross hw hq ht
  simp only [first,tangent,Matrix.mul_smul,Matrix.smul_mul,mul_assoc,hh]
  rw [← mul_assoc (left (V*U) τ) V,he,mul_assoc]

/-- The middle inverse in the quadratic response is between the two copies
of the tangent in the same order. -/
theorem middle_frame (hw : ‖V*U-1‖ < 1) (hq : ‖U*V-1‖ < 1) (ht : τ ∈ Icc (0:ℝ) 1)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    V*X*U * left (V*U) τ * (V*X*U) = V*(X * right (U*V) τ * X)*U := by
  rw [← (cross hw hq ht).2]
  simp only [mul_assoc]

/-- The second derivative factors out two powers of the duration. -/
theorem curve_frame (hw : ‖V*U-1‖ < 1) (hq : ‖U*V-1‖ < 1) (ht : τ ∈ Icc (0:ℝ) 1)
    (X Y : Matrix (Fin D) (Fin D) ℂ) (y : ℝ) :
    second (V*U) (y • (V*X*U)) (y^2 • (V*Y*U)) τ * V =
      y^2 • (V * curve (U*V) X Y τ) := by
  have he : y • (V*X*U) * left (V*U) τ * (y • (V*X*U)) =
      y^2 • (V*(X * right (U*V) τ * X)*U) := by
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,middle_frame hw hq ht]
  rw [second,he,mul_sub,sub_mul,sub_mul,curve,mul_sub,smul_sub,bend]
  rw [show left (V*U) τ * (y^2 • (V*Y*U)) * left (V*U) τ * V =
    _ from tangent_frame hw hq ht Y (y^2)]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  have hh := tangent_frame hw hq ht (X*right (U*V) τ*X) (1:ℝ)
  simp only [first,one_smul] at hh
  rw [hh,smul_comm]

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
