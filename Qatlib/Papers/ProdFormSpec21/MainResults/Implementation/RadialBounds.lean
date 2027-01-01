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
# A comparison independent of the matrix dimension and the derivative directions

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


/-- The change in tangent norm depends on the change in endpoint at fixed direction. -/
theorem rate_change (hU : U ∈ unitaryGroup _ ℂ) (hW : W ∈ unitaryGroup _ ℂ)
    (hu : ‖U-1‖ ≤ 1/4) (hw : ‖W-1‖ ≤ 1/4) (X : Matrix (Fin D) (Fin D) ℂ) :
    ‖rate U X - rate W X‖ ≤ 5/4*‖X‖*‖U-W‖ := by
  refine (average_sub (tangent_integrable (by linarith : ‖U-1‖ < 1) X)
    (tangent_integrable (by linarith : ‖W-1‖ < 1) X)
    (fun _ ht => tangent_change hU hW hu hw ht X)).trans ?_
  linarith only [mul_nonneg (norm_nonneg X) (norm_nonneg (U-W))]

/-- A bounded curvature direction and two first directions control the second response. -/
theorem turn_bound (hW : W ∈ unitaryGroup _ ℂ) (hw : ‖W-1‖ ≤ 1/4)
    (hx : ‖X‖ ≤ ρ) (hy : ‖Y‖ ≤ 2*ρ*‖X‖) : ‖turn W X Y‖ ≤ 5*ρ*‖X‖ := by
  refine (norm_average (f:=curve W X Y) (fun _ ht => curve_bound hW hw ht X Y)).trans ?_
  linarith only [hy,mul_le_mul_of_nonneg_right hx (norm_nonneg X),sq_nonneg ‖X‖]

/-- A finite difference controls the change in curvature, with no extra derivatives
of the spectral data. -/
theorem turn_change (hU : U ∈ unitaryGroup _ ℂ) (hW : W ∈ unitaryGroup _ ℂ)
    (hu : ‖U-1‖ ≤ 1/4) (hw : ‖W-1‖ ≤ 1/4) (hx : ‖X‖ ≤ ρ) (hy : ‖Y‖ ≤ 2*ρ*‖X‖) :
    ‖turn U X Y - turn W X Y‖ ≤ 8*ρ*‖X‖*‖U-W‖ := by
  refine (average_sub (curve_integrable (by linarith : ‖U-1‖ < 1) X Y)
    (curve_integrable (by linarith : ‖W-1‖ < 1) X Y)
    (fun _ ht => curve_change hU hW hu hw ht X Y)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [hy,mul_le_mul_of_nonneg_right hx (norm_nonneg X),sq_nonneg ‖X‖]

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
