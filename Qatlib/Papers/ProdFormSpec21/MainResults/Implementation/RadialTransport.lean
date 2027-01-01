/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Norms of the two matrix logarithm derivatives in a common frame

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


/-- Transport an integral using one fixed unitary, keeping the scalar multiplier. -/
theorem integral_frame (hv : V ∈ unitaryGroup _ ℂ)
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hy : 0 ≤ y) (he : ∀ t ∈ Icc (0:ℝ) 1, f t*V = y • (V * g t)) :
    ‖∫ t in (0:ℝ)..1, f t‖ = y * ‖∫ t in (0:ℝ)..1, g t‖ := by
  let A := (ContinuousLinearMap.mul ℝ (Matrix (Fin D) (Fin D) ℂ)).flip V
  let B := ContinuousLinearMap.mul ℝ (Matrix (Fin D) (Fin D) ℂ) V
  have hh : (∫ t in (0:ℝ)..1, A (f t)) = ∫ t in (0:ℝ)..1, y • B (g t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => he t ht
  rw [A.intervalIntegral_comp_comm hf,intervalIntegral.integral_smul,
    B.intervalIntegral_comp_comm hg] at hh
  change (∫ t in (0:ℝ)..1, f t) * V = y • (V * ∫ t in (0:ℝ)..1, g t) at hh
  rw [← CStarRing.norm_mul_mem_unitary _ hv,hh,norm_smul,Real.norm_eq_abs,abs_of_nonneg hy,
    CStarRing.norm_mem_unitary_mul _ hv]

/-- Integrated first derivative of a moving product, after factoring the duration. -/
theorem rate_eq (hv : V ∈ unitaryGroup _ ℂ)
    (hw : ‖V*U-1‖ < 1) (hq : ‖U*V-1‖ < 1) (hy : 0 ≤ y)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    ‖differential (V*U) (y • (V*X*U))‖ = y * ‖rate (U*V) X‖ := by
  apply integral_frame hv _ (tangent_integrable hq X) hy (fun _ ht => tangent_frame hw hq ht X y)
  have hl := (continuous_transports hw).1
  exact ((hl.mul continuousOn_const).mul hl).intervalIntegrable_of_Icc zero_le_one

/-- Integrated second derivative on the same moving product. -/
theorem turn_eq (hv : V ∈ unitaryGroup _ ℂ)
    (hw : ‖V*U-1‖ < 1) (hq : ‖U*V-1‖ < 1)
    (X Y : Matrix (Fin D) (Fin D) ℂ) (y : ℝ) :
    ‖acceleration (V*U) (y • (V*X*U)) (y^2 • (V*Y*U))‖ = y^2 * ‖turn (U*V) X Y‖ := by
  apply integral_frame hv _ (curve_integrable hq X Y) (sq_nonneg y)
    (fun _ ht => curve_frame hw hq ht X Y y)
  have hl := (continuous_transports hw).1
  have ht : ContinuousOn (fun t : ℝ => 2*t) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul continuousOn_id
  exact ((hl.mul (continuousOn_const.sub
    (ht.smul ((continuousOn_const.mul hl).mul continuousOn_const)))).mul hl).intervalIntegrable_of_Icc
      zero_le_one

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
